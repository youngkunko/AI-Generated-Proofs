import RangeParity.ExposureGeometry

/-!
# Public rank compression for the dynamic stream

Fix a public schedule of N edge locations. The rank lists use both possible
four-point insertions at each location and do not depend on the labels. The
same compression works for every prefix and every query, even if the query
cutoff is not in the list. Coordinates take values in [1, 8N+1].
-/
namespace RangeParity.RankCompression

open Geometry Finset

variable {B ℓ width : ℕ}

/-- A replacement label at every location of the public schedule. -/
def paint (b : Bool) (ds : List Deposit) := ds.map (fun z => { z with bit := b })

theorem paint_twice (a b : Bool) (ds : List Deposit) : paint b (paint a ds) = paint b ds := by
  simp [paint, Function.comp_def]

/-- An actual stream prefix matches the locations of the public schedule.
Only the order and locations matter, not the actual or template bits. -/
def Matches (schedule ds : List Deposit) : Prop :=
  List.IsPrefix (paint false ds) (paint false schedule)

theorem matches_length {schedule ds : List Deposit} (h : Matches schedule ds) :
    ds.length ≤ schedule.length := by
  simpa [paint] using List.IsPrefix.length_le h

def palette (B ℓ width : ℕ) (schedule : List Deposit) :=
  insertions B ℓ width (paint false schedule) ++ insertions B ℓ width (paint true schedule)

theorem palette_length (B ℓ width : ℕ) (schedule : List Deposit) :
    (palette B ℓ width schedule).length = 8 * schedule.length := by
  simp only [palette, List.length_append, insertions_length, paint, List.length_map]
  omega

private theorem pack_cons (B ℓ width start : ℕ) (z : Deposit) (ds : List Deposit) :
    pack width start (rawStream B ℓ (z :: ds)) =
      pack width start (raw B ℓ z) ++ pack width (start+4) (rawStream B ℓ ds) := by
  change pack width start (raw B ℓ z ++ rawStream B ℓ ds) = _
  rw [pack_append, raw_length]

private theorem alternative {start : ℕ} {p : Point} {ds : List Deposit}
    (hp : p ∈ pack width start (rawStream B ℓ ds)) :
    ∃ b, p ∈ pack width start (rawStream B ℓ (paint b ds)) := by
  induction ds generalizing start with
  | nil => simp [rawStream, pack] at hp
  | cons z ds ih =>
    rw [pack_cons, List.mem_append] at hp
    rcases hp with h | h
    · refine ⟨z.bit, ?_⟩
      change p ∈ pack width start (rawStream B ℓ (z :: paint z.bit ds))
      rw [pack_cons]
      exact List.mem_append_left _ h
    · obtain ⟨b,hb⟩ := ih h
      refine ⟨b, ?_⟩
      change p ∈ pack width start (rawStream B ℓ ({ z with bit := b } :: paint b ds))
      rw [pack_cons]
      exact List.mem_append_right _ hb

theorem covered {schedule ds : List Deposit} (h : Matches schedule ds)
    {p : Point} (hp : p ∈ insertions B ℓ width ds) :
    p ∈ palette B ℓ width schedule := by
  obtain ⟨b,hb⟩ := alternative hp
  obtain ⟨tail,ht⟩ := h
  have he : paint b ds ++ paint b tail = paint b schedule := by
    have he := congrArg (paint b) ht
    rw [show paint b (paint false ds ++ tail) =
        paint b (paint false ds) ++ paint b tail from List.map_append,
        paint_twice, paint_twice] at he
    exact he
  have hm : p ∈ insertions B ℓ width (paint b schedule) := by
    rw [← he, insertions_append]
    exact List.mem_append_left _ hb
  cases b with
  | false => exact List.mem_append_left _ hm
  | true => exact List.mem_append_right _ hm

/-- A shift by one keeps all cutoffs positive, even below the first public coordinate. -/
def number (s : Finset ℕ) (x : ℕ) := (s.filter (fun y => y ≤ x)).card + 1

theorem number_le_iff {s : Finset ℕ} {p q : ℕ} (hp : p ∈ s) :
    number s p ≤ number s q ↔ p ≤ q := by
  have sub (a b : ℕ) (h : a ≤ b) :
      s.filter (fun y => y ≤ a) ⊆ s.filter (fun y => y ≤ b) := by
    intro y hy
    obtain ⟨hys,hya⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hys,hya.trans h⟩
  constructor
  · intro h
    by_contra! hq
    have hs := (ssubset_iff_of_subset (sub q p hq.le)).mpr
      ⟨p, mem_filter.mpr ⟨hp,le_rfl⟩, fun h' => hq.not_ge (mem_filter.mp h').2⟩
    exact (Nat.not_lt_of_le h) (Nat.succ_lt_succ (card_lt_card hs))
  · exact fun h => Nat.succ_le_succ (card_le_card (sub p q h))

def axis (ps : List Point) (f : Point → ℕ) := (ps.map f).toFinset

theorem mem_axis {ps : List Point} {p : Point} (hp : p ∈ ps) (f : Point → ℕ) :
    f p ∈ axis ps f := List.mem_toFinset.mpr (List.mem_map_of_mem hp)

def press (ps : List Point) (p : Point) : Point :=
  (number (axis ps Prod.fst) p.1, number (axis ps Prod.snd) p.2)

theorem grid (ps : List Point) (p : Point) : InGrid (ps.length+1) (press ps p) := by
  have h (f : Point → ℕ) (x : ℕ) : number (axis ps f) x ≤ ps.length+1 := by
    apply Nat.succ_le_succ
    exact (card_filter_le _ _).trans ((List.toFinset_card_le _).trans_eq (List.length_map f))
  exact ⟨Nat.succ_pos _, h _ _, Nat.succ_pos _, h _ _⟩

theorem press_inj {ps : List Point} {p q : Point} (hp : p ∈ ps) (hq : q ∈ ps)
    (h : press ps p = press ps q) : p = q := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  exact Prod.ext (le_antisymm ((number_le_iff (mem_axis hp Prod.fst)).mp hx.le)
      ((number_le_iff (mem_axis hq Prod.fst)).mp hx.ge))
    (le_antisymm ((number_le_iff (mem_axis hp Prod.snd)).mp hy.le)
      ((number_le_iff (mem_axis hq Prod.snd)).mp hy.ge))

theorem press_below {ps : List Point} {p : Point} (hp : p ∈ ps) (q : Point) :
    below (press ps q) (press ps p) = below q p := by
  simp only [below, press, number_le_iff (mem_axis hp Prod.fst), number_le_iff (mem_axis hp Prod.snd)]

theorem press_parity {ps xs : List Point} (h : ∀ p ∈ xs, p ∈ ps) (q : Point) :
    dominanceParity (press ps q) (xs.map (press ps)) = dominanceParity q xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change (below (press ps q) (press ps p) ^^
      dominanceParity (press ps q) (xs.map (press ps))) = (below q p ^^ dominanceParity q xs)
    rw [press_below (h p List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]


/-- The same coordinate map is used at all stopping times. -/
def compress (B ℓ : ℕ) (schedule : List Deposit) :=
  press (palette B ℓ (4 * schedule.length) schedule)

def stream (B ℓ : ℕ) (schedule ds : List Deposit) :=
  (insertions B ℓ (4 * schedule.length) ds).map (compress B ℓ schedule)

def query (B ℓ : ℕ) (schedule : List Deposit) (q : Point) :=
  compress B ℓ schedule (cutoff (4 * schedule.length) q)

theorem compress_grid (B ℓ : ℕ) (schedule : List Deposit) (q : Point) :
    InGrid (8 * schedule.length + 1) (compress B ℓ schedule q) := by
  simpa only [compress, palette_length] using
    grid (palette B ℓ (4 * schedule.length) schedule) q

theorem stream_length (B ℓ : ℕ) (schedule ds : List Deposit) :
    (stream B ℓ schedule ds).length = 4 * ds.length := by
  rw [stream, List.length_map, insertions_length]

/-- The prefix encoding is online. In particular a single deposit appends four points. -/
theorem stream_append (B ℓ : ℕ) (schedule xs ys : List Deposit) :
    stream B ℓ schedule (xs ++ ys) = stream B ℓ schedule xs ++
      (pack (4 * schedule.length) (4 * xs.length) (rawStream B ℓ ys)).map
        (compress B ℓ schedule) := by
  rw [stream, insertions_append, List.map_append]
  rfl

theorem stream_nodup {schedule ds : List Deposit} (h : Matches schedule ds) :
    (stream B ℓ schedule ds).Nodup := by
  exact List.Nodup.map_on
    (fun _ hp _ hq he => press_inj (covered h hp) (covered h hq) he)
    (insertions_nodup (Nat.mul_le_mul_left 4 (matches_length h)))

theorem stream_grid (B ℓ : ℕ) (schedule ds : List Deposit)
    {p : Point} (hp : p ∈ stream B ℓ schedule ds) : InGrid (8 * schedule.length + 1) p := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact compress_grid _ _ _ _

/-- All prefixes of the same public schedule are valid on the smaller grid.
No condition on the cutoff is required. -/
theorem compressed_dominance (hB : 0 < B) (ℓ : ℕ) {schedule ds : List Deposit}
    (h : Matches schedule ds) (q : Point) :
    let ps := stream B ℓ schedule ds
    let pt := query B ℓ schedule q
    let side := 8 * schedule.length + 1
    ps.length = 4 * ds.length ∧ ps.Nodup ∧ (∀ p ∈ ps, InGrid side p) ∧
    InGrid side pt ∧ dominanceParity pt ps = pathParity B ℓ q ds := by
  refine ⟨stream_length _ _ _ _, stream_nodup h, fun _ hp => stream_grid _ _ _ _ hp,
    compress_grid _ _ _ _, ?_⟩
  unfold query stream compress
  rw [press_parity (fun _ hp => covered h hp), reduction hB _ _ (Nat.mul_le_mul_left 4 (matches_length h))]

open ExposureDigits
variable {d k e : ℕ}

/-- The compressed stream has exactly the selected hidden sign used in
the static exposure, after the public outside correction. -/
theorem compressed_correction (hB : 0 < B) (hd : d ≤ ℓ) (edges : Edge d B ≃ Fin e)
    (I : Finset (Fin k)) (x : Batch ℓ B k) (X : Fin e → Bool)
    (pred : Fin k → Bool) (outside : List Deposit)
    {schedule ds : List Deposit} (h : Matches schedule ds)
    (hds : ds.Perm (allEdges B d (cycleLabels hB edges X) ++ outside)) :
    Selector.correlation pred (fun j => pathParity B ℓ (coordinates (x j)) outside) I *
      Moment.chi (fun a => edges (chosen hd I x a)) X =
    Selector.correlation pred (fun j =>
      dominanceParity (query B ℓ schedule (coordinates (x j))) (stream B ℓ schedule ds)) I := by
  apply correction hd edges I x X
  intro j
  rw [(compressed_dominance hB ℓ h (coordinates (x j))).2.2.2.2, pathParity_perm B ℓ _ hds,
    pathParity_append, allEdges_lookup hB hd (valid_coordinates _),
    lookup_hidden hB hd, Bool.xor_comm]

end RangeParity.RankCompression
