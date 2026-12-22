import Std

/-!
# Butterfly deposits as distinct insertions for 2D dominance parity

The coordinates `q.1` and `q.2` encode two base-`B` strings of length `levels`,
including leading zeros. At layer `j` of depth `i`, traversal uses the first
`i + 1 - j` digits of the source and the first `j` digits of the target.
Each deposit contributes its bit whenever the corresponding edge is traversed.

The public stride `width` is fixed for the whole run. Each deposit appends four
points, even when the bit is zero. Independent offsets within each coordinate
block make every insertion distinct, including repeated deposits at one edge.
The representation uses a positive integer grid of side `(B^levels + 1) * width`.
-/
namespace RangeParity.Geometry

abbrev Point := Nat × Nat

structure Deposit where
  depth : Nat
  layer : Nat
  src : Nat
  dst : Nat
  bit : Bool
deriving Repr, DecidableEq

def Deposit.sourceDigits (d : Deposit) : Nat := d.depth + 1 - d.layer

def Deposit.Valid (B levels : Nat) (d : Deposit) : Prop :=
  1 ≤ d.layer ∧ d.layer ≤ d.depth ∧ d.depth ≤ levels ∧
  d.src < B ^ d.sourceDigits ∧ d.dst < B ^ d.layer

def ValidQuery (B levels : Nat) (q : Point) : Prop :=
  q.1 < B ^ levels ∧ q.2 < B ^ levels

def InGrid (side : Nat) (p : Point) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ side ∧ 1 ≤ p.2 ∧ p.2 ≤ side

/-- First `digits` digits of the zero-based integer coordinate `x`. -/
def leading (B levels digits x : Nat) : Nat := x / B ^ (levels - digits)

def traverses (B levels : Nat) (q : Point) (d : Deposit) : Bool :=
  decide (leading B levels d.sourceDigits q.1 = d.src) &&
  decide (leading B levels d.layer q.2 = d.dst)

def pathParity (B levels : Nat) (q : Point) (ds : List Deposit) : Bool :=
  ds.foldr (fun d a => (d.bit && traverses B levels q d) ^^ a) false

def below (q p : Point) : Bool := decide (p.1 ≤ q.1) && decide (p.2 ≤ q.2)

def dominanceParity (q : Point) (ps : List Point) : Bool :=
  ps.foldr (fun p a => below q p ^^ a) false

theorem dominanceParity_append (q : Point) (xs ys : List Point) :
    dominanceParity q (xs ++ ys) = (dominanceParity q xs ^^ dominanceParity q ys) := by
  induction xs with
  | nil => simp [dominanceParity]
  | cons x xs ih =>
    change (below q x ^^ dominanceParity q (xs ++ ys)) =
      ((below q x ^^ dominanceParity q xs) ^^ dominanceParity q ys)
    rw [ih, Bool.xor_assoc]

/-- The upper boundaries here are exclusive, so the four corners are exactly
the two-dimensional binary difference array of the half-open rectangle. -/
def corners (xl xr yl yr : Nat) : List Point :=
  [(xl, yl), (xl, yr), (xr, yl), (xr, yr)]

def dummy (B levels : Nat) : Point := (B ^ levels, B ^ levels)

def raw (B levels : Nat) (d : Deposit) : List Point :=
  let sx := B ^ (levels - d.sourceDigits)
  let sy := B ^ (levels - d.layer)
  if d.bit then corners (d.src * sx) ((d.src + 1) * sx)
                        (d.dst * sy) ((d.dst + 1) * sy)
  else List.replicate 4 (dummy B levels)

theorem raw_length (B levels : Nat) (d : Deposit) : (raw B levels d).length = 4 := by
  cases h : d.bit <;> simp [raw, h, corners]

private theorem xor4 (a b c d : Bool) :
    (a && c ^^ (a && d ^^ (b && c ^^ b && d))) = ((a ^^ b) && (c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem corners_parity (q : Point) (xl xr yl yr : Nat) :
    dominanceParity q (corners xl xr yl yr) =
      ((decide (xl ≤ q.1) ^^ decide (xr ≤ q.1)) &&
       (decide (yl ≤ q.2) ^^ decide (yr ≤ q.2))) := by
  simp only [dominanceParity, corners, List.foldr, below, Bool.xor_false]
  exact xor4 _ _ _ _

theorem prefix_interval {s : Nat} (hs : 0 < s) (u x : Nat) :
    (decide (u * s ≤ x) ^^ decide ((u + 1) * s ≤ x)) = decide (x / s = u) := by
  simp only [← Nat.le_div_iff_mul_le hs]
  by_cases lo : u ≤ x / s
  · by_cases hi : u + 1 ≤ x / s
    · have hn : x / s ≠ u := by omega
      simp [lo, hi, hn]
    · have he : x / s = u := by omega
      simp [lo, hi, he]
  · have hi : ¬u + 1 ≤ x / s := by omega
    have hn : x / s ≠ u := by omega
    simp [lo, hi, hn]

theorem dummy_outside {B levels : Nat} {q : Point} (hq : ValidQuery B levels q) :
    below q (dummy B levels) = false := by
  simp [below, dummy, Nat.not_le.mpr hq.1]

theorem raw_correct {B : Nat} (hB : 0 < B) (levels : Nat) (q : Point) (d : Deposit) :
    dominanceParity q (raw B levels d) = (d.bit && traverses B levels q d) := by
  cases h : d.bit with
  | false =>
    simp [raw, h, dominanceParity, List.replicate_succ, ← Bool.xor_assoc]
  | true =>
    simp only [raw, h, if_true, Bool.true_and]
    rw [corners_parity, prefix_interval (Nat.pow_pos hB), prefix_interval (Nat.pow_pos hB)]
    rfl

def rawStream (B levels : Nat) (ds : List Deposit) : List Point :=
  ds.flatMap (raw B levels)

theorem rawStream_length (B levels : Nat) (ds : List Deposit) :
    (rawStream B levels ds).length = 4 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (raw B levels d ++ rawStream B levels ds).length = _
    rw [List.length_append, raw_length, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem rawStream_correct {B : Nat} (hB : 0 < B) (levels : Nat) (q : Point)
    (ds : List Deposit) : dominanceParity q (rawStream B levels ds) =
      pathParity B levels q ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change dominanceParity q (raw B levels d ++ rawStream B levels ds) =
      ((d.bit && traverses B levels q d) ^^ pathParity B levels q ds)
    rw [dominanceParity_append, raw_correct hB, ih]

/-- Use one-based coordinates and reserve the offset `start` in the block. -/
def offset (width start : Nat) (p : Point) : Point :=
  (width * p.1 + start + 1, width * p.2 + start + 1)

def cutoff (width : Nat) (q : Point) : Point :=
  (width * (q.1 + 1), width * (q.2 + 1))

def pack (width : Nat) : Nat → List Point → List Point
  | _, [] => []
  | start, p :: ps => offset width start p :: pack width (start + 1) ps

theorem pack_length (width start : Nat) (ps : List Point) :
    (pack width start ps).length = ps.length := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih => simp [pack, ih]

theorem pack_append (width start : Nat) (xs ys : List Point) :
    pack width start (xs ++ ys) =
      pack width start xs ++ pack width (start + xs.length) ys := by
  induction xs generalizing start with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, pack, ih]
    rw [show start + 1 + xs.length = start + (xs.length + 1) by omega]

private theorem in_block {width start : Nat} (hs : start < width) (x y : Nat) :
    width * x + start + 1 ≤ width * (y + 1) ↔ x ≤ y := by
  constructor
  · intro h
    by_cases hxy : x ≤ y
    · exact hxy
    · have hm := Nat.mul_le_mul_left width (show y + 1 ≤ x by omega)
      omega
  · intro h
    have hm := Nat.mul_le_mul_left width h
    rw [Nat.mul_succ]
    omega

theorem offset_correct {width start : Nat} (hs : start < width) (q p : Point) :
    below (cutoff width q) (offset width start p) = below q p := by
  simp only [below, cutoff, offset, in_block hs]

theorem pack_correct (width start : Nat) (q : Point) (ps : List Point)
    (hw : start + ps.length ≤ width) :
    dominanceParity (cutoff width q) (pack width start ps) = dominanceParity q ps := by
  induction ps generalizing start with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons] at hw
    change (below (cutoff width q) (offset width start p) ^^
      dominanceParity (cutoff width q) (pack width (start + 1) ps)) =
      (below q p ^^ dominanceParity q ps)
    rw [offset_correct (by omega), ih _ (by omega)]

/-- Each packed point comes from a raw point at an offset in the indicated interval. -/
theorem mem_pack {width start : Nat} {ps : List Point} {p : Point}
    (hp : p ∈ pack width start ps) :
    ∃ i r, r ∈ ps ∧ start ≤ i ∧ i < start + ps.length ∧ p = offset width i r := by
  induction ps generalizing start with
  | nil => simp [pack] at hp
  | cons x xs ih =>
    rw [pack, List.mem_cons] at hp
    rw [List.length_cons]
    rcases hp with he | ht
    · exact ⟨start, x, List.mem_cons_self, Nat.le_refl _, by omega, he⟩
    · obtain ⟨i, r, hr, hl, hu, he⟩ := ih ht
      exact ⟨i, r, List.mem_cons_of_mem _ hr, by omega, by omega, he⟩

private theorem offset_unique {width i j : Nat} (hi : i < width) (hj : j < width)
    {p q : Point} (h : offset width i p = offset width j q) : i = j := by
  have he : width * p.1 + i = width * q.1 + j :=
    Nat.succ.inj (congrArg Prod.fst h)
  have hr := congrArg (fun x => x % width) he
  simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hr

theorem pack_nodup (width start : Nat) (ps : List Point) (hw : start + ps.length ≤ width) :
    (pack width start ps).Nodup := by
  induction ps generalizing start with
  | nil => simp [pack]
  | cons p ps ih =>
    rw [List.length_cons] at hw
    rw [pack, List.nodup_cons]
    refine ⟨?_, ih _ (by omega)⟩
    intro h
    obtain ⟨i, _, _, hl, hu, he⟩ := mem_pack h
    have := offset_unique (show start < width by omega) (show i < width by omega) he
    omega

/-- Deposits are encoded as an online insertion stream with fixed, public stride. -/
def insertions (B levels width : Nat) (ds : List Deposit) : List Point :=
  pack width 0 (rawStream B levels ds)

theorem insertions_length (B levels width : Nat) (ds : List Deposit) :
    (insertions B levels width ds).length = 4 * ds.length := by
  rw [insertions, pack_length, rawStream_length]

theorem insertions_append (B levels width : Nat) (xs ys : List Deposit) :
    insertions B levels width (xs ++ ys) =
      insertions B levels width xs ++ pack width (4 * xs.length) (rawStream B levels ys) := by
  have he : rawStream B levels (xs ++ ys) = rawStream B levels xs ++ rawStream B levels ys :=
    List.flatMap_append
  simp only [insertions, he, pack_append, Nat.zero_add, rawStream_length]

theorem insertions_nodup {B levels width : Nat} {ds : List Deposit}
    (hw : 4 * ds.length ≤ width) : (insertions B levels width ds).Nodup := by
  apply pack_nodup
  simpa only [Nat.zero_add, rawStream_length] using hw

/-- The point query computes exactly the XOR of all deposited labels traversed. -/
theorem reduction {B levels width : Nat} (hB : 0 < B) (q : Point) (ds : List Deposit)
    (hw : 4 * ds.length ≤ width) :
    dominanceParity (cutoff width q) (insertions B levels width ds) =
      pathParity B levels q ds := by
  rw [insertions, pack_correct, rawStream_correct hB]
  simpa only [Nat.zero_add, rawStream_length] using hw

private theorem raw_axis_bounds {B levels digits u : Nat} (hl : digits ≤ levels)
    (hu : u < B ^ digits) :
    u * B ^ (levels - digits) ≤ B ^ levels ∧
    (u + 1) * B ^ (levels - digits) ≤ B ^ levels := by
  have h := Nat.mul_le_mul_right (B ^ (levels - digits)) (show u + 1 ≤ B ^ digits from hu)
  rw [← Nat.pow_add, Nat.add_sub_of_le hl] at h
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) h, h⟩

theorem raw_bounds {B levels : Nat} {d : Deposit} {p : Point}
    (hd : d.Valid B levels) (hp : p ∈ raw B levels d) :
    p.1 ≤ B ^ levels ∧ p.2 ≤ B ^ levels := by
  obtain ⟨hj, hi, hl, hs, ht⟩ := hd
  have hn : d.sourceDigits ≤ levels := by unfold Deposit.sourceDigits; omega
  obtain ⟨hx, hx'⟩ := raw_axis_bounds hn hs
  obtain ⟨hy, hy'⟩ := raw_axis_bounds (Nat.le_trans hi hl) ht
  cases h : d.bit with
  | false =>
    have he : p = dummy B levels := by simpa [raw, h, List.replicate_succ] using hp
    rw [he]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | true =>
    simp [raw, h, corners] at hp
    rcases hp with h1 | h2 | h3 | h4
    · rw [h1]; exact ⟨hx, hy⟩
    · rw [h2]; exact ⟨hx, hy'⟩
    · rw [h3]; exact ⟨hx', hy⟩
    · rw [h4]; exact ⟨hx', hy'⟩

theorem insertions_in_grid {B levels width : Nat} {ds : List Deposit}
    (hw : 4 * ds.length ≤ width) (hv : ∀ d ∈ ds, d.Valid B levels)
    {p : Point} (hp : p ∈ insertions B levels width ds) :
    InGrid ((B ^ levels + 1) * width) p := by
  obtain ⟨i, r, hr, _, hi, he⟩ := mem_pack hp
  rw [Nat.zero_add, rawStream_length] at hi
  have hlt : i < width := Nat.lt_of_lt_of_le hi hw
  obtain ⟨d, hd, hrd⟩ := List.mem_flatMap.mp hr
  obtain ⟨hx, hy⟩ := raw_bounds (hv d hd) hrd
  rw [he, Nat.mul_comm]
  exact ⟨Nat.succ_pos _, (in_block hlt _ _).mpr hx,
         Nat.succ_pos _, (in_block hlt _ _).mpr hy⟩

theorem cutoff_in_grid {B levels width : Nat} {q : Point}
    (hw : 0 < width) (hq : ValidQuery B levels q) :
    InGrid ((B ^ levels + 1) * width) (cutoff width q) := by
  obtain ⟨hx, hy⟩ := hq
  rw [Nat.mul_comm]
  exact ⟨Nat.mul_pos hw (Nat.succ_pos _), Nat.mul_le_mul_left _ (by omega),
         Nat.mul_pos hw (Nat.succ_pos _), Nat.mul_le_mul_left _ (by omega)⟩

/-- Unit interface combining all cost, stream-validity, and parity properties.
All hypotheses are public parameters, grid bounds, and valid edge labels. -/
theorem dynamic_dominance {B levels width : Nat} (hB : 2 ≤ B) (hw : 0 < width)
    (q : Point) (hq : ValidQuery B levels q) (ds : List Deposit)
    (hc : 4 * ds.length ≤ width) (hv : ∀ d ∈ ds, d.Valid B levels) :
    let ps := insertions B levels width ds
    let side := (B ^ levels + 1) * width
    ps.length = 4 * ds.length ∧ ps.Nodup ∧ (∀ p ∈ ps, InGrid side p) ∧
    InGrid side (cutoff width q) ∧
    dominanceParity (cutoff width q) ps = pathParity B levels q ds := by
  exact ⟨insertions_length _ _ _ _, insertions_nodup hc,
         fun _ hp => insertions_in_grid hc hv hp, cutoff_in_grid hw hq,
         reduction (by omega) q ds hc⟩

/-! ## Enumerating every edge of a butterfly

A label table is indexed by the one-based layer, the source prefix, and the
target prefix. Values at invalid indices are never used. -/
abbrev Labels := Nat → Nat → Nat → Bool

def layerEdges (B i j : Nat) (labels : Labels) : List Deposit :=
  (List.range (B ^ (i + 1 - j))).flatMap fun u =>
    (List.range (B ^ j)).map fun v => ⟨i, j, u, v, labels j u v⟩

def allEdges (B i : Nat) (labels : Labels) : List Deposit :=
  (List.range i).flatMap fun k => layerEdges B i (k + 1) labels

def xorRange (n : Nat) (f : Nat → Bool) : Bool :=
  (List.range n).foldr (fun k b => f k ^^ b) false

/-- One lookup per layer on the butterfly path. -/
def lookupParity (B levels i : Nat) (q : Point) (labels : Labels) : Bool :=
  xorRange i fun k =>
    labels (k + 1) (leading B levels (i + 1 - (k + 1)) q.1)
                   (leading B levels (k + 1) q.2)

private theorem flatMap_size {α : Type} (n length : Nat) (f : Nat → List α)
    (h : ∀ k, k < n → (f k).length = length) :
    ((List.range n).flatMap f).length = n * length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
        ih (fun k hk => h k (by omega)), Nat.succ_mul]
    simp [h n (Nat.lt_succ_self _)]

theorem layerEdges_length (B i j : Nat) (labels : Labels) (hj : j ≤ i) :
    (layerEdges B i j labels).length = B ^ (i + 1) := by
  unfold layerEdges
  rw [flatMap_size _ (B ^ j) _ (by intros; simp)]
  rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]

theorem allEdges_length (B i : Nat) (labels : Labels) :
    (allEdges B i labels).length = i * B ^ (i + 1) := by
  apply flatMap_size
  intro k hk
  exact layerEdges_length _ _ _ _ hk

theorem allEdges_valid {B levels i : Nat} {labels : Labels} (hi : i ≤ levels)
    {d : Deposit} (hd : d ∈ allEdges B i labels) : d.Valid B levels := by
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp hd
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp h
  obtain ⟨v, hv, he⟩ := List.mem_map.mp h
  subst d
  exact ⟨Nat.succ_pos k, List.mem_range.mp hk, hi, List.mem_range.mp hu, List.mem_range.mp hv⟩

theorem pathParity_append (B levels : Nat) (q : Point) (xs ys : List Deposit) :
    pathParity B levels q (xs ++ ys) =
      (pathParity B levels q xs ^^ pathParity B levels q ys) := by
  induction xs with
  | nil => simp [pathParity]
  | cons x xs ih =>
    simp only [List.cons_append, pathParity, List.foldr_cons, Bool.xor_assoc] at ih ⊢
    rw [ih]

/-- In particular an epoch can use a cyclic shift of the edge order. -/
theorem pathParity_perm (B levels : Nat) (q : Point) {xs ys : List Deposit}
    (h : xs.Perm ys) : pathParity B levels q xs = pathParity B levels q ys := by
  induction h with
  | nil => rfl
  | cons d _ ih =>
    simp only [pathParity, List.foldr_cons] at ih ⊢
    rw [ih]
  | swap a b xs =>
    simp only [pathParity, List.foldr_cons, ← Bool.xor_assoc]
    rw [Bool.xor_comm (b.bit && _) (a.bit && _)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem path_flat (B levels : Nat) (q : Point) (n : Nat) (f : Nat → List Deposit) :
    pathParity B levels q ((List.range n).flatMap f) =
      xorRange n (fun k => pathParity B levels q (f k)) := by
  unfold xorRange
  generalize List.range n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, pathParity_append, ih, List.foldr_cons]

private theorem xor_pick (n a : Nat) (f : Nat → Bool) :
    xorRange n (fun k => f k && decide (a = k)) = (f a && decide (a < n)) := by
  induction n with
  | zero => simp [xorRange]
  | succ n ih =>
    have step : ∀ g : Nat → Bool, xorRange (n + 1) g = (xorRange n g ^^ g n) := by
      intro g
      unfold xorRange
      rw [List.range_succ, List.foldr_append]
      generalize List.range n = xs
      induction xs with
      | nil => simp
      | cons x xs h => simp only [List.foldr_cons, ← h, Bool.xor_assoc]
    rw [step, ih]
    by_cases ha : a = n
    · subst a; simp
    · have hh : a < n + 1 ↔ a < n := by omega
      simp [ha, hh]

theorem leading_bound {B levels digits x : Nat} (hB : 0 < B) (hd : digits ≤ levels)
    (hx : x < B ^ levels) : leading B levels digits x < B ^ digits := by
  unfold leading
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hB), ← Nat.pow_add, Nat.add_sub_of_le hd]
  exact hx

theorem layer_lookup {B levels i j : Nat} (hB : 0 < B) (hi : i ≤ levels)
    (hj : 1 ≤ j) (hj' : j ≤ i) {q : Point} (hq : ValidQuery B levels q) (labels : Labels) :
    pathParity B levels q (layerEdges B i j labels) =
      labels j (leading B levels (i + 1 - j) q.1) (leading B levels j q.2) := by
  let x := leading B levels (i + 1 - j) q.1
  let y := leading B levels j q.2
  have hx : x < B ^ (i + 1 - j) := leading_bound hB (by omega) hq.1
  have hy : y < B ^ j := leading_bound hB (by omega) hq.2
  have row (u : Nat) :
      pathParity B levels q
        ((List.range (B ^ j)).map fun v => ⟨i, j, u, v, labels j u v⟩) =
      (labels j u y && decide (x = u)) := by
    simp only [pathParity, List.foldr_map, traverses, Deposit.sourceDigits, ← Bool.and_assoc]
    change xorRange (B ^ j) (fun v => (labels j u v && decide (x = u)) && decide (y = v)) = _
    rw [xor_pick (B ^ j) y (fun v => labels j u v && decide (x = u)), decide_eq_true hy,
        Bool.and_true]
  rw [layerEdges, path_flat]
  simp only [row]
  rw [xor_pick _ x (fun u => labels j u y), decide_eq_true hx, Bool.and_true]

theorem allEdges_lookup {B levels i : Nat} (hB : 0 < B) (hi : i ≤ levels)
    {q : Point} (hq : ValidQuery B levels q) (labels : Labels) :
    pathParity B levels q (allEdges B i labels) = lookupParity B levels i q labels := by
  rw [allEdges, path_flat]
  unfold lookupParity xorRange
  have h :
      ((List.range i).map (fun k => pathParity B levels q (layerEdges B i (k + 1) labels))) =
      ((List.range i).map fun k =>
        labels (k + 1) (leading B levels (i + 1 - (k + 1)) q.1)
                       (leading B levels (k + 1) q.2)) := by
    apply List.map_congr_left
    intro k hk
    exact layer_lookup hB hi (Nat.succ_pos k) (List.mem_range.mp hk) hq _
  simpa only [List.foldr_map] using
    congrArg (fun bits => List.foldr Bool.xor false bits) h

/-- A complete depth-`i` epoch with edge deposits in any order. -/
theorem butterfly_reduction {B levels i width : Nat} (hB : 2 ≤ B) (hi : i ≤ levels)
    {q : Point} (hq : ValidQuery B levels q) (labels : Labels) {ds : List Deposit}
    (hds : ds.Perm (allEdges B i labels)) (hw : 0 < width)
    (hc : 4 * (i * B ^ (i + 1)) ≤ width) :
    let ps := insertions B levels width ds
    let side := (B ^ levels + 1) * width
    ps.length = 4 * (i * B ^ (i + 1)) ∧ ps.Nodup ∧ (∀ p ∈ ps, InGrid side p) ∧
    InGrid side (cutoff width q) ∧
    dominanceParity (cutoff width q) ps = lookupParity B levels i q labels := by
  have hn := hds.length_eq.trans (allEdges_length _ _ _)
  have valid : ∀ d ∈ ds, d.Valid B levels :=
    fun _ hd => allEdges_valid hi (hds.mem_iff.mp hd)
  have result := dynamic_dominance hB hw q hq ds (by rwa [hn]) valid
  simp only [hn, pathParity_perm B levels q hds, allEdges_lookup (by omega) hi hq] at result
  exact result

/-- Outside deposits may be interleaved with a focal epoch in any order. -/
theorem interleaved_reduction {B levels i width : Nat} (hB : 0 < B) (hi : i ≤ levels)
    {q : Point} (hq : ValidQuery B levels q) (labels : Labels) (outside : List Deposit)
    {ds : List Deposit} (hds : ds.Perm (allEdges B i labels ++ outside))
    (hc : 4 * ds.length ≤ width) :
    dominanceParity (cutoff width q) (insertions B levels width ds) =
      (lookupParity B levels i q labels ^^ pathParity B levels q outside) := by
  rw [reduction hB q ds hc, pathParity_perm _ _ _ hds, pathParity_append,
      allEdges_lookup hB hi hq]

end RangeParity.Geometry
