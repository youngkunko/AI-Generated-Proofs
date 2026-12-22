import Std
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Fintype.BigOperators

/-!
# Five thirds for range parity under explicit finite simulation conditions

Lean 4.19.0 and mathlib v4.19.0. This single file has no local imports.
Main statement: RangeParity.Run.five_thirds_of_certificates.
For D epochs, R positive and K = 4 R (C+1) at most D, the expected cost
satisfies D^(5/3) ≤ 200 K cost, conditional on Run.HasCertificates.
RangeParity.batch_filter is an independent unconditional polynomial result.
The construction of the simulation from a general cell-probe implementation
is an open formalization task. See the accompanying repository README.
-/

/-! ## Geometry -/

section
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
end

/-! ## Replay -/

section
/-!
# Adaptive replay with local writes

A query and its random tape have already been fixed when choosing its tree.
A read can select an arbitrary continuation. Both reads and writes consume
one slot. Slots start at zero. A capped execution records every probe and
distinguishes a returned answer from a timeout.

The first-error lemma concerns a test policy which sees the entire past
trace. The actual word is used on a positive test decision, the fallback
word otherwise. Writes update both copies, so a read after a query-local
write cannot be the first error. Static policies model sampled overlays.
-/

namespace RangeParity.Replay

variable {A W R : Type}

abbrev Memory (A W : Type) := A → W
abbrev Mask (A : Type) := A → Bool

inductive Event (A W : Type) where
  | read (addr : A) (word : W)
  | write (addr : A) (word : W)
  deriving DecidableEq

def Event.address : Event A W → A
  | .read a _ => a
  | .write a _ => a

abbrev Trace (A W : Type) := List (Event A W)
abbrev Policy (A W : Type) := Trace A W → A → Bool

inductive Tree (A W R : Type) where
  | halt (answer : R)
  | read (addr : A) (next : W → Tree A W R)
  | write (addr : A) (word : W) (next : Tree A W R)

structure Outcome (A W R : Type) where
  trace : Trace A W
  answer : Option R
  deriving DecidableEq

def Outcome.push (e : Event A W) (o : Outcome A W R) : Outcome A W R :=
  ⟨e :: o.trace, o.answer⟩

def Outcome.request (o : Outcome A W R) (j : Nat) : Option A :=
  (o.trace[j]?).map Event.address

def overlay (m f : Memory A W) (s : Mask A) : Memory A W :=
  fun a => if s a then m a else f a

variable [DecidableEq A]

def put (m : Memory A W) (a : A) (v : W) : Memory A W :=
  fun b => if b = a then v else m b

@[simp] theorem put_same (m : Memory A W) (a : A) (v : W) : put m a v a = v := by
  simp [put]

theorem put_other (m : Memory A W) {a b : A} (v : W) (h : b ≠ a) :
    put m a v b = m b := by
  simp [put, h]

theorem overlay_put (m f : Memory A W) (s : Mask A) (a : A) (v : W) :
    overlay (put m a v) (put f a v) s = put (overlay m f s) a v := by
  funext b
  by_cases h : b = a <;> simp [overlay, put, h]

/-- A halt reached on the last allowed probe still returns its answer. -/
def run : Nat → Tree A W R → Memory A W → Outcome A W R
  | _, .halt r, _ => ⟨[], some r⟩
  | 0, .read .., _ => ⟨[], none⟩
  | 0, .write .., _ => ⟨[], none⟩
  | n + 1, .read a k, m => (run n (k (m a)) m).push (.read a (m a))
  | n + 1, .write a v k, m => (run n k (put m a v)).push (.write a v)

/-- The trace argument stores the completed prefix, absent from the returned suffix. -/
def drive (test : Policy A W) :
    Nat → Tree A W R → Memory A W → Memory A W → Trace A W → Outcome A W R
  | _, .halt r, _, _, _ => ⟨[], some r⟩
  | 0, .read .., _, _, _ => ⟨[], none⟩
  | 0, .write .., _, _, _ => ⟨[], none⟩
  | n + 1, .read a k, m, f, p =>
      let v := if test p a then m a else f a
      (drive test n (k v) m f (p ++ [.read a v])).push (.read a v)
  | n + 1, .write a v k, m, f, p =>
      (drive test n k (put m a v) (put f a v) (p ++ [.write a v])).push (.write a v)

def replay (test : Policy A W) (n : Nat) (t : Tree A W R)
    (m f : Memory A W) : Outcome A W R :=
  drive test n t m f []

theorem run_length_le (n : Nat) (t : Tree A W R) (m : Memory A W) :
    (run n t m).trace.length ≤ n := by
  induction n generalizing t m with
  | zero => cases t <;> simp [run]
  | succ n ih =>
    cases t with
    | halt => simp [run]
    | read a k => simpa [run, Outcome.push] using ih (k (m a)) m
    | write a v k => simpa [run, Outcome.push] using ih k (put m a v)

theorem drive_static (s : Mask A) (n : Nat) (t : Tree A W R)
    (m f : Memory A W) (p : Trace A W) :
    drive (fun _ => s) n t m f p = run n t (overlay m f s) := by
  induction n generalizing t m f p with
  | zero => cases t <;> rfl
  | succ n ih =>
    cases t with
    | halt => rfl
    | read a k =>
      simp only [drive, run, ih]
      rfl
    | write a v k => simp only [drive, run, ih, overlay_put]

theorem replay_static (s : Mask A) (n : Nat) (t : Tree A W R) (m f : Memory A W) :
    replay (fun _ => s) n t m f = run n t (overlay m f s) :=
  drive_static s n t m f []

/-- The address has not been overwritten in the prefix. -/
def Unwritten (p : Trace A W) (a : A) : Prop :=
  ∀ v, Event.write a v ∉ p

/-- A complete witness of a first disagreement, with the same earlier probes. -/
def Divergence (test : Policy A W) (m f : Memory A W) (hist : Trace A W)
    (real sim : Outcome A W R) : Prop :=
  ∃ (p : Trace A W) (a : A) (u v : Trace A W),
    real.trace = p ++ .read a (m a) :: u ∧
    sim.trace = p ++ .read a (f a) :: v ∧
    Unwritten p a ∧ m a ≠ f a ∧ test (hist ++ p) a = false

/-- Induct from an arbitrary history, allowing the test to depend on that history. -/
theorem drive_cases [DecidableEq W] (test : Policy A W) (n : Nat) (t : Tree A W R)
    (m f : Memory A W) (hist : Trace A W) :
    run n t m = drive test n t m f hist ∨
    Divergence test m f hist (run n t m) (drive test n t m f hist) := by
  induction n generalizing t m f hist with
  | zero => cases t <;> exact .inl rfl
  | succ n ih =>
    cases t with
    | halt => exact .inl rfl
    | read a k =>
      by_cases h : (if test hist a then m a else f a) = m a
      · simp only [drive, run, h]
        rcases ih (k (m a)) m f (hist ++ [.read a (m a)]) with eq | diff
        · exact .inl (congrArg (Outcome.push (.read a (m a))) eq)
        · obtain ⟨p, b, u, v, hr, hs, hw, hne, ht⟩ := diff
          right
          refine ⟨.read a (m a) :: p, b, u, v, ?_, ?_, ?_, hne, ?_⟩
          · simp [Outcome.push, hr]
          · simp [Outcome.push, hs]
          · intro x
            simp [hw x]
          · simpa using ht
      · have ht : test hist a = false := by
          cases ha : test hist a <;> simp_all only [↓reduceIte, Bool.false_eq_true,
            not_true_eq_false]
        have hne : m a ≠ f a := by
          intro e
          exact h (by simp [e])
        right
        simp only [drive, run, ht, Bool.false_eq_true, ↓reduceIte]
        refine ⟨[], a, _, _, rfl, rfl, ?_, hne, ?_⟩
        · intro x
          simp
        · simpa using ht
    | write a w k =>
      simp only [drive, run]
      rcases ih k (put m a w) (put f a w) (hist ++ [.write a w]) with eq | diff
      · exact .inl (congrArg (Outcome.push (.write a w)) eq)
      · obtain ⟨p, b, u, v, hr, hs, hw, hne, ht⟩ := diff
        have hba : b ≠ a := by
          intro e
          subst b
          exact hne (by simp)
        rw [put_other m w hba] at hr
        rw [put_other f w hba] at hs
        rw [put_other m w hba, put_other f w hba] at hne
        right
        refine ⟨.write a w :: p, b, u, v, ?_, ?_, ?_, hne, ?_⟩
        · simp [Outcome.push, hr]
        · simp [Outcome.push, hs]
        · intro x
          simp [hw x, hba]
        · simpa using ht


/-- Any disagreement (even a timeout discrepancy) has a first erroneous read. -/
theorem first_error [DecidableEq W] (test : Policy A W) (n : Nat) (t : Tree A W R)
    (m f : Memory A W) (hne : run n t m ≠ replay test n t m f) :
    ∃ (p : Trace A W) (a : A) (u v : Trace A W),
      (run n t m).trace = p ++ .read a (m a) :: u ∧
      (replay test n t m f).trace = p ++ .read a (f a) :: v ∧
      Unwritten p a ∧ m a ≠ f a ∧ test p a = false := by
  have h := (drive_cases test n t m f []).resolve_left hne
  simpa only [Divergence, replay, List.nil_append] using h

/-- Read the first access if it was a read. A first write hides the original word. -/
def original : Trace A W → A → Option W
  | [], _ => none
  | .read a v :: p, b => if b = a then some v else original p b
  | .write a _ :: p, b => if b = a then none else original p b

theorem original_before_write (p u : Trace A W) (a : A) (v : W) (h : Unwritten p a) :
    ∃ w, original (p ++ .read a v :: u) a = some w := by
  induction p with
  | nil => exact ⟨v, by simp [original]⟩
  | cons e p ih =>
    have hp : Unwritten p a := fun x hm => h x (List.mem_cons_of_mem _ hm)
    obtain ⟨w, hw⟩ := ih hp
    cases e with
    | read b y =>
      by_cases hab : a = b
      · exact ⟨y, by simp [original, hab]⟩
      · exact ⟨w, by simp [original, hab, hw]⟩
    | write b y =>
      have hab : a ≠ b := by
        intro eq
        subst b
        exact h y (by simp)
      exact ⟨w, by simp [original, hab, hw]⟩

/-- The first original read in any true prefix agrees with initial memory. -/
theorem original_true (n : Nat) (t : Tree A W R) (m : Memory A W) (j : Nat) (a : A)
    (v : W) (h : original ((run n t m).trace.take j) a = some v) : m a = v := by
  induction n generalizing t m j with
  | zero => cases t <;> simp [run, original] at h
  | succ n ih =>
    cases j with
    | zero => simp [original] at h
    | succ j =>
      cases t with
      | halt => simp [run, original] at h
      | read b k =>
        by_cases hab : a = b
        · subst b
          simpa [run, Outcome.push, original] using h
        · apply ih (k (m b)) m j
          simpa [run, Outcome.push, original, hab] using h
      | write b x k =>
        by_cases hab : a = b
        · simp [run, Outcome.push, original, hab] at h
        · rw [← put_other m x hab]
          apply ih k (put m b x) j
          simpa [run, Outcome.push, original, hab] using h

/-- The mask covers every changed original word that the prefix actually reads. -/
def Covers (m f : Memory A W) (s : Mask A) (p : Trace A W) : Prop :=
  ∀ a v, original p a = some v → m a ≠ f a → s a = true

variable [DecidableEq W]

/-- Replaying a prefix also preserves the request immediately after it. -/
theorem overlay_prefix (n : Nat) (t : Tree A W R) (m f : Memory A W)
    (s : Mask A) (j : Nat) (h : Covers m f s ((run n t m).trace.take j)) :
    (run n t (overlay m f s)).trace.take j = (run n t m).trace.take j ∧
    (run n t (overlay m f s)).request j = (run n t m).request j := by
  rw [← replay_static s n t m f]
  rcases drive_cases (fun _ => s) n t m f [] with eq | diff
  · change run n t m = replay (fun _ => s) n t m f at eq
    rw [eq]
    exact ⟨rfl, rfl⟩
  · obtain ⟨p, a, u, v, hr, hs, hw, hne, ht⟩ := diff
    change (replay (fun _ => s) n t m f).trace = _ at hs
    change s a = false at ht
    have hle : j ≤ p.length := by
      apply Nat.le_of_not_lt
      intro hj
      obtain ⟨w, ho⟩ := original_before_write p (u.take (j - p.length - 1)) a (m a) hw
      have htake : (run n t m).trace.take j =
          p ++ .read a (m a) :: u.take (j - p.length - 1) := by
        rw [hr]
        conv => lhs; arg 1; rw [show j = p.length + (j - p.length - 1 + 1) by omega]
        rw [List.take_append, List.take_succ_cons]
      rw [htake] at h
      exact Bool.noConfusion ((h a w ho hne).symm.trans ht)
    constructor
    · rw [hr, hs, List.take_append_of_le_length hle, List.take_append_of_le_length hle]
    · unfold Outcome.request
      rw [hr, hs]
      rcases Nat.lt_or_eq_of_le hle with hj | hj
      · rw [List.getElem?_append_left hj, List.getElem?_append_left hj]
      · subst j
        rw [List.getElem?_append_right (Nat.le_refl _),
            List.getElem?_append_right (Nat.le_refl _)]
        simp [Event.address]

/-- Full coverage yields exactly the same trace, answer and timeout behavior. -/
theorem overlay_exact (n : Nat) (t : Tree A W R) (m f : Memory A W)
    (s : Mask A) (h : Covers m f s (run n t m).trace) :
    run n t (overlay m f s) = run n t m := by
  rw [← replay_static s n t m f]
  symm
  rcases drive_cases (fun _ => s) n t m f [] with eq | diff
  · exact eq
  · obtain ⟨p, a, u, _, hr, _, hw, hne, ht⟩ := diff
    rw [hr] at h
    obtain ⟨w, ho⟩ := original_before_write p u a (m a) hw
    exact Bool.noConfusion ((h a w ho hne).symm.trans ht)

/-- Seen changes are detectable from the transcript and fallback alone. -/
def changedSeen (f : Memory A W) (p : Trace A W) : Mask A := fun a =>
  match original p a with
  | none => false
  | some v => decide (v ≠ f a)

/-- The union of a sample with the changed original words in a prefix. -/
def force (f : Memory A W) (s : Mask A) (p : Trace A W) : Mask A :=
  fun a => s a || changedSeen f p a

/-- Locally reconstruct an overlay from an already available sample and replies. -/
def patch (sample : Memory A W) (p : Trace A W) : Memory A W :=
  fun a => (original p a).getD (sample a)

theorem force_covers (n : Nat) (t : Tree A W R) (m f : Memory A W)
    (s : Mask A) (j : Nat) :
    Covers m f (force f s ((run n t m).trace.take j)) ((run n t m).trace.take j) := by
  intro a v hv hne
  have ha := original_true n t m j a v hv
  subst v
  simp [force, changedSeen, hv, hne]

theorem patch_eq_overlay (n : Nat) (t : Tree A W R) (m f : Memory A W)
    (s : Mask A) (j : Nat) :
    patch (overlay m f s) ((run n t m).trace.take j) =
      overlay m f (force f s ((run n t m).trace.take j)) := by
  funext a
  cases hv : original ((run n t m).trace.take j) a with
  | none => simp [patch, overlay, force, changedSeen, hv]
  | some v =>
    have ha := original_true n t m j a v hv
    subst v
    by_cases he : m a = f a <;> simp [patch, overlay, force, changedSeen, hv, he]

/-- No independence or distributional hypotheses on the extra sample are needed. -/
theorem force_prefix (n : Nat) (t : Tree A W R) (m f : Memory A W)
    (s : Mask A) (j : Nat) :
    let p := (run n t m).trace.take j
    let observed := run n t (overlay m f (force f s p))
    observed.trace.take j = p ∧ observed.request j = (run n t m).request j :=
  overlay_prefix n t m f _ j (force_covers n t m f s j)

theorem force_exact (n : Nat) (t : Tree A W R) (m f : Memory A W)
    (s : Mask A) :
    run n t (overlay m f (force f s (run n t m).trace)) = run n t m := by
  have h := force_covers n t m f s n
  rw [List.take_of_length_le (run_length_le n t m)] at h
  exact overlay_exact n t m f _ h

/-- A publication gives the true word directly. Otherwise a caller-specified
predicate (for example a frequency cutoff) is evaluated on the local overlay.
The only memory inputs needed for deciding whether to test are public. -/
def localPolicy (sample : Memory A W) (published : Nat → A → Bool)
    (eligible : Memory A W → Nat → A → Bool) : Policy A W :=
  fun p a => published p.length a || eligible (patch sample p) p.length a

/-- The deterministic implication used before applying a mask law. At the
first omission the *direct* execution on the restored sample requests the
same address. That address differs from fallback, was unpublished, and
failed the eligibility test on that restored sample. -/
theorem first_omission (n : Nat) (t : Tree A W R) (m f : Memory A W) (s : Mask A)
    (published : Nat → A → Bool) (eligible : Memory A W → Nat → A → Bool)
    (hne : run n t m ≠ replay (localPolicy (overlay m f s) published eligible) n t m f) :
    ∃ (j : Nat) (a : A), j < n ∧
      let p := (run n t m).trace.take j
      let restored := overlay m f (force f s p)
      (replay (localPolicy (overlay m f s) published eligible) n t m f).trace.take j = p ∧
      (run n t m).request j = some a ∧
      (run n t restored).trace.take j = p ∧
      (run n t restored).request j = some a ∧
      Unwritten p a ∧ m a ≠ f a ∧ published j a = false ∧ eligible restored j a = false := by
  obtain ⟨p, a, u, v, hr, hs, hw, hc, ht⟩ :=
    first_error (localPolicy (overlay m f s) published eligible) n t m f hne
  have hj : p.length < n := by
    have h := run_length_le n t m
    rw [hr, List.length_append, List.length_cons] at h
    omega
  have htake : (run n t m).trace.take p.length = p := by
    rw [hr, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have haddr : (run n t m).request p.length = some a := by
    unfold Outcome.request
    rw [hr, List.getElem?_append_right (Nat.le_refl _)]
    simp [Event.address]
  have hpatch := patch_eq_overlay n t m f s p.length
  rw [htake] at hpatch
  simp only [localPolicy, Bool.or_eq_false_iff, hpatch] at ht
  have hagree := force_prefix n t m f s p.length
  dsimp only at hagree
  rw [htake, haddr] at hagree
  refine ⟨p.length, a, hj, ?_⟩
  dsimp only
  rw [htake]
  refine ⟨?_, haddr, hagree.1, hagree.2, hw, hc, ht⟩
  rw [hs, List.take_append_of_le_length (Nat.le_refl _), List.take_length]

end RangeParity.Replay
end

/-! ## Mask -/

section
/-!
# Independent samples and the two local overlay bounds

The universe is a duplicate-free address list.  Each entry is sampled independently.
The prefix set may depend on the query, but must be fixed before the sample.
All bounds below are multiplied by the appropriate power of the sampling probability.
-/

noncomputable section
namespace RangeParity.Mask

variable {A : Type*} [DecidableEq A] {p : ℝ} {xs : List A}

/-- Integrate a test function against the independent inclusion mask. -/
def expect (p : ℝ) : List A → (Finset A → ℝ) → ℝ
  | [], f => f ∅
  | a :: ys, f => p * expect p ys (fun R => f (insert a R)) + (1 - p) * expect p ys f

theorem expect_const (p : ℝ) (xs : List A) (x : ℝ) :
    expect p xs (fun _ => x) = x := by
  induction xs with
  | nil => rfl
  | cons a ys ih =>
    simp only [expect, ih]
    ring

theorem expect_congr {f g : Finset A → ℝ}
    (h : ∀ R, R ⊆ xs.toFinset → f R = g R) : expect p xs f = expect p xs g := by
  induction xs generalizing f g with
  | nil => exact h ∅ (Finset.empty_subset _)
  | cons a ys ih =>
    rw [expect, expect]
    have h₁ : ∀ R : Finset A, R ⊆ ys.toFinset → f (insert a R) = g (insert a R) := by
      intro R hR
      apply h
      rw [List.toFinset_cons]
      exact Finset.insert_subset_insert a hR
    have h₂ : ∀ R, R ⊆ ys.toFinset → f R = g R := by
      intro R hR
      apply h
      rw [List.toFinset_cons]
      exact hR.trans (Finset.subset_insert _ _)
    rw [ih (f := fun R => f (insert a R)) (g := fun R => g (insert a R)) h₁, ih h₂]

theorem expect_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Finset A → ℝ}
    (h : ∀ R, f R ≤ g R) : expect p xs f ≤ expect p xs g := by
  induction xs generalizing f g with
  | nil => exact h ∅
  | cons a ys ih =>
    rw [expect, expect]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun R => h (insert a R))) hp)
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hp'))

theorem expect_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) {f : Finset A → ℝ}
    (h : ∀ R, 0 ≤ f R) : 0 ≤ expect p xs f := by
  simpa only [expect_const] using
    (expect_mono (xs := xs) (f := fun _ => 0) (g := f) hp hp' h)

/-- Forcing a fixed set into the mask gives exactly the law of covering it,
with the normalizing factor kept on the left. -/
theorem force_eq (p : ℝ) (hn : xs.Nodup) (P : Finset A) (hP : P ⊆ xs.toFinset)
    (f : Finset A → ℝ) :
    p ^ P.card * expect p xs (fun R => f (R ∪ P)) =
      expect p xs (fun R => if P ⊆ R then f R else 0) := by
  induction xs generalizing P f with
  | nil =>
    have h : P = ∅ := Finset.subset_empty.mp (by simpa using hP)
    simp [h, expect]
  | cons a ys ih =>
    obtain ⟨ha, hy⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons] at hP
    rw [expect, expect]
    by_cases haP : a ∈ P
    · have htail : expect p ys (fun R => if P ⊆ R then f R else 0) = 0 := by
        refine Eq.trans ?_ (expect_const p ys (0 : ℝ))
        apply expect_congr
        intro R hR
        exact if_neg fun (h : P ⊆ R) => ha (List.mem_toFinset.mp (hR (h haP)))
      have hstep := ih hy (P.erase a) (Finset.subset_insert_iff.mp hP)
        (fun R => f (insert a R))
      simp only [← Finset.union_insert, Finset.insert_erase haP] at hstep
      have hsame (R : Finset A) : insert a R ∪ P = R ∪ P := by
        rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right R haP)]
      simp only [hsame, Finset.subset_insert_iff, htail, mul_zero, add_zero]
      rw [← hstep, ← Finset.card_erase_add_one haP, pow_succ]
      ring
    · have hyP : P ⊆ ys.toFinset := (Finset.subset_insert_iff_of_not_mem haP).mp hP
      have hstep := ih hy P hyP (fun R => f (insert a R))
      simp only [Finset.insert_union, Finset.subset_insert_iff_of_not_mem haP]
      rw [← hstep, ← ih hy P hyP f]
      ring

theorem force_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : xs.Nodup)
    {P : Finset A} (hP : P ⊆ xs.toFinset) {c : ℕ} (hc : P.card ≤ c)
    {f : Finset A → ℝ} (hf : ∀ R, 0 ≤ f R) :
    p ^ c * expect p xs (fun R => f (R ∪ P)) ≤ expect p xs f := by
  calc
    _ ≤ p ^ P.card * expect p xs (fun R => f (R ∪ P)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hp' hc)
        (expect_nonneg hp hp' (fun R => hf (R ∪ P)))
    _ = _ := force_eq p hn P hP f
    _ ≤ _ := by
      apply expect_mono hp hp'
      intro R
      split
      · exact le_rfl
      · exact hf R

variable {Q : Type*} {qs : Finset Q} {μ : Q → ℝ}

theorem expect_weighted_sum (p : ℝ) (xs : List A) (qs : Finset Q) (μ : Q → ℝ)
    (g : Finset A → Q → ℝ) :
    (∑ q ∈ qs, μ q * expect p xs (fun R => g R q)) =
      expect p xs (fun R => ∑ q ∈ qs, μ q * g R q) := by
  induction xs generalizing g with
  | nil => rfl
  | cons a ys ih =>
    simp only [expect]
    rw [← ih (fun R q => g (insert a R) q), ← ih g, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring

/-- Probability of an event on a query and an independent mask. -/
def eventProb (p : ℝ) (xs : List A) (qs : Finset Q) (μ : Q → ℝ)
    (bad : Q → Finset A → Bool) : ℝ :=
  ∑ q ∈ qs, μ q * expect p xs (fun R => if bad q R then 1 else 0)

/-- The change of measure applies separately to each query, before
dropping the restriction to correct prefixes. -/
theorem event_le (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hμ : ∀ q ∈ qs, 0 ≤ μ q) (P : Q → Finset A) {c : ℕ}
    (hP : ∀ q ∈ qs, P q ⊆ xs.toFinset) (hc : ∀ q ∈ qs, (P q).card ≤ c)
    (bad : Q → Finset A → Bool) (g : Finset A → Q → ℝ)
    (hg : ∀ R q, 0 ≤ g R q) (hbad : ∀ q ∈ qs, ∀ R, bad q R = true → 1 ≤ g (R ∪ P q) q)
    {B : ℝ} (hB : ∀ R, (∑ q ∈ qs, μ q * g R q) ≤ B) :
    p ^ c * eventProb p xs qs μ bad ≤ B := by
  unfold eventProb
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ q ∈ qs, μ q * expect p xs (fun R => g R q) := by
      apply Finset.sum_le_sum
      intro q hq
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hμ q hq)
      refine le_trans ?_ (force_le hp hp' hn (hP q hq) (hc q hq)
        (f := fun S => g S q) (fun S => hg S q))
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp c)
      apply expect_mono hp hp'
      intro R
      split
      · exact hbad q hq R (by assumption)
      · exact hg _ _
    _ ≤ B := by
      rw [expect_weighted_sum]
      exact le_trans (expect_mono hp hp' (g := fun _ => B) hB)
        (expect_const p xs B).le

/-- Mass of a single address under a query distribution. -/
def freq (qs : Finset Q) (μ : Q → ℝ) (visit : Q → A) (a : A) : ℝ :=
  ∑ q ∈ qs, if visit q = a then μ q else 0

theorem freq_nonneg (hμ : ∀ q ∈ qs, 0 ≤ μ q) (visit : Q → A) (a : A) :
    0 ≤ freq qs μ visit a := by
  apply Finset.sum_nonneg
  intro q hq
  split
  · exact hμ q hq
  · exact le_rfl

theorem freq_on_set (qs : Finset Q) (μ : Q → ℝ) (visit : Q → A) (S : Finset A) :
    (∑ q ∈ qs, μ q * (if visit q ∈ S then 1 else 0)) =
      ∑ a ∈ S, freq qs μ visit a := by
  unfold freq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_ite_eq]
  split <;> simp

theorem freq_total_le (hμ : ∀ q ∈ qs, 0 ≤ μ q) (hμsum : (∑ q ∈ qs, μ q) ≤ 1)
    (visit : Q → A) (S : Finset A) : (∑ a ∈ S, freq qs μ visit a) ≤ 1 := by
  rw [← freq_on_set]
  refine le_trans ?_ hμsum
  apply Finset.sum_le_sum
  intro q hq
  split
  · exact (mul_one _).le
  · simpa using hμ q hq

/-- A wrong omitted change on a correct prefix must be reproduced as a
low-frequency changed request on the forced overlay. The prefix may depend
on the query; no assumption is needed on the length of a wrong continuation. -/
theorem first_omission (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hμ : ∀ q ∈ qs, 0 ≤ μ q) (P : Q → Finset A) {c : ℕ}
    (hP : ∀ q ∈ qs, P q ⊆ xs.toFinset) (hc : ∀ q ∈ qs, (P q).card ≤ c)
    (C : Finset A) {τ : ℝ} (hτ : 0 ≤ τ)
    (sim : Finset A → Q → A) (bad : Q → Finset A → Bool)
    (hbad : ∀ q ∈ qs, ∀ R, bad q R = true →
      sim (R ∪ P q) q ∈ C ∧ freq qs μ (sim (R ∪ P q)) (sim (R ∪ P q) q) < τ) :
    p ^ c * eventProb p xs qs μ bad ≤ (C.card : ℝ) * τ := by
  let S := fun R => C.filter (fun a => freq qs μ (sim R) a < τ)
  refine event_le hp hp' hn hμ P hP hc bad
    (fun R q => if sim R q ∈ S R then 1 else 0) ?_ ?_ ?_
  · intro R q
    dsimp only
    split <;> simp
  · intro q hq R he
    have hm : sim (R ∪ P q) q ∈ S (R ∪ P q) := Finset.mem_filter.mpr (hbad q hq R he)
    dsimp only
    rw [if_pos hm]
  · intro R
    rw [freq_on_set]
    calc
      _ ≤ ∑ _a ∈ S R, τ := by
        apply Finset.sum_le_sum
        intro a ha
        exact (Finset.mem_filter.mp ha).2.le
      _ ≤ (C.card : ℝ) * τ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (Finset.card_le_card (Finset.filter_subset _ C))) hτ

/-- A test on an address with low true frequency requires high simulated
frequency. The address used here is always the *true* request. -/
theorem low_test (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hμ : ∀ q ∈ qs, 0 ≤ μ q) (hμsum : (∑ q ∈ qs, μ q) ≤ 1)
    (P : Q → Finset A) {c : ℕ}
    (hP : ∀ q ∈ qs, P q ⊆ xs.toFinset) (hc : ∀ q ∈ qs, (P q).card ≤ c)
    {τ L : ℝ} (hτ : 0 < τ) (hL : 0 ≤ L)
    (real : Q → A) (sim : Finset A → Q → A) (bad : Q → Finset A → Bool)
    (hbad : ∀ q ∈ qs, ∀ R, bad q R = true →
      freq qs μ real (real q) < L ∧ τ ≤ freq qs μ (sim (R ∪ P q)) (real q)) :
    p ^ c * eventProb p xs qs μ bad * τ ≤ L := by
  let S := fun R => (qs.image real).filter
    (fun a => freq qs μ real a < L ∧ τ ≤ freq qs μ (sim R) a)
  apply (le_div_iff₀ hτ).mp
  refine event_le hp hp' hn hμ P hP hc bad
    (fun R q => if real q ∈ S R then 1 else 0) ?_ ?_ ?_
  · intro R q
    dsimp only
    split <;> simp
  · intro q hq R he
    have hm : real q ∈ S (R ∪ P q) := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem real hq, hbad q hq R he⟩
    dsimp only
    rw [if_pos hm]
  · intro R
    rw [freq_on_set, le_div_iff₀ hτ, Finset.sum_mul]
    calc
      _ ≤ ∑ a ∈ S R, L * freq qs μ (sim R) a := by
        apply Finset.sum_le_sum
        intro a ha
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp ha).2
        exact mul_le_mul h₁.le h₂ hτ.le hL
      _ ≤ L := by
        rw [← Finset.mul_sum]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (freq_total_le hμ hμsum (sim R) (S R)) hL

variable {I : Type*}

/-- Union bound with all slot events evaluated on the same mask.
In particular no independence between successive slots is used. -/
theorem slot_union (hp : 0 ≤ p) (hp' : p ≤ 1) (hμ : ∀ q ∈ qs, 0 ≤ μ q)
    (J : Finset I) (bad : Q → Finset A → Bool) (slot : I → Q → Finset A → Bool)
    (cover : ∀ q ∈ qs, ∀ R, bad q R = true → ∃ j ∈ J, slot j q R = true)
    {B : ℝ} (bound : ∀ j ∈ J, eventProb p xs qs μ (slot j) ≤ B) :
    eventProb p xs qs μ bad ≤ (J.card : ℝ) * B := by
  calc
    _ ≤ ∑ j ∈ J, eventProb p xs qs μ (slot j) := by
      unfold eventProb
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro q hq
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hμ q hq)
      have he := expect_weighted_sum p xs J (fun _ => 1)
        (fun R j => if slot j q R then 1 else 0)
      simp only [one_mul] at he
      rw [he]
      apply expect_mono hp hp'
      intro R
      have hnonneg (j : I) (_ : j ∈ J) :
          (0 : ℝ) ≤ if slot j q R then 1 else 0 := by split <;> simp
      split
      next ht =>
        obtain ⟨j, hj, hv⟩ := cover q hq R ht
        simpa only [hv, if_true] using Finset.single_le_sum hnonneg hj
      next => exact Finset.sum_nonneg hnonneg
    _ ≤ _ := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum bound

/-- Slotwise omission and low-test bounds with the parameters of the
time-tail argument. Every query uses one mask shared across all slots.
If a prefix exceeds the cap, the slot event can be set to false there
and its forced set replaced by the empty set. -/
theorem overlay_errors (hp : 0 < p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hμ : ∀ q ∈ qs, 0 ≤ μ q) (hμsum : (∑ q ∈ qs, μ q) ≤ 1)
    (J : Finset I) (C : Finset A) (P : I → Q → Finset A) {c : ℕ}
    (hP : ∀ j ∈ J, ∀ q ∈ qs, P j q ⊆ xs.toFinset)
    (hc : ∀ j ∈ J, ∀ q ∈ qs, (P j q).card ≤ c)
    {s U : ℝ} (hs : 0 < s) (hU : 0 < U)
    (hC : (C.card : ℝ) ≤ s * U ^ 4) (hT : (J.card : ℝ) ≤ U ^ 2)
    (real : I → Q → A) (sim : I → Finset A → Q → A)
    (miss test : I → Q → Finset A → Bool)
    (someMiss someTest : Q → Finset A → Bool)
    (coverM : ∀ q ∈ qs, ∀ R, someMiss q R = true → ∃ j ∈ J, miss j q R = true)
    (coverT : ∀ q ∈ qs, ∀ R, someTest q R = true → ∃ j ∈ J, test j q R = true)
    (hmiss : ∀ j ∈ J, ∀ q ∈ qs, ∀ R, miss j q R = true →
      sim j (R ∪ P j q) q ∈ C ∧
      freq qs μ (sim j (R ∪ P j q)) (sim j (R ∪ P j q) q) < p^c / (s * U^16))
    (htest : ∀ j ∈ J, ∀ q ∈ qs, ∀ R, test j q R = true →
      freq qs μ (real j) (real j q) < p^c / (s * U^16) * p^c / U^16 ∧
      p^c / (s * U^16) ≤ freq qs μ (sim j (R ∪ P j q)) (real j q)) :
    eventProb p xs qs μ someMiss ≤ 1 / U^10 ∧
    eventProb p xs qs μ someTest ≤ 1 / U^14 := by
  have hpc : 0 < p^c := pow_pos hp _
  have hτ : 0 < p^c / (s * U^16) := div_pos hpc (mul_pos hs (pow_pos hU _))
  have hL : 0 < p^c / (s * U^16) * p^c / U^16 :=
    div_pos (mul_pos hτ hpc) (pow_pos hU _)
  constructor
  · refine le_trans (slot_union hp.le hp' hμ J someMiss miss coverM (B := 1 / U^12) ?_) ?_
    · intro j hj
      have he := first_omission hp.le hp' hn hμ (P j) (hP j hj) (hc j hj)
        C hτ.le (sim j) (miss j) (hmiss j hj)
      apply le_of_mul_le_mul_left _ hpc
      refine le_trans he ?_
      calc
        _ ≤ s * U^4 * (p^c / (s * U^16)) := mul_le_mul_of_nonneg_right hC hτ.le
        _ = p^c * (1 / U^12) := by field_simp; ring
    · calc
        _ ≤ U^2 * (1 / U^12) := mul_le_mul_of_nonneg_right hT
          (div_nonneg zero_le_one (pow_pos hU _).le)
        _ = 1 / U^10 := by field_simp; ring
  · refine le_trans (slot_union hp.le hp' hμ J someTest test coverT (B := 1 / U^16) ?_) ?_
    · intro j hj
      have he := low_test hp.le hp' hn hμ hμsum (P j) (hP j hj) (hc j hj)
        hτ hL.le (real j) (sim j) (test j) (htest j hj)
      apply le_of_mul_le_mul_left _ hpc
      apply le_of_mul_le_mul_right _ hτ
      refine le_trans he ?_
      exact le_of_eq (by ring)
    · calc
        _ ≤ U^2 * (1 / U^16) := mul_le_mul_of_nonneg_right hT
          (div_nonneg zero_le_one (pow_pos hU _).le)
        _ = 1 / U^14 := by field_simp; ring

end RangeParity.Mask
end
end

/-! ## Overlay -/

section
/-!
# Applying the finite mask law to adaptive replay

Each slot returns an optional address. The absent address (a halted run)
is kept as its own outcome when computing frequencies, but it is never
sampled or counted as a change. The sample lives only on a finite set
covering the differences between the original and fallback memories.
-/

noncomputable section
namespace RangeParity.Overlay

open RangeParity.Replay

variable {A W B Q : Type} [DecidableEq A] [DecidableEq W]

/-- The finite mask as the Boolean mask used by the operational semantics. -/
def bits (S : Finset (Option A)) : Replay.Mask A :=
  fun a => decide (some a ∈ S)

/-- Distinct original changes read in a prefix, represented by real addresses. -/
def seen (C : Finset A) (f : Memory A W) (hist : Trace A W) : Finset (Option A) :=
  (C.filter (fun a => changedSeen f hist a = true)).image some

theorem seen_subset (C : Finset A) (f : Memory A W) (hist : Trace A W) :
    seen C f hist ⊆ C.image some :=
  Finset.image_subset_image (Finset.filter_subset _ C)

/-- Identity of the discrete forced mask and the replay's local restoration. -/
theorem restore (C : Finset A) (m f : Memory A W)
    (hC : ∀ a, m a ≠ f a → a ∈ C)
    (n : ℕ) (t : Tree A W B) (j : ℕ) (S : Finset (Option A)) :
    bits (S ∪ seen C f ((run n t m).trace.take j)) =
      force f (bits S) ((run n t m).trace.take j) := by
  funext a
  have hseen : changedSeen f ((run n t m).trace.take j) a = true → a ∈ C := by
    intro h
    unfold changedSeen at h
    cases he : original ((run n t m).trace.take j) a with
    | none => simp [he] at h
    | some v =>
      have hm := original_true n t m j a v he
      apply hC
      simpa [he, hm] using h
  simp [bits, seen, force, and_iff_right_of_imp hseen]

/-- A query family with its capped execution and input distribution. -/
structure Experiment (A W B Q : Type) where
  queries : Finset Q
  weight : Q → ℝ
  depth : ℕ
  tree : Q → Tree A W B
  memory : Memory A W
  fallback : Memory A W
  changes : Finset A
  published : ℕ → A → Bool

namespace Experiment

variable (E : Experiment A W B Q)

def support : Finset (Option A) := E.changes.image some

def actual (q : Q) := run E.depth (E.tree q) E.memory

def hist (j : ℕ) (q : Q) := (E.actual q).trace.take j

def prefixSet (j : ℕ) (q : Q) := seen E.changes E.fallback (E.hist j q)

/-- The only events of interest occur while the true prefix is within budget.
For the remaining prefixes we can substitute the empty forcing set. -/
def capped (c j : ℕ) (q : Q) : Finset (Option A) :=
  if (E.prefixSet j q).card ≤ c then E.prefixSet j q else ∅

theorem capped_subset (c j : ℕ) (q : Q) :
    E.capped c j q ⊆ E.support.toList.toFinset := by
  rw [Finset.toList_toFinset]
  unfold capped
  split
  · exact seen_subset _ _ _
  · exact Finset.empty_subset _

theorem capped_card (c j : ℕ) (q : Q) : (E.capped c j q).card ≤ c := by
  unfold capped
  split
  · assumption
  · simp

def sample (S : Finset (Option A)) :=
  overlay E.memory E.fallback (bits S)

def addr (m : Memory A W) (j : ℕ) (q : Q) :=
  (run E.depth (E.tree q) m).request j

def sim (j : ℕ) (S : Finset (Option A)) := E.addr (E.sample S) j

def eligible (τ : ℝ) (m : Memory A W) (j : ℕ) (a : A) : Bool :=
  decide (τ ≤ RangeParity.Mask.freq E.queries E.weight (E.addr m j) (some a))

def simulated (τ : ℝ) (q : Q) (S : Finset (Option A)) :=
  replay (localPolicy (E.sample S) E.published (E.eligible τ))
    E.depth (E.tree q) E.memory E.fallback

theorem capped_restore (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes)
    {c j : ℕ} {q : Q} (h : (E.prefixSet j q).card ≤ c) (S : Finset (Option A)) :
    E.sample (S ∪ E.capped c j q) =
      overlay E.memory E.fallback (force E.fallback (bits S) (E.hist j q)) := by
  unfold capped sample
  rw [if_pos h, show bits (S ∪ E.prefixSet j q) = _ from
    restore E.changes E.memory E.fallback hC E.depth (E.tree q) j S]
  rfl

open scoped Classical

/-- An actual discrepancy, excluding executions that exceed the budget on
a prefix on which the two traces still agree. No cap is assumed after a
disagreement. -/
def discrepancy (c : ℕ) (τ : ℝ) (q : Q) (S : Finset (Option A)) : Bool :=
  decide (E.actual q ≠ E.simulated τ q S ∧
    ∀ j < E.depth, (E.simulated τ q S).trace.take j = E.hist j q →
      (E.prefixSet j q).card ≤ c)

/-- The bad test event evaluates eligibility on the actual locally patched
sample, restricted to an agreeing prefix with at most c changes. -/
def unlikelyTest (c : ℕ) (τ L : ℝ) (q : Q) (S : Finset (Option A)) : Bool :=
  decide (∃ j < E.depth, ∃ a,
    (E.simulated τ q S).trace.take j = E.hist j q ∧
    (E.prefixSet j q).card ≤ c ∧ E.addr E.memory j q = some a ∧
    RangeParity.Mask.freq E.queries E.weight (E.addr E.memory j) (some a) < L ∧
    E.published j a = false ∧
    E.eligible τ (patch (E.sample S) ((E.simulated τ q S).trace.take j)) j a = true)

/-- A direct low-frequency change after restoring the seen words. -/
def missAt (c : ℕ) (τ : ℝ) (j : ℕ) (q : Q) (S : Finset (Option A)) : Bool :=
  let v := E.sim j (S ∪ E.capped c j q)
  decide (v q ∈ E.support ∧ RangeParity.Mask.freq E.queries E.weight v (v q) < τ)

def testAt (c : ℕ) (τ L : ℝ) (j : ℕ) (q : Q) (S : Finset (Option A)) : Bool :=
  let a := E.addr E.memory j q
  decide (RangeParity.Mask.freq E.queries E.weight (E.addr E.memory j) a < L ∧
    τ ≤ RangeParity.Mask.freq E.queries E.weight (E.sim j (S ∪ E.capped c j q)) a)

/-- The operational first-omission witness implies the event needed by the
finite mask argument. -/
theorem cover_miss (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes)
    {c : ℕ} {τ : ℝ} {q : Q} {S : Finset (Option A)}
    (h : E.discrepancy c τ q S = true) :
    ∃ j ∈ Finset.range E.depth, E.missAt c τ j q S = true := by
  unfold discrepancy at h
  obtain ⟨hne,hbudget⟩ := of_decide_eq_true h
  obtain ⟨j, a, hj, hw⟩ := Replay.first_omission E.depth (E.tree q)
    E.memory E.fallback (bits S) E.published (E.eligible τ) hne
  dsimp only at hw
  obtain ⟨hprefix, _, _, hreq, _, hdiff, _, hel⟩ := hw
  have hcap := hbudget j hj hprefix
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  let restored := overlay E.memory E.fallback (force E.fallback (bits S) (E.hist j q))
  have hv : E.sim j (S ∪ E.capped c j q) = E.addr restored j := by
    unfold sim
    rw [E.capped_restore hC hcap]
  have ha : E.addr restored j q = some a := hreq
  have hlow : RangeParity.Mask.freq E.queries E.weight (E.addr restored j) (some a) < τ :=
    lt_of_not_ge (of_decide_eq_false hel)
  unfold missAt
  dsimp only
  rw [hv, ha]
  exact decide_eq_true ⟨Finset.mem_image_of_mem some (hC a hdiff), hlow⟩

theorem cover_test (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes)
    {c : ℕ} {τ L : ℝ} {q : Q} {S : Finset (Option A)}
    (h : E.unlikelyTest c τ L q S = true) :
    ∃ j ∈ Finset.range E.depth, E.testAt c τ L j q S = true := by
  unfold unlikelyTest at h
  obtain ⟨j,hj,a,hprefix,hcap,ha,hlow,_,hel⟩ := of_decide_eq_true h
  refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
  have heq : patch (E.sample S) (E.hist j q) = E.sample (S ∪ E.capped c j q) := by
    rw [E.capped_restore hC hcap]
    exact patch_eq_overlay E.depth (E.tree q) E.memory E.fallback (bits S) j
  rw [hprefix, heq] at hel
  unfold testAt
  dsimp only
  rw [ha]
  exact decide_eq_true ⟨hlow, of_decide_eq_true hel⟩

/-- The probability of the actual discrepancy before the prefix cap,
at an arbitrary eligibility threshold. -/
theorem discrepancy_bound {p τ : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hτ : 0 ≤ τ)
    (hμ : ∀ q ∈ E.queries, 0 ≤ E.weight q)
    (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes) (c : ℕ) :
    RangeParity.Mask.eventProb p E.support.toList E.queries E.weight (E.discrepancy c τ) ≤
      (E.depth : ℝ) * ((E.changes.card : ℝ) * τ / p^c) := by
  have hcard : E.support.card = E.changes.card :=
    Finset.card_image_of_injective _ (Option.some_injective A)
  rw [← hcard, ← Finset.card_range E.depth]
  refine RangeParity.Mask.slot_union hp.le hp' hμ (Finset.range E.depth) _
    (E.missAt c τ) (fun _ _ _ h => E.cover_miss hC h) ?_
  intro j _
  apply (le_div_iff₀ (pow_pos hp c)).mpr
  rw [mul_comm]
  exact RangeParity.Mask.first_omission hp.le hp' E.support.nodup_toList hμ
    (E.capped c j) (fun q _ => E.capped_subset c j q) (fun q _ => E.capped_card c j q)
    E.support hτ (E.sim j) (E.missAt c τ j) (fun _ _ _ h => of_decide_eq_true h)

/-- Both numerical bounds in one invocation, using the same Bernoulli
mask for the entire capped adaptive computation, including writes. -/
theorem replay_bounds {p s U : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hμ : ∀ q ∈ E.queries, 0 ≤ E.weight q)
    (hμsum : (∑ q ∈ E.queries, E.weight q) ≤ 1)
    (hC : ∀ a, E.memory a ≠ E.fallback a → a ∈ E.changes)
    (hs : 0 < s) (hU : 0 < U)
    (hsize : (E.changes.card : ℝ) ≤ s * U^4) (htime : (E.depth : ℝ) ≤ U^2)
    (c : ℕ) :
    let τ := p^c / (s * U^16)
    let L := τ * p^c / U^16
    RangeParity.Mask.eventProb p E.support.toList E.queries E.weight
      (E.discrepancy c τ) ≤ 1 / U^10 ∧
    RangeParity.Mask.eventProb p E.support.toList E.queries E.weight
      (E.unlikelyTest c τ L) ≤ 1 / U^14 := by
  intro τ L
  have hcard : E.support.card = E.changes.card :=
    Finset.card_image_of_injective _ (Option.some_injective A)
  refine RangeParity.Mask.overlay_errors hp hp' E.support.nodup_toList hμ hμsum
    (Finset.range E.depth) E.support (E.capped c) (c := c)
    (fun j _ q _ => E.capped_subset c j q) (fun j _ q _ => E.capped_card c j q)
    hs hU (by rwa [hcard]) (by rwa [Finset.card_range])
    (E.addr E.memory) E.sim (E.missAt c τ) (E.testAt c τ L)
    (E.discrepancy c τ) (E.unlikelyTest c τ L)
    (fun _ _ _ h => E.cover_miss hC h) (fun _ _ _ h => E.cover_test hC h) ?_ ?_
  · intro j _ q _ S h
    exact of_decide_eq_true h
  · intro j _ q _ S h
    exact of_decide_eq_true h

end Experiment
end RangeParity.Overlay
end
end

/-! ## Traffic -/

section
/-!
# Pointwise traffic of one truncated query

Fix the trace before averaging over queries. The scale can have extra gaps
beyond the basic spacing of 128, accounting for the depth factor in the epoch
size. Test occurrences use slot indices, so two requests at the same address
can both be counted. For changes keep one slot per distinct changed address.
-/

namespace RangeParity.Traffic

open Finset

/-- A window on the integer logarithmic scale. -/
def InWindow (h : ℕ) (center value : ℤ) : Prop :=
  center - (44 + 48 * (h : ℤ)) ≤ value ∧ value ≤ center

/-- The scale increases by at least 128 per level, allowing missing levels. -/
def Spaced (E : Finset ℕ) (scale : ℕ → ℤ) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, i ≤ j → 128 * ((j : ℤ) - i) ≤ scale j - scale i

theorem spaced_linear (E : Finset ℕ) : Spaced E (fun i => 128 * (i : ℤ)) := by
  intro i _ j _ _
  dsimp
  omega

/-- All epochs charging a given slot lie within h of the earliest one. -/
theorem window_card {E A : Finset ℕ} {scale : ℕ → ℤ} {h : ℕ} {value : ℤ}
    (gap : Spaced E scale) (sub : A ⊆ E)
    (hits : ∀ i ∈ A, InWindow h (scale i) value) :
    A.card ≤ h + 1 := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · simp [hA]
  let i := A.min' hA
  have hi : i ∈ A := A.min'_mem hA
  have upper := (hits i hi).2
  have cover : A ⊆ Icc i (i + h) := by
    intro j hj
    have hij : i ≤ j := A.min'_le j hj
    have sep := gap i (sub hi) j (sub hj) hij
    have lower := (hits j hj).1
    exact mem_Icc.mpr ⟨hij, by omega⟩
  apply (card_le_card cover).trans
  rw [Nat.card_Icc]
  omega

/-- A true trace after excluding exceptional tests. Tests must lie in the
frequency window. They need not occur at every eligible slot. -/
structure Trace (σ : Type*) (E : Finset ℕ) (h : ℕ) where
  slots : Finset σ
  changes : ℕ → Finset σ
  tests : ℕ → Finset σ
  changes_sub : ∀ i ∈ E, changes i ⊆ slots
  tests_sub : ∀ i ∈ E, tests i ⊆ slots
  disjoint : (E : Set ℕ).PairwiseDisjoint changes
  scale : ℕ → ℤ
  spaced : Spaced E scale
  bucket : σ → ℤ
  window : ∀ i ∈ E, ∀ s ∈ tests i, InWindow h (scale i) (bucket s)

variable {σ : Type*} {E : Finset ℕ} {h : ℕ}

/-- Each epoch over budget contributes at least cap + 1 units. -/
theorem over_cap (E : Finset ℕ) (cost : ℕ → ℕ) (cap : ℕ) :
    (cap + 1) * (E.filter (fun i => cap < cost i)).card ≤ ∑ i ∈ E, cost i := by
  let A := E.filter (fun i => cap < cost i)
  calc
    _ = ∑ _i ∈ A, (cap + 1) := by simp [A, Nat.mul_comm]
    _ ≤ ∑ i ∈ A, cost i := sum_le_sum fun i hi => (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ E, cost i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

namespace Trace

variable (z : Trace σ E h)

/-- Epochs on which at least one of the two caps is exceeded. -/
def bad (M : ℕ) : Finset ℕ :=
  E.filter (fun i => h < (z.changes i).card ∨ M < (z.tests i).card)

/-- Distinct changes are charged to at most one epoch each. -/
theorem sum_changes : (∑ i ∈ E, (z.changes i).card) ≤ z.slots.card := by
  classical
  rw [← card_biUnion z.disjoint]
  apply card_le_card
  intro s hs
  obtain ⟨i, hi, hsi⟩ := mem_biUnion.mp hs
  exact z.changes_sub i hi hsi

/-- Each slot contributes at most h + 1 test occurrences across epochs. -/
theorem tests_per_slot [DecidableEq σ] (s : σ) :
    (E.filter (fun i => s ∈ z.tests i)).card ≤ h + 1 :=
  window_card (value := z.bucket s) z.spaced (filter_subset _ _) fun i hi =>
    z.window i (mem_filter.mp hi).1 s (mem_filter.mp hi).2

/-- Double-count the pairs of an epoch and a tested slot. -/
theorem sum_tests : (∑ i ∈ E, (z.tests i).card) ≤ (h + 1) * z.slots.card := by
  classical
  calc
    _ = ∑ i ∈ E, ∑ s ∈ z.slots, if s ∈ z.tests i then 1 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (z.tests_sub i hi)]
    _ = ∑ s ∈ z.slots, ∑ i ∈ E, if s ∈ z.tests i then 1 else 0 := sum_comm
    _ ≤ ∑ _s ∈ z.slots, (h + 1) := by
      refine sum_le_sum fun s _ => ?_
      rw [← card_filter]
      exact z.tests_per_slot s
    _ = _ := by simp [Nat.mul_comm]

theorem over_changes :
    (h + 1) * (E.filter (fun i => h < (z.changes i).card)).card ≤ z.slots.card :=
  (over_cap E (fun i => (z.changes i).card) h).trans z.sum_changes

theorem over_tests (M : ℕ) :
    (M + 1) * (E.filter (fun i => M < (z.tests i).card)).card ≤
      (h + 1) * z.slots.card :=
  (over_cap E (fun i => (z.tests i).card) M).trans z.sum_tests

theorem bad_union (M : ℕ) :
    (z.bad M).card ≤ (E.filter (fun i => h < (z.changes i).card)).card +
      (E.filter (fun i => M < (z.tests i).card)).card := by
  rw [bad, filter_or]
  exact card_union_le _ _

/-- Markov bound with the exact integer thresholds, for a single trace. -/
theorem bad_fraction (M : ℕ) (hne : E.Nonempty) :
    ((z.bad M).card : ℝ) / E.card ≤
      (z.slots.card : ℝ) / ((h + 1 : ℝ) * E.card) +
      ((h + 1 : ℝ) * z.slots.card) / ((M + 1 : ℝ) * E.card) := by
  have pos : (0 : ℝ) < E.card := by exact_mod_cast card_pos.mpr hne
  rw [div_mul_eq_div_div, div_mul_eq_div_div, ← add_div]
  apply div_le_div_of_nonneg_right _ pos.le
  have union := Nat.cast_le (α := ℝ) |>.mpr (z.bad_union M)
  rw [Nat.cast_add] at union
  refine union.trans (add_le_add ?_ ?_)
  · apply (le_div_iff₀ (show (0 : ℝ) < h + 1 by
      exact_mod_cast Nat.succ_pos h)).mpr
    rw [mul_comm]
    exact_mod_cast z.over_changes
  · apply (le_div_iff₀ (show (0 : ℝ) < M + 1 by
      exact_mod_cast Nat.succ_pos M)).mpr
    rw [mul_comm]
    exact_mod_cast z.over_tests M

/-- Integer form for the square test cap. This holds even when h = 0. -/
theorem bad_square : (h + 1) * (z.bad (h ^ 2)).card ≤ 3 * z.slots.card := by
  have sq : (h + 1) * (h + 1) ≤ 2 * (h ^ 2 + 1) := by
    rcases h with _ | h
    · decide
    · nlinarith
  have test : (h + 1) * (E.filter (fun i => h ^ 2 < (z.tests i).card)).card ≤
      2 * z.slots.card := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos h)
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right _ sq).trans
    rw [mul_assoc, mul_left_comm (h + 1) 2]
    exact Nat.mul_le_mul_left 2 (z.over_tests (h ^ 2))
  apply (Nat.mul_le_mul_left _ (z.bad_union (h ^ 2))).trans
  rw [mul_add]
  exact (Nat.add_le_add z.over_changes test).trans (by omega)

end Trace
end RangeParity.Traffic
end

/-! ## Scale -/

section
/-!
# Picking an integer replay budget

If a path is allowed h = v² positive tests and h² total tests per epoch,
the product of the two budgets has square root v³. Choose v on the cubic
scale. The last lemma states the exponent as a real power, with no
asymptotic or rounding hypotheses.
-/

namespace RangeParity
namespace Scale

theorem choose_cube (D K : ℕ) (hK : 0 < K) :
    ∃ v : ℕ, K * v ^ 3 ≤ D ∧ D < K * (v+1) ^ 3 := by
  let s := (Finset.range (D+1)).filter (fun v => K * v ^ 3 ≤ D)
  have hs : s.Nonempty := ⟨0, by simp [s]⟩
  let v := s.max' hs
  have hv : v ∈ s := Finset.max'_mem _ _
  refine ⟨v, (Finset.mem_filter.mp hv).2, ?_⟩
  by_contra! hn
  have hv' : v + 1 ≤ (v + 1)^3 := by
    nlinarith [Nat.zero_le (v ^ 3)]
  have hvD : v + 1 ≤ D :=
    hv'.trans (le_trans (Nat.le_mul_of_pos_left _ hK) hn)
  have hmem : v + 1 ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
  have : v + 1 ≤ v := Finset.le_max' _ _ hmem
  omega

theorem budget_product (k v : ℕ) :
    (k * (v^2)^2) * (k * v^2) = (k * v^3)^2 := by ring

/-- No division by a vanishing scale. K pays for the constants in the
decoder amplitude and the moment comparison. -/
theorem exponent {D K v : ℕ} {t : ℝ} (hK : 0 < K)
    (hi : D < K * (v+1) ^ 3)
    (charge : (D:ℝ) * ((v:ℝ)^2 + 1) ≤ 100 * t) :
    (D:ℝ) ^ (5/3 : ℝ) ≤ 200 * K * t := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hc : (D:ℝ) ≤ K * ((v:ℝ)+1)^3 := by exact_mod_cast hi.le
  have hv : ((v:ℝ)+1)^2 ≤ 2 * ((v:ℝ)^2+1) := by nlinarith [sq_nonneg ((v:ℝ)-1)]
  have hs : (D:ℝ)^2 ≤ (2 * K * ((v:ℝ)^2+1))^3 := by
    calc
      (D:ℝ)^2 ≤ ((K:ℝ) * ((v:ℝ)+1)^3)^2 := pow_le_pow_left₀ (by positivity) hc _
      _ = (K:ℝ)^2 * (((v:ℝ)+1)^2)^3 := by ring
      _ ≤ (K:ℝ)^3 * (2 * ((v:ℝ)^2 + 1))^3 :=
        mul_le_mul (pow_le_pow_right₀ hk (by norm_num)) (pow_le_pow_left₀
          (by positivity) hv _) (by positivity) (by positivity)
      _ = _ := by ring
  have hr : (D:ℝ) ^ (2/3 : ℝ) ≤ 2 * K * ((v:ℝ)^2+1) := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ D)]
    norm_num
    exact hs
  calc
    (D:ℝ) ^ (5/3 : ℝ) = D * (D:ℝ) ^ (2/3 : ℝ) := by
      rw [show (5/3:ℝ) = 1+2/3 by norm_num, Real.rpow_add_of_nonneg
        (by positivity : (0:ℝ) ≤ D) (by norm_num) (by norm_num), Real.rpow_one]
    _ ≤ D * (2 * K * ((v:ℝ)^2+1)) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 2 * K * ((D:ℝ) * ((v:ℝ)^2+1)) := by ring
    _ ≤ 2 * K * (100*t) := mul_le_mul_of_nonneg_left charge (by positivity)
    _ = _ := by ring

end Scale
end RangeParity
end

/-! ## Accounting -/

section
/-!
# Weighted averaging over histories and epochs

A trial can include the history, all tapes, and the query. It need not be
a product sample. We choose one epoch for the entire distribution.
-/
noncomputable section
namespace RangeParity
open Finset

structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

variable {Ω : Type*} [Fintype Ω]

def Law.avg (μ : Law Ω) (f : Ω → ℝ) := ∑ x, μ.w x * f x

structure Trials (Ω : Type*) [Fintype Ω] (E : Finset ℕ) (h : ℕ) where
  μ : Law Ω
  probes : Ω → ℕ
  correct : Ω → Bool
  bad : Ω → Finset ℕ
  inside : ∀ x, bad x ⊆ E
  accurate : (2:ℝ)/3 ≤ μ.avg (fun x => if correct x then 1 else 0)
  charge : ∀ x, (h+1) * (bad x).card ≤ 3 * probes x

namespace Trials

variable {E : Finset ℕ} {h : ℕ} (z : Trials Ω E h)

def cost : ℝ := z.μ.avg fun x => (z.probes x : ℝ)

def keep (i : ℕ) (x : Ω) : ℝ :=
  if z.correct x = true ∧ z.probes x ≤ E.card*(h+1) ∧ i ∉ z.bad x then 1 else 0

def mass (i : ℕ) : ℝ := z.μ.avg (z.keep i)

/-- The two bad-epoch charges and the time cutoff are combined before averaging. -/
theorem pointwise (x : Ω) :
    ((E.card:ℝ) * (if z.correct x then (1:ℝ) else 0) -
      ∑ i ∈ E, z.keep i x) * (h+1:ℝ) ≤ 3 * (z.probes x:ℝ) := by
  have hh : (0:ℝ) ≤ ↑(z.probes x) := by positivity
  by_cases hc : z.correct x = true
  · by_cases ht : z.probes x ≤ E.card*(h+1)
    · have hs : (∑ i ∈ E, z.keep i x) = ((E \ z.bad x).card : ℝ) := by
        rw [show E \ z.bad x = E.filter (fun i => i ∉ z.bad x) by ext; simp,
          Finset.card_filter]
        simp [keep, hc, ht]
      rw [hs, Finset.card_sdiff (z.inside x),
        Nat.cast_sub (Finset.card_le_card (z.inside x)), if_pos hc]
      have h0 : ((h:ℝ)+1) * (z.bad x).card ≤ 3 * (z.probes x:ℝ) := by
        exact_mod_cast z.charge x
      linarith
    · have hu : (E.card:ℝ)*((h:ℝ)+1) < (z.probes x:ℝ) := by
        exact_mod_cast (lt_of_not_ge ht)
      simp [keep, hc, ht]
      linarith
  · simp [keep, hc]

theorem total_charge :
    ((E.card:ℝ) * (2/3) - ∑ i ∈ E, z.mass i) * ((h:ℝ)+1) ≤ 3*z.cost := by
  have ha := z.accurate
  have aux : ∑ i ∈ E, z.mass i = ∑ x, z.μ.w x * ∑ i ∈ E, z.keep i x := by
    unfold mass Law.avg
    rw [sum_comm]
    simp_rw [mul_sum]
  have h1 := Finset.sum_le_sum (s := univ)
    (fun x _ => mul_le_mul_of_nonneg_left (z.pointwise x) (z.μ.nonneg x))
  calc
    _ ≤ ((E.card:ℝ) * z.μ.avg (fun x => if z.correct x then 1 else 0) -
          ∑ i ∈ E, z.mass i) * ((h:ℝ)+1) :=
      mul_le_mul_of_nonneg_right
        (sub_le_sub_right (mul_le_mul_of_nonneg_left ha (by positivity)) _) (by positivity)
    _ = ∑ x, z.μ.w x * (((E.card:ℝ) * (if z.correct x then (1:ℝ) else 0) -
          ∑ i ∈ E, z.keep i x) * (h+1:ℝ)) := by
        rw [aux, Law.avg, mul_sum, ← sum_sub_distrib, sum_mul]
        apply sum_congr rfl
        intro x _
        ring
    _ ≤ _ := h1
    _ = _ := by
        rw [cost, Law.avg, mul_sum]
        apply sum_congr rfl
        intro x _
        ring

theorem select_epoch (hne : E.Nonempty)
    (fast : 100 * z.cost < E.card * ((h:ℝ)+1)) :
    ∃ i ∈ E, (127:ℝ)/200 < z.mass i := by
  by_contra! hall
  have hu := sum_le_sum hall
  rw [sum_const, nsmul_eq_mul] at hu
  have hn : (0:ℝ) < E.card := by exact_mod_cast Finset.card_pos.mpr hne
  have h0 := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ (h:ℝ)+1 by positivity)
  have h2 : (0:ℝ) < E.card * ((h:ℝ)+1) := by positivity
  linarith [z.total_charge]

end Trials
end RangeParity
end
end

/-! ## Run -/

section
/-! The traffic conditions apply separately to the true trace at each budget. -/
noncomputable section
namespace RangeParity
open Finset

structure Run (Ω σ : Type) [Fintype Ω] (E : Finset ℕ) where
  μ : Law Ω
  probes : Ω → ℕ
  correct : Ω → Bool
  accurate : (2:ℝ)/3 ≤ μ.avg (fun x => if correct x then 1 else 0)
  trace : ∀ h : ℕ, Ω → Traffic.Trace σ E h
  length : ∀ h x, (trace h x).slots.card ≤ probes x

namespace Run
variable {Ω σ : Type} [Fintype Ω] {E : Finset ℕ} (z : Run Ω σ E)

def cost := z.μ.avg fun x => (z.probes x : ℝ)

def trials (h : ℕ) : Trials Ω E h where
  μ := z.μ
  probes := z.probes
  correct := z.correct
  accurate := z.accurate
  bad x := (z.trace h x).bad (h^2)
  inside _ := filter_subset _ _
  charge x := (z.trace h x).bad_square.trans (Nat.mul_le_mul_left _ (z.length h x))

/-- The witness is one common epoch for the entire experiment. -/
theorem cheap_epoch (K : ℕ) (hK : 0 < K) (hD : K ≤ E.card)
    (fast : 200 * (K:ℝ) * z.cost < (E.card:ℝ) ^ (5/3:ℝ)) :
    ∃ v : ℕ, 0 < v ∧ K*v^3 ≤ E.card ∧
      ∃ i ∈ E, (127:ℝ)/200 < (z.trials (v^2)).mass i := by
  obtain ⟨v, lo, hi⟩ := Scale.choose_cube E.card K hK
  have hv : 0 < v := by
    by_contra! he
    have hv0 : v = 0 := by omega
    simp [hv0] at hi
    omega
  have small : 100 * (z.trials (v^2)).cost < E.card * (((v^2:ℕ):ℝ)+1) := by
    change 100 * z.cost < _
    rw [Nat.cast_pow]
    by_contra! hc
    exact (not_le.mpr fast) (Scale.exponent hK hi hc)
  exact ⟨v, hv, lo, (z.trials (v^2)).select_epoch (card_pos.mp (hK.trans_le hD)) small⟩
end Run
end RangeParity
end
end

/-! ## Branches -/

section
/-!
# Adaptive enumeration at fresh tests

Fix the memory, tapes, batch and the first mask. Contract deterministic
work between consecutive *fresh* tests, including reuse of old test answers.
A forced node is a test of an unchanged address. A split tests a changed
address. Its positive and negative continuations may be unrelated.

The branch code retains only the choices at splits. We prove it determines
the full feasible guess string, enumerate the exact error classes, count
them by Pascal's recursion and bound the signed filtering error. The
numerical approximation bound on the supplied filter is an explicit input.
-/

namespace RangeParity.Branches

noncomputable section

inductive Tree where
  | abort
  | leaf (value : ℝ)
  | forced (next : Tree)
  | split (positive negative : Tree)

namespace Tree

/-- Full execution, rejecting impossible, incomplete and unused guesses. -/
def run : Tree → List Bool → Option ℝ
  | .leaf v, [] => some v
  | .forced t, false :: w => t.run w
  | .split p _, true :: w => p.run w
  | .split _ n, false :: w => n.run w
  | _, _ => none

/-- Only a split consumes a bit of the compressed string. -/
def read : Tree → List Bool → Option ℝ
  | .leaf v, [] => some v
  | .forced t, w => t.read w
  | .split p _, true :: w => p.read w
  | .split _ n, false :: w => n.read w
  | _, _ => none

def encode : Tree → List Bool → List Bool
  | .forced t, _ :: w => t.encode w
  | .split p _, true :: w => true :: p.encode w
  | .split _ n, false :: w => false :: n.encode w
  | _, w => w

def decode : Tree → List Bool → List Bool
  | .forced t, w => false :: t.decode w
  | .split p _, true :: w => true :: p.decode w
  | .split _ n, false :: w => false :: n.decode w
  | _, w => w

theorem run_decode (t : Tree) (w : List Bool) : t.run (t.decode w) = t.read w := by
  induction t generalizing w with
  | abort => simp [run, read]
  | leaf v => cases w <;> rfl
  | forced t ih => exact ih w
  | split p n ip ineg =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [decode, run, read, ip, ineg]

theorem encode_decode (t : Tree) (w : List Bool) : t.encode (t.decode w) = w := by
  induction t generalizing w with
  | abort => rfl
  | leaf v => rfl
  | forced t ih => exact ih w
  | split p n ip ineg =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [decode, encode, ip, ineg]

theorem decode_encode (t : Tree) {w : List Bool} (hw : t.run w ≠ none) :
    t.decode (t.encode w) = w := by
  induction t generalizing w with
  | abort => simp [run] at hw
  | leaf v => rfl
  | forced t ih =>
    cases w with
    | nil => simp [run] at hw
    | cons b w =>
      cases b with
      | false => exact congrArg (List.cons false) (ih hw)
      | true => simp [run] at hw
  | split p n ip ineg =>
    cases w with
    | nil => rfl
    | cons b w =>
      cases b with
      | false => exact congrArg (List.cons false) (ineg hw)
      | true => exact congrArg (List.cons true) (ip hw)

/-- Distinct feasible full strings cannot share a code. -/
theorem code_injective (t : Tree) {u v : List Bool} (hu : t.run u ≠ none)
    (hv : t.run v ≠ none) (h : t.encode u = t.encode v) : u = v := by
  calc
    u = t.decode (t.encode u) := (t.decode_encode hu).symm
    _ = t.decode (t.encode v) := congrArg t.decode h
    _ = v := t.decode_encode hv

theorem decode_positives (t : Tree) (w : List Bool) :
    (t.decode w).count true = w.count true := by
  induction t generalizing w with
  | abort => rfl
  | leaf v => rfl
  | forced t ih => simp [decode, List.count_cons, ih]
  | split p n ip ineg =>
    cases w with
    | nil => rfl
    | cons b w => cases b <;> simp [decode, List.count_cons, ip, ineg]

/-- At most J positives and exactly e missed changes. -/
def words : Tree → ℕ → ℕ → List (List Bool)
  | .abort, _, _ => []
  | .leaf _, _, 0 => [[]]
  | .leaf _, _, _ + 1 => []
  | .forced t, j, e => t.words j e
  | .split _ _, 0, 0 => []
  | .split p _, j + 1, 0 => (p.words j 0).map (List.cons true)
  | .split _ n, 0, e + 1 => (n.words 0 e).map (List.cons false)
  | .split p n, j + 1, e + 1 =>
    (p.words j (e + 1)).map (List.cons true) ++
      (n.words (j + 1) e).map (List.cons false)

theorem mem_words (t : Tree) (j e : ℕ) (w : List Bool) :
    w ∈ t.words j e ↔ t.read w ≠ none ∧ w.count true ≤ j ∧ w.count false = e := by
  induction t generalizing j e w with
  | abort => simp [words, read]
  | leaf v => cases e <;> cases w <;> simp [words, read]
  | forced t ih => exact ih j e w
  | split p n ip ineg =>
    cases w with
    | nil => cases j <;> cases e <;> simp [words, read]
    | cons b w =>
      cases b <;> cases j <;> cases e <;>
        simp [words, read, List.count_cons, ip, ineg]

theorem full_mem_words (t : Tree) (j e : ℕ) (w : List Bool) (hw : t.run w ≠ none) :
    t.encode w ∈ t.words j e ↔ w.count true ≤ j ∧ (t.encode w).count false = e := by
  have h := t.decode_positives (t.encode w)
  rw [t.decode_encode hw] at h
  rw [mem_words, ← t.run_decode, t.decode_encode hw, ← h]
  simp [hw]

def depth : Tree → ℕ
  | .abort | .leaf _ => 0
  | .forced t => t.depth + 1
  | .split p n => max p.depth n.depth + 1

theorem words_misses_le (t : Tree) {j e : ℕ} {w : List Bool}
    (hw : w ∈ t.words j e) : e ≤ t.depth := by
  induction t generalizing j e w with
  | abort => simp [words] at hw
  | leaf v => cases e <;> simp_all [words, depth]
  | forced t ih => exact Nat.le_succ_of_le (ih hw)
  | split p n ip ineg =>
    cases e with
    | zero => exact Nat.zero_le _
    | succ e =>
      cases j with
      | zero =>
        obtain ⟨u,hu,_⟩ := List.mem_map.mp hw
        exact Nat.succ_le_succ ((ineg hu).trans (Nat.le_max_right _ _))
      | succ j =>
        rcases List.mem_append.mp hw with hp | hn
        · obtain ⟨u,hu,_⟩ := List.mem_map.mp hp
          exact Nat.le_succ_of_le ((ip hu).trans (Nat.le_max_left _ _))
        · obtain ⟨u,hu,_⟩ := List.mem_map.mp hn
          exact Nat.succ_le_succ ((ineg hu).trans (Nat.le_max_right _ _))

private theorem tag_nodup (b : Bool) {ws : List (List Bool)} (h : ws.Nodup) :
    (ws.map (List.cons b)).Nodup :=
  h.map (fun _ _ he => (List.cons.inj he).2)

theorem words_nodup (t : Tree) (j e : ℕ) : (t.words j e).Nodup := by
  induction t generalizing j e with
  | abort => simp [words]
  | leaf v => cases e <;> simp [words]
  | forced t ih => exact ih j e
  | split p n ip ineg =>
    cases j <;> cases e
    · simp [words]
    · exact tag_nodup _ (ineg _ _)
    · exact tag_nodup _ (ip _ _)
    · apply List.Nodup.append (tag_nodup _ (ip _ _)) (tag_nodup _ (ineg _ _))
      intro w hw hw'
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
      simp at hw'

/-- Counting complete traces directly saves one over the usual stars-and-bars
upper argument. Different completions cannot extend each other. -/
theorem words_count (t : Tree) (j e : ℕ) :
    (t.words j e).length ≤ Nat.choose (e + j) j := by
  induction t generalizing j e with
  | abort => simp [words]
  | leaf v => cases e <;> simp [words]
  | forced t ih => exact ih j e
  | split p n ip ineg =>
    cases j with
    | zero =>
      cases e with
      | zero => simp [words]
      | succ e => simpa [words] using ineg 0 e
    | succ j =>
      cases e with
      | zero => simpa [words] using ip j 0
      | succ e =>
        rw [words, List.length_append, List.length_map, List.length_map,
          Nat.succ_add e (j+1), Nat.choose_succ_succ]
        simpa only [Nat.succ_add, Nat.add_succ] using Nat.add_le_add (ip j (e+1)) (ineg (j+1) e)

/-- Unfiltered replay follows the true positive child at each split. -/
def result : Tree → Option ℝ
  | .abort => none
  | .leaf v => some v
  | .forced t => t.result
  | .split p _ => p.result

def ideal (t : Tree) : ℝ := t.result.getD 0

def needed : Tree → ℕ
  | .abort | .leaf _ => 0
  | .forced t => t.needed
  | .split p _ => p.needed + 1

def Bounded : Tree → Prop
  | .abort => True
  | .leaf v => |v| ≤ 1
  | .forced t => t.Bounded
  | .split p n => p.Bounded ∧ n.Bounded

theorem read_ideal (t : Tree) : t.read (List.replicate t.needed true) = t.result := by
  induction t with
  | abort | leaf => rfl
  | forced t ih => exact ih
  | split p n ip _ => simpa only [needed, List.replicate_succ, read, result] using ip

/-- The zero-miss class is empty on rejection, including when the rejected
true trace would exceed the positive cap. -/
theorem words_zero (t : Tree) (j : ℕ) (h : t.result ≠ none → t.needed ≤ j) :
    t.words j 0 = if t.result.isSome then [List.replicate t.needed true] else [] := by
  induction t generalizing j with
  | abort | leaf => rfl
  | forced t ih => exact ih j h
  | split p n ip _ =>
    cases j with
    | zero =>
      have hp : p.result = none := by
        by_contra hc
        exact Nat.not_succ_le_zero _ (h hc)
      simp [words, result, hp]
    | succ j =>
      have hp : p.result ≠ none → p.needed ≤ j :=
        fun hn => Nat.succ_le_succ_iff.mp (h hn)
      rw [words, ip j hp, needed, result, List.replicate_succ]
      split <;> rfl

def score (t : Tree) (w : List Bool) : ℝ := (t.read w).getD 0

theorem score_abs (t : Tree) (h : t.Bounded) (w : List Bool) : |t.score w| ≤ 1 := by
  induction t generalizing w with
  | abort => simp [score, read]
  | leaf v =>
    cases w with
    | nil => exact h
    | cons => simp [score, read]
  | forced t ih => exact ih h w
  | split p n ip ineg =>
    cases w with
    | nil => simp [score, read]
    | cons b w =>
      cases b with
      | false => exact ineg h.2 w
      | true => exact ip h.1 w

def group (t : Tree) (j e : ℕ) : ℝ :=
  ∑ w ∈ (t.words j e).toFinset, t.score w

theorem group_zero (t : Tree) (j : ℕ) (h : t.result ≠ none → t.needed ≤ j) :
    t.group j 0 = t.ideal := by
  rw [group, words_zero t j h]
  cases ho : t.result with
  | none => simp [ideal, ho]
  | some v => simp [score, read_ideal, ideal, ho]

theorem group_bound (t : Tree) (j e : ℕ) (hb : t.Bounded) :
    |t.group j e| ≤ (Nat.choose (e + j) j : ℝ) := by
  calc
    |t.group j e| ≤ ∑ w ∈ (t.words j e).toFinset, |t.score w| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w ∈ (t.words j e).toFinset, (1 : ℝ) :=
      Finset.sum_le_sum (fun w _ => t.score_abs hb w)
    _ = ((t.words j e).length : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        List.toFinset_card_of_nodup (t.words_nodup j e)]
    _ ≤ _ := Nat.cast_le.mpr (t.words_count j e)

/-- Sum the scores of all feasible guesses, filtered by their number of misses. -/
def eval (t : Tree) (j : ℕ) (P : ℕ → ℝ) : ℝ :=
  ∑ e ∈ Finset.range (t.depth + 1), t.group j e * P e

end Tree

/-- Signed filtering with a general numerical majorant for each error class. -/
theorem filter_correct_of_majorant (t : Tree) (N J : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (weight : ℕ → ℕ)
    (hw : ∀ e, Nat.choose (e + J) J ≤ weight e)
    (hN : t.depth ≤ N)
    (hJ : t.result ≠ none → t.needed ≤ J)
    (hb : t.Bounded)
    (hP : P 0 = 1)
    (hε : ∑ i ∈ Finset.range N, (weight (i+1) : ℝ) * |P (i+1)| ≤ ε) :
    |t.eval J P - t.ideal| ≤ ε := by
  rw [Tree.eval, Finset.sum_range_succ', t.group_zero J hJ, hP, mul_one, add_sub_cancel_right]
  calc
    _ ≤ ∑ i ∈ Finset.range t.depth, |t.group J (i+1) * P (i+1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range t.depth, (weight (i+1) : ℝ) * |P (i+1)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((t.group_bound J (i+1) hb).trans (Nat.cast_le.mpr (hw (i+1)))) (abs_nonneg _)
    _ ≤ ∑ i ∈ Finset.range N, (weight (i+1) : ℝ) * |P (i+1)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    _ ≤ ε := hε

/-- The tail bound with the binomial weights in the replay inequality (5).
No sign hypothesis is needed on the filter itself. -/
theorem filter_correct (t : Tree) (N J : ℕ) (P : ℕ → ℝ) (ε : ℝ)
    (hN : t.depth ≤ N)
    (hJ : t.result ≠ none → t.needed ≤ J)
    (hb : t.Bounded)
    (hP : P 0 = 1)
    (hε : ∑ i ∈ Finset.range N, (Nat.choose ((i+1) + J + 1) J : ℝ) * |P (i+1)| ≤ ε) :
    |t.eval J P - t.ideal| ≤ ε :=
  filter_correct_of_majorant t N J P ε (fun e => Nat.choose (e + J + 1) J)
    (fun e => Nat.choose_le_succ (e + J) J) hN hJ hb hP hε

end

end RangeParity.Branches
end

/-! ## MaskImplementation -/

section
/-!
# Exact inversion of the final verification mask

The hypothetical full-memory execution of a term fixes its value and the
set of addresses required by that term. An adaptive requirement may depend
on earlier supplied words. The plan cannot make unrelated decisions by
looking at the final mask. Requests for absent words reject the term.

The same mask is reused for every term. Inverting the coverage probability
of a *set* charges a repeated request only once. We allow arbitrary signed
coefficients. Nothing in the proof requires independence between terms.
-/

noncomputable section
namespace RangeParity.MaskImplementation

open RangeParity.Mask

variable {A V I : Type*} [DecidableEq A]

/-- A lookup either supplies the requested changed word or rejects the term.
A monomial check can ignore the returned word in its continuation. -/
inductive Plan (A V : Type*) where
  | reject
  | finish (value : ℝ)
  | request (address : A) (next : V → Plan A V)

/-- Add a required address to a successful result. -/
def charge (a : A) : Option (ℝ × Finset A) → Option (ℝ × Finset A)
  | none => none
  | some (v, s) => some (v, insert a s)

/-- Only sampled entries of the dictionary are visible to the decoder. -/
def restrict (mem : A → Option V) (R : Finset A) (a : A) : Option V :=
  if a ∈ R then mem a else none

def Plan.run (mem : A → Option V) : Plan A V → Option (ℝ × Finset A)
  | .reject => none
  | .finish v => some (v, ∅)
  | .request a k =>
    match mem a with
    | none => none
    | some w => charge a ((k w).run mem)

def keep (R : Finset A) : Option (ℝ × Finset A) → Option (ℝ × Finset A)
  | none => none
  | some (v, s) => if s ⊆ R then some (v, s) else none

/-- No missing request redirects the branch. A masked execution either
produces the same value and support as the full execution or rejects. -/
theorem run_mask (t : Plan A V) (mem : A → Option V) (R : Finset A) :
    t.run (restrict mem R) = keep R (t.run mem) := by
  induction t with
  | reject => rfl
  | finish v => simp [Plan.run, keep, Finset.empty_subset]
  | request a k ih =>
    by_cases ha : a ∈ R
    · cases hv : mem a with
      | none => simp [Plan.run, restrict, ha, hv, keep]
      | some w =>
        have hr : restrict mem R a = some w := by simp [restrict, ha, hv]
        simp only [Plan.run, hr, hv, ih]
        cases he : (k w).run mem with
        | none => rfl
        | some y =>
          obtain ⟨v,s⟩ := y
          by_cases hs : s ⊆ R <;> simp [charge, keep, Finset.insert_subset_iff, ha, hs]
    · have hr : restrict mem R a = none := if_neg ha
      cases hv : mem a with
      | none => simp [Plan.run, hr, hv, keep]
      | some w =>
        simp only [Plan.run, hr, hv]
        cases he : (k w).run mem with
        | none => rfl
        | some y =>
          obtain ⟨v,s⟩ := y
          simp [charge, keep, Finset.insert_subset_iff, ha]

def value (x : Option (ℝ × Finset A)) : ℝ :=
  (x.map Prod.fst).getD 0

def need (x : Option (ℝ × Finset A)) : Finset A :=
  (x.map Prod.snd).getD ∅

/-- Divide by the coverage probability of the distinct keys on success. -/
def invert (p : ℝ) (x : Option (ℝ × Finset A)) : ℝ :=
  value x / p ^ (need x).card

def term (p : ℝ) (t : Plan A V) (mem : A → Option V) (R : Finset A) : ℝ :=
  invert p (t.run (restrict mem R))

theorem term_eq (p : ℝ) (t : Plan A V) (mem : A → Option V) (R : Finset A) :
    term p t mem R = if need (t.run mem) ⊆ R then invert p (t.run mem) else 0 := by
  rw [term, run_mask]
  cases ht : t.run mem with
  | none => simp [keep, need, invert, value]
  | some y =>
    obtain ⟨v,s⟩ := y
    by_cases hs : s ⊆ R <;> simp [keep, need, invert, value, hs]

theorem run_subset (t : Plan A V) (mem : A → Option V) (S : Finset A)
    (hs : ∀ a, mem a ≠ none → a ∈ S) : need (t.run mem) ⊆ S := by
  induction t with
  | reject => exact Finset.empty_subset _
  | finish v => exact Finset.empty_subset _
  | request a k ih =>
    cases hv : mem a with
    | none => simp [Plan.run, hv, need]
    | some w =>
      have ha := hs a (by simp [hv])
      have ht := ih w
      simp only [Plan.run, hv]
      cases he : (k w).run mem with
      | none => exact Finset.empty_subset _
      | some y =>
        obtain ⟨v,s⟩ := y
        rw [he] at ht
        exact Finset.insert_subset_iff.mpr ⟨ha, ht⟩

variable {p : ℝ} {xs : List A} {mem : A → Option V}

/-- Unbiasedness holds for a fixed underlying memory and execution plan. -/
theorem expect_term (hp : 0 < p) (hn : xs.Nodup)
    (hs : ∀ a, mem a ≠ none → a ∈ xs.toFinset) (t : Plan A V) :
    expect p xs (term p t mem) = value (t.run mem) := by
  calc
    _ = expect p xs (fun R => if need (t.run mem) ⊆ R then invert p (t.run mem) else 0) :=
      expect_congr (fun R _ => term_eq p t mem R)
    _ = p ^ (need (t.run mem)).card * expect p xs (fun _ => invert p (t.run mem)) :=
      (force_eq p hn _ (run_subset t mem _ hs) (fun _ => invert p (t.run mem))).symm
    _ = _ := by
      rw [expect_const, invert, mul_comm, div_mul_cancel₀ _ (pow_pos hp _).ne']

/-- The index can contain both a guessed branch and a monomial. -/
def decoder (p : ℝ) (mem : A → Option V) (terms : Finset I)
    (coeff : I → ℝ) (plans : I → Plan A V) (R : Finset A) : ℝ :=
  ∑ i ∈ terms, coeff i * term p (plans i) mem R

theorem expect_decoder (hp : 0 < p) (hn : xs.Nodup)
    (hs : ∀ a, mem a ≠ none → a ∈ xs.toFinset)
    (terms : Finset I) (coeff : I → ℝ) (plans : I → Plan A V) :
    expect p xs (decoder p mem terms coeff plans) =
      ∑ i ∈ terms, coeff i * value ((plans i).run mem) := by
  unfold decoder
  rw [← expect_weighted_sum p xs terms coeff (fun R i => term p (plans i) mem R)]
  exact Finset.sum_congr rfl (fun i _ => congrArg (coeff i * ·) (expect_term hp hn hs (plans i)))

theorem abs_term_le (hp : 0 < p) (hp' : p ≤ 1)
    (t : Plan A V) (R : Finset A) (D : ℕ)
    (ht : (need (t.run mem)).card ≤ D)
    (hv : |value (t.run mem)| ≤ 1) : |term p t mem R| ≤ 1 / p ^ D := by
  rw [term_eq]
  split
  · rw [invert, abs_div, abs_of_pos (pow_pos hp _)]
    exact (div_le_div_of_nonneg_right hv (pow_pos hp _).le).trans
      (div_le_div_of_nonneg_left zero_le_one (pow_pos hp D)
        (pow_le_pow_of_le_one hp.le hp' ht))
  · rw [abs_zero]
    exact div_nonneg zero_le_one (pow_pos hp _).le

/-- A uniform bound, including on masks of very small probability. -/
theorem abs_decoder_le (hp : 0 < p) (hp' : p ≤ 1)
    (terms : Finset I) (coeff : I → ℝ) (plans : I → Plan A V)
    (R : Finset A) (D : ℕ) (L : ℝ)
    (ht : ∀ i ∈ terms, (need ((plans i).run mem)).card ≤ D)
    (hv : ∀ i ∈ terms, |value ((plans i).run mem)| ≤ 1)
    (hc : ∑ i ∈ terms, |coeff i| ≤ L) :
    |decoder p mem terms coeff plans R| ≤ L / p ^ D := by
  calc
    _ ≤ ∑ i ∈ terms, |coeff i * term p (plans i) mem R| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ terms, |coeff i| * (1 / p ^ D) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_term_le hp hp' (plans i) R D (ht i hi) (hv i hi)) (abs_nonneg _)
    _ ≤ L * (1 / p ^ D) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hc (div_nonneg zero_le_one (pow_pos hp _).le)
    _ = _ := by rw [← mul_div_assoc, mul_one]

variable {B M : Type*}

/-- With at most J positive guesses and monomial degree at most D, an
absolute coefficient sum at most L per branch gives the claimed amplitude.
There is no need for the two sets of required addresses to be disjoint. -/
theorem abs_decoder_le_of_blocks (hp : 0 < p) (hp' : p ≤ 1)
    (branches : Finset B) (monomials : Finset M) (coeff : B × M → ℝ)
    (plans : B × M → Plan A V) (R : Finset A) (J D : ℕ) (L : ℝ)
    (positives : B → Finset A) (checks : B × M → Finset A)
    (ht : ∀ b ∈ branches, ∀ m ∈ monomials,
      need ((plans (b,m)).run mem) ⊆ positives b ∪ checks (b,m))
    (hj : ∀ b ∈ branches, (positives b).card ≤ J)
    (hd : ∀ b ∈ branches, ∀ m ∈ monomials, (checks (b,m)).card ≤ D)
    (hv : ∀ b ∈ branches, ∀ m ∈ monomials, |value ((plans (b,m)).run mem)| ≤ 1)
    (hc : ∀ b ∈ branches, ∑ m ∈ monomials, |coeff (b,m)| ≤ L) :
    |decoder p mem (branches ×ˢ monomials) coeff plans R| ≤
      (branches.card : ℝ) * L / p ^ (J + D) := by
  apply abs_decoder_le hp hp' (branches ×ˢ monomials) coeff plans R (J+D)
    ((branches.card : ℝ) * L)
  · rintro ⟨b,m⟩ hb
    obtain ⟨hb,hm⟩ := Finset.mem_product.mp hb
    exact (Finset.card_le_card (ht b hb m hm)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hj b hb) (hd b hb m hm)))
  · rintro ⟨b,m⟩ hb
    obtain ⟨hb,hm⟩ := Finset.mem_product.mp hb
    exact hv b hb m hm
  · rw [Finset.sum_product]
    calc
      _ ≤ ∑ _ ∈ branches, L := Finset.sum_le_sum hc
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]


/-- A hard cap for the number of dictionary entries supplied. -/
def capped (budget : ℕ) (D : Finset A → ℝ) (R : Finset A) : ℝ :=
  if budget < R.card then 0 else D R

def overflow (budget : ℕ) (R : Finset A) : ℝ :=
  if budget < R.card then 1 else 0

private theorem expect_gap (hp : 0 ≤ p) (hp' : p ≤ 1) (xs : List A)
    (f g z : Finset A → ℝ) (F : ℝ) (h : ∀ R, f R - g R ≤ F * z R) :
    expect p xs f - expect p xs g ≤ F * expect p xs z := by
  induction xs generalizing f g z with
  | nil => exact h ∅
  | cons a ys ih =>
    rw [expect, expect, expect]
    calc
      _ = p * (expect p ys (fun R => f (insert a R)) - expect p ys (fun R => g (insert a R)))
         + (1-p) * (expect p ys f - expect p ys g) := by ring
      _ ≤ p * (F * expect p ys (fun R => z (insert a R))) + (1-p) * (F * expect p ys z) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (ih _ _ _ (fun R => h (insert a R))) hp)
          (mul_le_mul_of_nonneg_left (ih f g z h) (sub_nonneg.mpr hp'))
      _ = _ := by ring

theorem cap_error (hp : 0 ≤ p) (hp' : p ≤ 1) (xs : List A)
    (budget : ℕ) (D : Finset A → ℝ) (F : ℝ) (hb : ∀ R, |D R| ≤ F) :
    |expect p xs (capped budget D) - expect p xs D| ≤
      F * expect p xs (overflow budget) := by
  apply abs_sub_le_iff.mpr
  constructor
  · apply expect_gap hp hp'
    intro R
    by_cases hr : budget < R.card
    · simpa [capped, overflow, hr] using (neg_le_abs (D R)).trans (hb R)
    · simp [capped, overflow, hr]
  · apply expect_gap hp hp'
    intro R
    by_cases hr : budget < R.card
    · simpa [capped, overflow, hr] using (le_abs_self (D R)).trans (hb R)
    · simp [capped, overflow, hr]

/-- Combine inversion, the supplied signed filter's pointwise error, and
the probability of exceeding the hard message cap. Here xs lists the
nonempty entries, so its sampled subset has size equal to the sent list. -/
theorem capped_decoder_bound (hp : 0 < p) (hp' : p ≤ 1) (hn : xs.Nodup)
    (hs : ∀ a, mem a ≠ none → a ∈ xs.toFinset)
    (terms : Finset I) (coeff : I → ℝ) (plans : I → Plan A V)
    (D budget : ℕ) (L ε target : ℝ)
    (ht : ∀ i ∈ terms, (need ((plans i).run mem)).card ≤ D)
    (hv : ∀ i ∈ terms, |value ((plans i).run mem)| ≤ 1)
    (hc : ∑ i ∈ terms, |coeff i| ≤ L)
    (he : |(∑ i ∈ terms, coeff i * value ((plans i).run mem)) - target| ≤ ε) :
    |expect p xs (capped budget (decoder p mem terms coeff plans)) - target| ≤
      L / p ^ D * expect p xs (overflow budget) + ε := by
  let out := decoder p mem terms coeff plans
  apply le_trans (abs_sub_le _ (expect p xs out) _)
  apply add_le_add
  · exact cap_error hp.le hp' xs budget out (L / p ^ D)
      (fun R => abs_decoder_le hp hp' terms coeff plans R D L ht hv hc)
  · dsimp [out]
    rw [expect_decoder hp hn hs]
    exact he

end RangeParity.MaskImplementation
end
end

/-! ## Verification -/

section
/-! The generating function calculation uses a single public mask and pays
for all terms together. No independence between guessed paths is assumed. -/
noncomputable section
namespace RangeParity.Verification
open RangeParity.Mask RangeParity.MaskImplementation

variable {A V I : Type*} [DecidableEq A]

lemma scale_expect (p : ℝ) (xs : List A) (b : ℝ) (f : Finset A → ℝ) :
    expect p xs (fun R => b * f R) = b * expect p xs f := by
  induction xs generalizing f with
  | nil => rfl
  | cons a ys ih =>
    rw [expect, expect, ih (fun R => f (insert a R)), ih f]
    ring

lemma mask_mgf (p : ℝ) {xs : List A} (hn : xs.Nodup) :
    expect p xs (fun R => (2:ℝ)^R.card) = (1+p)^xs.length := by
  induction xs with
  | nil => simp [expect]
  | cons a ys ih =>
    obtain ⟨ha, hy⟩ := List.nodup_cons.mp hn
    have hx : expect p ys (fun R => (2:ℝ)^(insert a R : Finset A).card) =
        expect p ys (fun R => 2 * (2:ℝ)^R.card) := by
      apply expect_congr
      intro R hR
      have hu : a ∉ R := fun h => ha (List.mem_toFinset.mp (hR h))
      rw [Finset.card_insert_of_not_mem hu, pow_succ, mul_comm]
    rw [expect, hx, scale_expect p ys 2 (fun R => (2:ℝ)^R.card), ih hy, List.length_cons,
      pow_succ]
    ring

theorem overflow_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {xs : List A} (hn : xs.Nodup) (cap : ℕ) :
    expect p xs (overflow cap) ≤ (1+p)^xs.length / 2^(cap+1) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^(cap+1)), mul_comm, ← scale_expect, ← mask_mgf p hn]
  apply expect_mono hp hp'
  intro R
  unfold overflow
  split
  · rename_i h
    rw [mul_one]
    exact pow_le_pow_right₀ (by norm_num) h
  · rw [mul_zero]
    positivity

/-- Each filter term is an adaptive request plan. The expansion identity
and the scalar approximation bound are explicit hypotheses. -/
theorem signed_mask_error {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (xs : List A) (hn : xs.Nodup) (mem : A → Option V)
    (hs : ∀ a, mem a ≠ none → a ∈ xs.toFinset)
    (terms : Finset I) (coeff : I → ℝ) (plans : I → Plan A V)
    (D budget : ℕ) (L ε : ℝ) (hL : 0 ≤ L)
    (ht : ∀ i ∈ terms, (need ((plans i).run mem)).card ≤ D)
    (hv : ∀ i ∈ terms, |value ((plans i).run mem)| ≤ 1)
    (hc : ∑ i ∈ terms, |coeff i| ≤ L)
    (t : Branches.Tree) (N J : ℕ) (P : ℕ → ℝ)
    (hN : t.depth ≤ N) (hJ : t.result ≠ none → t.needed ≤ J)
    (hb : t.Bounded) (hP : P 0 = 1)
    (hε : ∑ i ∈ Finset.range N, (Nat.choose ((i+1)+J+1) J : ℝ) * |P (i+1)| ≤ ε)
    (hexpand : (∑ i ∈ terms, coeff i * value ((plans i).run mem)) = t.eval J P) :
    |expect p xs (capped budget (decoder p mem terms coeff plans)) - t.ideal| ≤
       L / p ^ D * ((1+p)^xs.length / 2^(budget+1)) + ε := by
  have he := Branches.filter_correct t N J P ε hN hJ hb hP hε
  rw [← hexpand] at he
  refine (capped_decoder_bound hp hp' hn hs terms coeff plans D budget L ε t.ideal
    ht hv hc he).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (overflow_bound hp.le hp' hn budget)
      (by positivity)) _
end RangeParity.Verification
end
end

/-! ## Filter -/

section
/-!
# Weighted error from scalar dyadic suppression

This module proves the scalar-to-branch estimate with no restriction on N
relative to J. A pointwise majorant is divided by e(e+1), so its sum
telescopes. The numerical decay of the factors is an explicit hypothesis.
-/

noncomputable section
namespace RangeParity.Filter

open Real

/-- The factor enforcing the first J roots, evaluated at a natural number. -/
def roots (J e : ℕ) : ℝ :=
  ∏ i ∈ Finset.range J, (1 - (e : ℝ) / ((i : ℝ) + 1))

theorem roots_zero (J : ℕ) : roots J 0 = 1 := by simp [roots]

theorem roots_vanish {J e : ℕ} (he : 0 < e) (hle : e ≤ J) : roots J e = 0 := by
  cases e with
  | zero => exact (lt_irrefl _ he).elim
  | succ e =>
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (show e < J from hle))
    have hp : (e : ℝ) + 1 ≠ 0 := by positivity
    rw [Nat.cast_succ, div_self hp, sub_self]

/-- The exact absolute value of the initial factor past its last root. -/
theorem abs_roots {J e : ℕ} (he : J < e) : |roots J e| = (Nat.choose (e-1) J : ℝ) := by
  induction J with
  | zero => simp [roots]
  | succ j ih =>
    have hje : j + 1 ≤ e := he.le
    have hje' : (j : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast hje
    have hp : 0 < (j : ℝ) + 1 := by positivity
    have hfactor : |(1 : ℝ) - (e : ℝ) / ((j : ℝ)+1)| =
        ((e : ℝ) - 1 - j) / ((j : ℝ)+1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hp).mpr (by simpa using hje')))]
      field_simp
      ring
    have hc := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq (e-1) j)
    rw [roots, Finset.prod_range_succ, abs_mul, hfactor, ← roots, ih (by omega),
      ← mul_div_assoc, div_eq_iff hp.ne']
    push_cast [Nat.cast_sub (show j ≤ e-1 by omega), Nat.cast_sub (show 1 ≤ e by omega)] at hc
    exact hc.symm

private theorem two_pow_bound (k : ℕ) : (2 : ℝ)^k ≤ exp (k : ℝ) := by
  have h : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h k

/-- A bound for both binomial factors in the j-th dyadic band. -/
theorem choose_at_scale {n J j : ℕ} (hn : n ≤ 2^(j+3) * J) :
    (Nat.choose n J : ℝ) ≤ exp (((j:ℝ)+4)*J) := by
  have hr : (n:ℝ) ≤ (2:ℝ)^(j+3) * J := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)^J / J.factorial := Nat.choose_le_pow_div J n
    _ ≤ ((2:ℝ)^(j+3) * J)^J / J.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr J) (by positivity)
    _ = (2:ℝ)^((j+3)*J) * ((J:ℝ)^J / J.factorial) := by
      rw [mul_pow, pow_mul, mul_div_assoc]
    _ ≤ exp (↑((j+3)*J) : ℝ) * exp (J:ℝ) :=
      mul_le_mul (two_pow_bound _) (pow_div_factorial_le_exp _ (by positivity) _)
        (by positivity) (by positivity)
    _ = _ := by rw [← exp_add]; push_cast; ring_nf

theorem exists_band {J e : ℕ} (hJ : 0 < J) (he : J < e) :
    ∃ j : ℕ, 2^j * J < e ∧ e ≤ 2^(j+1) * J := by
  have h : ∃ i : ℕ, e ≤ 2^i * J :=
    ⟨e, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hJ)⟩
  have hs := Nat.find_spec h
  have hp : Nat.find h ≠ 0 := by
    intro hz
    rw [hz, pow_zero, one_mul] at hs
    exact (not_le.mpr he) hs
  exact ⟨Nat.find h - 1, lt_of_not_ge (Nat.find_min h (by omega)), by
    rwa [Nat.sub_add_cancel (by omega)]⟩

private theorem number_at_scale {n J j : ℕ} (hJ : 0 < J)
    (hn : n ≤ 2^(j+3)*J) : (n:ℝ) ≤ exp (((j:ℝ)+4)*J) := by
  have hJ' : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  calc
    _ ≤ (2:ℝ)^(j+3) * J := by exact_mod_cast hn
    _ ≤ exp (↑(j+3) : ℝ) * exp (J:ℝ) :=
      mul_le_mul (two_pow_bound _) (by linarith [add_one_le_exp (J:ℝ)])
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hJ')]

/-- A pointwise estimate which keeps two extra factors for summation. -/
theorem weighted_at_scale {J j e : ℕ} {x : ℝ} (hJ : 0 < J)
    (hlo : 2^j * J < e) (hhi : e ≤ 2^(j+1) * J)
    (hx : |x| ≤ |roots J e| * exp (-39 * (J:ℝ) * ((j:ℝ)+1))) :
    (Nat.choose (e+J+1) J : ℝ) * |x| * ((e:ℝ) * ((e:ℝ)+1)) ≤
      exp (-10 * (J:ℝ)) := by
  have hje : J < e := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^j)).trans_lt hlo
  have hs : e+J+1 ≤ 2^(j+3)*J := by
    rw [show j+3 = j+1+2 by omega, pow_add, mul_assoc, mul_left_comm]
    norm_num
    omega
  rw [abs_roots hje] at hx
  let b := exp (((j:ℝ)+4)*J)
  have hc : (Nat.choose (e+J+1) J : ℝ) ≤ b := choose_at_scale hs
  have hr : (Nat.choose (e-1) J : ℝ) ≤ b :=
    choose_at_scale (show e-1 ≤ 2^(j+3)*J by omega)
  have he : (e:ℝ) ≤ b := number_at_scale hJ (show e ≤ 2^(j+3)*J by omega)
  have he' : (e:ℝ)+1 ≤ b := by
    simpa using number_at_scale hJ (show e+1 ≤ 2^(j+3)*J by omega)
  have hb : 0 ≤ b := (exp_pos _).le
  calc
    _ ≤ b * (b * exp (-39 * (J:ℝ) * ((j:ℝ)+1))) * (b*b) := by
      apply mul_le_mul _ (mul_le_mul he he' (by positivity) hb) (by positivity)
        (mul_nonneg hb (mul_nonneg hb (exp_pos _).le))
      exact mul_le_mul hc (hx.trans (mul_le_mul_of_nonneg_right hr (exp_pos _).le))
        (abs_nonneg _) hb
    _ ≤ _ := by
      dsimp [b]
      simp only [← exp_add, exp_le_exp]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Nat.cast_nonneg (α := ℝ) J)]

/-- Telescoping summation, avoiding a separate asymptotic geometric bound. -/
private theorem telescope (N : ℕ) (C : ℝ) :
    (∑ i ∈ Finset.range N, (C / ((i:ℝ)+1) - C / ((i:ℝ)+1+1))) =
      C - C / ((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The scalar hypotheses are the zeros up to J and the suppression in
each successive dyadic interval. -/
theorem weighted_tail {N J : ℕ} (hJ : 0 < J) (P : ℕ → ℝ)
    (hz : ∀ e, 0 < e → e ≤ J → P e = 0)
    (hs : ∀ e j : ℕ, e ≤ N → 2^j * J < e → e ≤ 2^(j+1) * J →
      |P e| ≤ |roots J e| * exp (-39 * (J:ℝ) * ((j:ℝ)+1))) :
    ∑ i ∈ Finset.range N, (Nat.choose ((i+1) + J + 1) J : ℝ) * |P (i+1)| ≤
      exp (-10 * (J:ℝ)) := by
  let C := exp (-10 * (J:ℝ))
  have hC : 0 ≤ C := (exp_pos _).le
  calc
    _ ≤ ∑ i ∈ Finset.range N, (C / ((i:ℝ)+1) - C / ((i:ℝ)+1+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hden : 0 < ((i:ℝ)+1) * ((i:ℝ)+1+1) := by positivity
      rw [show C / ((i:ℝ)+1) - C / ((i:ℝ)+1+1) =
        C / (((i:ℝ)+1) * ((i:ℝ)+1+1)) by field_simp; ring, le_div_iff₀ hden]
      by_cases h : i+1 ≤ J
      · simpa [hz _ (by omega : 0 < i+1) h] using hC
      obtain ⟨j, hlo, hhi⟩ := exists_band hJ (show J < i+1 by omega)
      have hm := weighted_at_scale hJ hlo hhi (hs _ _ (Finset.mem_range.mp hi) hlo hhi)
      rw [Nat.cast_add, Nat.cast_one] at hm
      exact hm
    _ = C - C / ((N:ℝ)+1) := telescope N C
    _ ≤ _ := sub_le_self _ (div_nonneg hC (by positivity))

/-- R i e denotes the i-th scalar damping factor evaluated at e. -/
def damped (J M : ℕ) (R : ℕ → ℕ → ℝ) (e : ℕ) : ℝ :=
  roots J e * ∏ i ∈ Finset.range M, R i e

theorem damped_zero {J M : ℕ} {R : ℕ → ℕ → ℝ} (h : ∀ i < M, R i 0 = 1) :
    damped J M R 0 = 1 := by
  rw [damped, roots_zero, one_mul]
  exact Finset.prod_eq_one (fun i hi => h i (Finset.mem_range.mp hi))

theorem damped_vanish {J M e : ℕ} (R : ℕ → ℕ → ℝ) (he : 0 < e) (hle : e ≤ J) :
    damped J M R e = 0 := by rw [damped, roots_vanish he hle, zero_mul]

private theorem absorb_two {J : ℕ} (hJ : 0 < J) :
    2 * exp (-40 * (J:ℝ)) ≤ exp (-39 * (J:ℝ)) := by
  have h : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  calc
    _ ≤ exp (J:ℝ) * exp (-40 * (J:ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (J:ℝ)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

/-- Each activated band contributes a factor at most 2 exp(-40J).
Later factors need only have magnitude at most one. -/
theorem damped_suppression {N J M : ℕ} (hJ : 0 < J) (hM : N ≤ 2^M * J)
    (R : ℕ → ℕ → ℝ)
    (hb : ∀ i < M, ∀ e ≤ N, |R i e| ≤ 1)
    (hd : ∀ i < M, ∀ e ≤ N, 2^i * J ≤ e → |R i e| ≤ 2 * exp (-40 * (J:ℝ)))
    (e j : ℕ) (he : e ≤ N) (hlo : 2^j * J < e) :
    |damped J M R e| ≤ |roots J e| * exp (-39 * (J:ℝ) * ((j:ℝ)+1)) := by
  have hj : j+1 ≤ M := by
    by_contra! hh
    have hpow : (2:ℕ)^M * J ≤ 2^j * J :=
      Nat.mul_le_mul_right J (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  rw [damped, abs_mul, Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hsplit := Finset.prod_range_add (fun i => |R i e|) (j+1) (M-(j+1))
  rw [Nat.add_sub_of_le hj] at hsplit
  rw [hsplit]
  refine le_trans (mul_le_of_le_one_right (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) ?_) ?_
  · apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
    intro i hi
    have := Finset.mem_range.mp hi
    exact hb _ (by omega) e he
  calc
    _ ≤ ∏ _i ∈ Finset.range (j+1), exp (-39 * (J:ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro i hi
      have := Finset.mem_range.mp hi
      have hu : 2^i * J ≤ e :=
        (Nat.mul_le_mul_right J (Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ j))).trans hlo.le
      exact (hd i (by omega) e he hu).trans (absorb_two hJ)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_range, ← exp_nat_mul]
      push_cast
      rw [mul_comm]

/-- Direct connection to the adaptive signed branch estimator.
Only the pointwise scalar factor bounds are assumed here. -/
theorem damped_filter_correct (t : Branches.Tree) {N J M : ℕ}
    (hJ : 0 < J) (hM : N ≤ 2^M * J)
    (R : ℕ → ℕ → ℝ)
    (h0 : ∀ i < M, R i 0 = 1)
    (hb : ∀ i < M, ∀ e ≤ N, |R i e| ≤ 1)
    (hd : ∀ i < M, ∀ e ≤ N, 2^i * J ≤ e → |R i e| ≤ 2 * exp (-40 * (J:ℝ)))
    (hN : t.depth ≤ N) (hcap : t.result ≠ none → t.needed ≤ J) (ht : t.Bounded) :
    |t.eval J (damped J M R) - t.ideal| ≤ exp (-10 * (J:ℝ)) := by
  apply Branches.filter_correct t N J _ _ hN hcap ht (damped_zero h0)
  apply weighted_tail hJ _ (fun _ he hle => damped_vanish R he hle)
  exact fun e j he hlo _ => damped_suppression hJ hM R hb hd e j he hlo

end RangeParity.Filter
end
end

/-! ## Damping -/

section
/-!
# Explicit real damping factors

The paired recurrence gives both a conservation law on the central interval
and an exponential formula to its right. We take twice the leading constant
in the proposed orders to use only the elementary bound 1 + x ≤ exp x.
-/

noncomputable section
namespace RangeParity.Damping
open Real

/-- The first coordinate is the Chebyshev polynomial T_n(x). The second
coordinate is U_{n-1}(x), with U_{-1} = 0. -/
def pair (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n+1 =>
    let z := pair x n
    (x * z.1 + (x^2 - 1) * z.2, z.1 + x * z.2)

def T (n : ℕ) (x : ℝ) : ℝ := (pair x n).1

theorem recurrence (n : ℕ) (x : ℝ) : T (n+2) x = 2*x*T (n+1) x - T n x := by
  simp only [T, pair]
  ring

theorem invariant (x : ℝ) (n : ℕ) :
    (pair x n).1 ^ 2 + (1-x^2) * (pair x n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [pair]
    change (x * (pair x n).1 + (x^2 - 1) * (pair x n).2)^2 +
      (1-x^2)*((pair x n).1 + x * (pair x n).2)^2 = 1
    calc
      _ = (pair x n).1 ^ 2 + (1-x^2) * (pair x n).2 ^ 2 := by ring
      _ = 1 := ih

theorem small_T {x : ℝ} (n : ℕ) (hl : -1 ≤ x) (hu : x ≤ 1) : |T n x| ≤ 1 := by
  have hs : 0 ≤ 1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  apply abs_le_of_sq_le_sq _ zero_le_one
  unfold T
  nlinarith [invariant x n, mul_nonneg hs (sq_nonneg (pair x n).2)]

theorem outside {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ (pair x n).1 ∧ 0 ≤ (pair x n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hs : 0 ≤ x^2 - 1 := by nlinarith
    rw [pair]
    exact ⟨le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hx ih.1)
      (mul_nonneg hs ih.2), add_nonneg (zero_le_one.trans ih.1) (mul_nonneg hx0 ih.2)⟩

theorem pair_mono {x y : ℝ} (n : ℕ) (hx : 1 ≤ x) (h : x ≤ y) :
    (pair x n).1 ≤ (pair y n).1 ∧ (pair x n).2 ≤ (pair y n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    have hy : 0 ≤ y := (zero_le_one.trans hx).trans h
    have hs : x^2 - 1 ≤ y^2 - 1 := by nlinarith
    have ht : 0 ≤ y^2 - 1 := by nlinarith
    have hd := outside hx n
    simp only [pair]
    exact ⟨add_le_add (mul_le_mul h ih.1 (zero_le_one.trans hd.1) hy)
      (mul_le_mul hs ih.2 hd.2 ht), add_le_add ih.1 (mul_le_mul h ih.2 hd.2 hy)⟩

private theorem eig {x t : ℝ} (h : t^2 = x^2 - 1) (n : ℕ) :
    (pair x n).1 + t * (pair x n).2 = (x+t)^n := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [pow_succ, ← ih, pair]
    simp only [← h]
    ring

theorem explicit_formula {x t : ℝ} (h : t^2 = x^2 - 1) (n : ℕ) :
    2 * T n x = (x+t)^n + (x-t)^n := by
  have hn : (-t)^2 = x^2-1 := by rw [neg_sq, h]
  rw [sub_eq_add_neg, ← eig h, ← eig hn, T]
  ring

theorem lower_T {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    exp ((n:ℝ)*r) ≤ 2 * T n ((1+r^2)/(1-r^2)) := by
  let x := (1+r^2)/(1-r^2)
  let t := 2*r/(1-r^2)
  have hs : 0 < 1-r^2 := by nlinarith
  have ht : t^2 = x^2-1 := by
    dsimp [x,t]
    field_simp
    ring
  have hm : 0 ≤ x-t := by
    dsimp [x,t]
    rw [← sub_div]
    exact div_nonneg (by nlinarith [sq_nonneg (1-r)]) hs.le
  have hx : exp r ≤ x+t := by
    have haux : exp r * (1-r) ≤ 1 := by
      calc
        _ ≤ exp r * exp (-r) :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-r)]) (exp_pos _).le
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      _ ≤ (1+r)/(1-r) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      _ = _ := by
        dsimp [x,t]
        have hr0 : 0 < 1-r := by linarith
        field_simp
        ring
  rw [explicit_formula ht, exp_nat_mul]
  exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (exp_pos _).le hx n) (pow_nonneg hm n)

/-- Chebyshev order, rounded up at each scale. -/
def order (J : ℕ) (r : ℝ) : ℕ := ⌈40 * (J:ℝ) / r⌉₊

def arg (N u e : ℝ) : ℝ := (N+u-2*e)/(N-u)

def radius (N u : ℝ) : ℝ := √(u/N)

def factor (N u : ℝ) (J : ℕ) (e : ℝ) : ℝ :=
  T (order J (radius N u)) (arg N u e) / T (order J (radius N u)) (arg N u 0)

variable {N u e : ℝ}

theorem radius_range (hu : 0 < u) (hu' : u < N) :
    0 < radius N u ∧ radius N u < 1 := by
  have hn := hu.trans hu'
  have hv := div_pos hu hn
  have hv' : u/N < 1 := (div_lt_one hn).mpr hu'
  exact ⟨sqrt_pos.mpr hv, by unfold radius; nlinarith [sq_sqrt hv.le]⟩

theorem denominator_bound (hu : 0 < u) (hu' : u < N) (J : ℕ) :
    exp (40 * (J:ℝ)) ≤ 2 * T (order J (radius N u)) (arg N u 0) := by
  obtain ⟨hr,hr'⟩ := radius_range hu hu'
  have hn := hu.trans hu'
  have hv := div_pos hu hn
  have hd : 0 < N-u := by linarith
  have hden : arg N u 0 = (1 + radius N u ^ 2)/(1 - radius N u ^ 2) := by
    unfold arg radius
    rw [sq_sqrt hv.le]
    have h : 0 < 1-u/N := sub_pos.mpr ((div_lt_one hn).mpr hu')
    field_simp
  rw [hden]
  refine le_trans (exp_le_exp.mpr ?_) (lower_T hr hr' _)
  exact (div_le_iff₀ hr).mp (Nat.le_ceil _)

theorem arg_zero_ge (hu : 0 < u) (hu' : u < N) : 1 ≤ arg N u 0 :=
  (le_div_iff₀ (sub_pos.mpr hu')).mpr (by linarith)

theorem factor_zero (hu : 0 < u) (hu' : u < N) (J : ℕ) : factor N u J 0 = 1 :=
  div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (outside (arg_zero_ge hu hu') _).1))

theorem factor_bound (hu : 0 < u) (hu' : u < N) (J : ℕ)
    (he : 0 ≤ e) (he' : e ≤ N) : |factor N u J e| ≤ 1 := by
  let n := order J (radius N u)
  have hd : 0 < N-u := by linarith
  have hlo : -1 ≤ arg N u e := (le_div_iff₀ hd).mpr (by linarith)
  have hhi : arg N u e ≤ arg N u 0 :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have hc : 1 ≤ T n (arg N u 0) := (outside (arg_zero_ge hu hu') n).1
  have hp : 0 < T n (arg N u 0) := lt_of_lt_of_le zero_lt_one hc
  rw [factor, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  by_cases h : arg N u e ≤ 1
  · exact (small_T n hlo h).trans hc
  · have ha := le_of_not_ge h
    have hb : 1 ≤ T n (arg N u e) := (outside ha n).1
    rw [abs_of_nonneg (zero_le_one.trans hb)]
    exact (pair_mono n ha hhi).1

theorem factor_decay (hu : 0 < u) (hu' : u < N) (J : ℕ)
    (he : u ≤ e) (he' : e ≤ N) : |factor N u J e| ≤ 2 * exp (-40*(J:ℝ)) := by
  let n := order J (radius N u)
  have hd : 0 < N-u := by linarith
  have hlo : -1 ≤ arg N u e := (le_div_iff₀ hd).mpr (by linarith)
  have hhi : arg N u e ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hc : 1 ≤ T n (arg N u 0) := (outside (arg_zero_ge hu hu') n).1
  have hp : 0 < T n (arg N u 0) := lt_of_lt_of_le zero_lt_one hc
  rw [factor, abs_div, abs_of_pos hp, neg_mul, exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ hp (exp_pos _)]
  exact (mul_le_of_le_one_left (exp_pos _).le (small_T n hlo hhi)).trans
    (denominator_bound hu hu' J)

open scoped Classical
def layers (N J : ℕ) : ℕ :=
  if h : ∃ i : ℕ, N ≤ 2^i * J then Nat.find h else 0

theorem layer_properties {n j : ℕ} (hj : 0 < j) :
    n ≤ 2^(layers n j) * j ∧ ∀ i < layers n j, 2^i * j < n := by
  have h : ∃ i : ℕ, n ≤ 2^i * j :=
    ⟨n, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hj)⟩
  rw [layers, dif_pos h]
  exact ⟨Nat.find_spec h, fun _ hi => lt_of_not_ge (Nat.find_min h hi)⟩

def scale (j i : ℕ) : ℝ := 2^i * (j:ℝ)
def degreeAt (n j i : ℕ) := order j (radius n (scale j i))
def factors (n j i e : ℕ) := factor n (scale j i) j e

theorem scale_lt {n j i : ℕ} (hj : 0 < j) (hi : i < layers n j) : scale j i < n := by
  unfold scale
  exact_mod_cast (layer_properties hj).2 i hi

theorem scalar_correct (t : Branches.Tree) {n j : ℕ} (hj : 0 < j)
    (hN : t.depth ≤ n) (hcap : t.result ≠ none → t.needed ≤ j) (ht : t.Bounded) :
    |t.eval j (Filter.damped j (layers n j) (factors n j)) - t.ideal| ≤ exp (-10 * (j:ℝ)) := by
  apply Filter.damped_filter_correct t hj (layer_properties hj).1 (factors n j) _ _ _ hN hcap ht
  · intro i hi
    unfold factors
    rw [Nat.cast_zero]
    exact factor_zero (by unfold scale; positivity) (scale_lt hj hi) j
  · intro i hi k hk
    exact factor_bound (by unfold scale; positivity) (scale_lt hj hi) j
      (Nat.cast_nonneg k) (Nat.cast_le.mpr hk)
  · intro i hi k hk he
    exact factor_decay (by unfold scale; positivity) (scale_lt hj hi) j
      (by unfold scale; exact_mod_cast he) (Nat.cast_le.mpr hk)

private theorem scale_product {n j : ℕ} (hn : 0 < n) (i : ℕ) :
    (j:ℝ) ≤ (√((n:ℝ)*j) * (3/4)^i) * radius n (scale j i) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hq : (1:ℝ) ≤ (9/8:ℝ)^i := one_le_pow₀ (by norm_num)
  unfold radius scale
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  calc
    _ ≤ (j:ℝ)^2 * (9/8:ℝ)^i := le_mul_of_one_le_right (by positivity) hq
    _ = _ := by
      rw [show (9/8:ℝ) = (3/4:ℝ)^2 * 2 by norm_num, mul_pow, ← pow_mul,
        Nat.mul_comm 2 i, pow_mul]
      field_simp
      ring

theorem degreeAt_bound {n j i : ℕ} (hj : 0 < j) (hi : i < layers n j) :
    (degreeAt n j i : ℝ) ≤ 41 * √((n:ℝ)*j) * (3/4)^i := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) ((layer_properties hj).2 i hi)
  obtain ⟨hr,hr'⟩ := radius_range (by unfold scale; positivity) (scale_lt hj hi)
  have hjr : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hc := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 40*j/radius n (scale j i) by positivity)
  apply le_trans hc.le
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul]
  linarith [scale_product (j:=j) hn i]

private theorem geom (m : ℕ) : (∑ i ∈ Finset.range m, (3/4:ℝ)^i) ≤ 4 := by
  have h : (∑ i ∈ Finset.range m, (3/4:ℝ)^i) = 4 - 4 * (3/4:ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]
  exact sub_le_self _ (by positivity)

theorem total_degree {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    ((j + ∑ i ∈ Finset.range (layers n j), degreeAt n j i : ℕ) : ℝ) ≤
      165 * √((n:ℝ)*j) := by
  have hx : (j:ℝ) ≤ √((n:ℝ)*j) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjn) (by positivity)
  push_cast
  have hs : (∑ i ∈ Finset.range (layers n j), (degreeAt n j i:ℝ)) ≤
      41 * √((n:ℝ)*j) * 4 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (layers n j), 41 * √((n:ℝ)*j) * (3/4:ℝ)^i :=
        Finset.sum_le_sum (fun i hi => degreeAt_bound hj (Finset.mem_range.mp hi))
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geom _) (by positivity)
  linarith

open Polynomial

/-- Chebyshev recurrence over the polynomial ring at an affine input. -/
def chebPoly (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => p
  | n+2 => C 2 * p * chebPoly p (n+1) - chebPoly p n

theorem eval_chebPoly (p : ℝ[X]) (x : ℝ) (n : ℕ) :
    (chebPoly p n).eval x = T n (p.eval x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebPoly, T, pair]
  | one => simp [chebPoly, T, pair]
  | more k hk hk' =>
    rw [chebPoly, eval_sub, eval_mul, eval_mul, eval_C, hk', hk, recurrence]

theorem degree_chebPoly {p : ℝ[X]} (hp : p.natDegree ≤ 1) (n : ℕ) :
    (chebPoly p n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebPoly]
  | one => exact hp
  | more k hk hk' =>
    rw [chebPoly]
    have ha := natDegree_mul_le_of_le (natDegree_C (2:ℝ)).le hp
    refine le_trans (natDegree_sub_le_of_le (natDegree_mul_le_of_le ha hk') hk) ?_
    omega

def affine (n u : ℝ) : ℝ[X] :=
  (C (n+u) - C 2 * X) * C ((n-u)⁻¹)

theorem affine_eval (n u x : ℝ) : (affine n u).eval x = arg n u x := by
  simp [affine, arg, div_eq_mul_inv]

theorem affine_degree (n u : ℝ) : (affine n u).natDegree ≤ 1 := by
  unfold affine
  have hd := natDegree_mul_le_of_le (natDegree_C (2:ℝ)).le (natDegree_X (R := ℝ)).le
  exact natDegree_mul_le_of_le (natDegree_sub_le_of_le (natDegree_C (n+u)).le hd)
    (natDegree_C _).le

def bandPoly (n j i : ℕ) : ℝ[X] :=
  chebPoly (affine n (scale j i)) (degreeAt n j i) *
    C ((T (degreeAt n j i) (arg n (scale j i) 0))⁻¹)

theorem eval_bandPoly (n j i e : ℕ) :
    (bandPoly n j i).eval (e:ℝ) = factors n j i e := by
  rw [bandPoly, eval_mul, eval_C, eval_chebPoly, affine_eval, factors, factor, div_eq_mul_inv]
  rfl

theorem degree_bandPoly (n j i : ℕ) :
    (bandPoly n j i).natDegree ≤ degreeAt n j i := by
  unfold bandPoly
  exact natDegree_mul_le_of_le (degree_chebPoly (affine_degree _ _) _) (natDegree_C _).le

def linearRoot (i : ℕ) : ℝ[X] := 1 - X * C (((i:ℝ)+1)⁻¹)

theorem degree_linearRoot (i : ℕ) : (linearRoot i).natDegree ≤ 1 := by
  unfold linearRoot
  exact natDegree_sub_le_of_le natDegree_one.le
    (natDegree_mul_le_of_le natDegree_X.le (natDegree_C _).le)

/-- The actual one-variable polynomial, before substitution of the sum
of individual missed-test indicators. -/
def P (n j : ℕ) : ℝ[X] :=
  (∏ i ∈ Finset.range j, linearRoot i) *
    ∏ i ∈ Finset.range (layers n j), bandPoly n j i

theorem eval_P (n j e : ℕ) :
    (P n j).eval (e:ℝ) = Filter.damped j (layers n j) (factors n j) e := by
  simp only [P, eval_mul, eval_prod, eval_bandPoly, linearRoot, eval_sub, eval_one,
    eval_X, eval_C, Filter.damped, Filter.roots, div_eq_mul_inv]

private theorem degree_prod (q : ℕ → ℝ[X]) (d : ℕ → ℕ)
    (h : ∀ i, (q i).natDegree ≤ d i) (k : ℕ) :
    (∏ i ∈ Finset.range k, q i).natDegree ≤ ∑ i ∈ Finset.range k, d i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    exact natDegree_mul_le_of_le ih (h k)

/-- Numerical degree bound for the actual polynomial in ℝ[X]. -/
theorem degree_P {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    ((P n j).natDegree : ℝ) ≤ 165 * √((n:ℝ)*j) := by
  apply le_trans _ (total_degree hj hjn)
  apply Nat.cast_le.mpr
  have hr : (∏ i ∈ Finset.range j, linearRoot i).natDegree ≤ j := by
    simpa using degree_prod linearRoot (fun _ => 1) degree_linearRoot j
  exact natDegree_mul_le_of_le hr
    (degree_prod (bandPoly n j) (degreeAt n j) (degree_bandPoly n j) _)

/-- The quantitative branch estimate with no scalar estimates assumed. -/
theorem polynomial_correct (t : Branches.Tree) {n j : ℕ} (hj : 0 < j)
    (hN : t.depth ≤ n) (hcap : t.result ≠ none → t.needed ≤ j) (ht : t.Bounded) :
    |t.eval j (fun e => (P n j).eval (e:ℝ)) - t.ideal| ≤ exp (-10 * (j:ℝ)) := by
  simp only [eval_P]
  exact scalar_correct t hj hN hcap ht

theorem P_zero {n j : ℕ} (hj : 0 < j) : (P n j).eval 0 = 1 := by
  rw [← Nat.cast_zero (R := ℝ), eval_P]
  apply Filter.damped_zero
  intro i hi
  unfold factors
  rw [Nat.cast_zero]
  exact factor_zero (by unfold scale; positivity) (scale_lt hj hi) j

theorem P_tail {n j : ℕ} (hj : 0 < j) :
    ∑ i ∈ Finset.range n, (Nat.choose ((i+1)+j+1) j : ℝ) *
      |(P n j).eval ((i+1 : ℕ):ℝ)| ≤ exp (-10 * (j:ℝ)) := by
  simp only [eval_P]
  apply Filter.weighted_tail hj _ (fun _ he hle => Filter.damped_vanish _ he hle)
  intro e l he hlo _
  apply Filter.damped_suppression hj (layer_properties hj).1
    (factors n j) _ _ e l he hlo
  · intro i hi k hk
    exact factor_bound (by unfold scale; positivity) (scale_lt hj hi) j
      (Nat.cast_nonneg k) (Nat.cast_le.mpr hk)
  · intro i hi k hk ha
    exact factor_decay (by unfold scale; positivity) (scale_lt hj hi) j
      (by unfold scale; exact_mod_cast ha) (Nat.cast_le.mpr hk)

/-- Scalar filter theorem in the form of the three quantitative claims
that precede multilinearization. -/
theorem exists_filter {n j : ℕ} (hj : 0 < j) (hjn : j ≤ n) :
    ∃ p : ℝ[X], p.eval 0 = 1 ∧
      (p.natDegree : ℝ) ≤ 165 * √((n:ℝ)*j) ∧
      ∑ i ∈ Finset.range n, (Nat.choose ((i+1)+j+1) j : ℝ) *
        |p.eval ((i+1 : ℕ):ℝ)| ≤ exp (-10 * (j:ℝ)) :=
  ⟨P n j, P_zero hj, degree_P hj hjn, P_tail hj⟩

end RangeParity.Damping
end
end

/-! ## Norm -/

section
open Polynomial Real

noncomputable section
namespace RangeParity.CoeffNorm
open Damping

/-- Explicit expansion in Boolean monomials. Repeated monomials can have
different indices. The norm counts all of them before cancellation. -/
def Cost (n : ℕ) (p : ℝ[X]) (d : ℕ) (x : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (r : I → Finset (Fin n)),
    (∀ R : Finset (Fin n), p.eval (R.card:ℝ) = ∑ i, if r i ⊆ R then c i else 0) ∧
    (∀ i, (r i).card ≤ d) ∧ ∑ i, |c i| ≤ x

variable {n j d e : ℕ} {p q : ℝ[X]} {x y : ℝ}

theorem Cost.relax (h : Cost n p d x) (hd : d ≤ e) (hx : x ≤ y) : Cost n p e y := by
  obtain ⟨I,f,c,r,hp,hr,hc⟩ := h
  exact ⟨I,f,c,r,hp,fun i => (hr i).trans hd,hc.trans hx⟩

theorem constCost (a : ℝ) : Cost n (C a) 0 |a| := by
  refine ⟨Unit,inferInstance,fun _ => a,fun _ => ∅,?_,?_,?_⟩ <;> simp

theorem oneCost : Cost n 1 0 1 := by simpa using constCost (n:=n) 1

theorem varCost : Cost n X 1 n := by
  refine ⟨Fin n,inferInstance,fun _ => 1,fun i => {i},?_,by simp,by simp⟩
  intro R
  simp only [eval_X,Finset.singleton_subset_iff]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp

theorem Cost.sub (h : Cost n p d x) (k : Cost n q e y) :
    Cost n (p-q) (max d e) (x+y) := by
  obtain ⟨I,f,c,r,hp,hr,hc⟩ := h
  obtain ⟨J,g,b,s,hq,hs,hb⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim c (fun i => -b i),Sum.elim r s,?_,?_,?_⟩
  · intro R
    rw [eval_sub,hp,hq,Fintype.sum_sum_type,sub_eq_add_neg,← Finset.sum_neg_distrib]
    simp only [Sum.elim_inl, Sum.elim_inr]
    apply congrArg (_ + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  · rintro (i|i)
    · exact (hr i).trans (le_max_left _ _)
    · exact (hs i).trans (le_max_right _ _)
  · rw [Fintype.sum_sum_type]
    simpa using add_le_add hc hb

theorem Cost.mul (h : Cost n p d x) (k : Cost n q e y) :
    Cost n (p*q) (d+e) (x*y) := by
  obtain ⟨I,f,c,r,hp,hr,hc⟩ := h
  obtain ⟨J,g,b,s,hq,hs,hb⟩ := k
  refine ⟨I × J,inferInstance,fun z => c z.1 * b z.2,fun z => r z.1 ∪ s z.2,?_,?_,?_⟩
  · intro R
    rw [eval_mul,hp,hq,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hi : r i ⊆ R <;> by_cases ha : s a ⊆ R <;>
      simp [Finset.union_subset_iff,hi,ha]
  · exact fun z => (Finset.card_union_le _ _).trans (Nat.add_le_add (hr z.1) (hs z.2))
  · rw [Fintype.sum_prod_type]
    simp only [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul hc hb (by positivity) (le_trans (by positivity) hc)

theorem power_le_T (hx : 1 ≤ x) (k : ℕ) : x^k ≤ T k x := by
  induction k with
  | zero => simp [T,pair]
  | succ k ih =>
    rw [pow_succ', T,pair]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hx))
      (mul_nonneg (by nlinarith) (outside hx k).2)

theorem chebCost (hx : 1 ≤ x) (h : Cost n p 1 (3*x)) (k : ℕ) :
    Cost n (chebPoly p k) k ((7*x)^k) := by
  have hx0 := zero_le_one.trans hx
  induction k using Nat.twoStepInduction with
  | zero => simpa [chebPoly] using (oneCost (n:=n))
  | one =>
    rw [chebPoly,pow_one]
    exact h.relax le_rfl (by linarith)
  | more k hk hk' =>
    rw [chebPoly]
    apply ((((constCost 2).mul h).mul hk').sub hk).relax (by omega)
    rw [abs_of_pos (by norm_num : (0:ℝ)<2), pow_succ _ (k+1),pow_succ _ k]
    have hs : 1 ≤ 7*x^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ (7*x)^k by positivity)]

theorem affineCost {u : ℝ} (hu : 0 < u) (hu' : u < n) :
    Cost n (affine n u) 1 (3 * arg n u 0) := by
  have hnu := sub_pos.mpr hu'
  apply (((constCost ((n:ℝ)+u)).sub ((constCost 2).mul varCost)).mul
    (constCost (((n:ℝ)-u)⁻¹))).relax (by decide)
  rw [abs_of_pos (by positivity : 0 < (n:ℝ)+u),abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (inv_pos.mpr hnu),arg, ← div_eq_mul_inv, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hnu.le

theorem bandCost {i : ℕ} (hj : 0 < j) (hi : i < layers n j) :
    Cost n (bandPoly n j i) (degreeAt n j i) (7 ^ degreeAt n j i) := by
  have hu : 0 < scale j i := by unfold scale; positivity
  have hx := arg_zero_ge hu (scale_lt hj hi)
  have hp : 0 < T (degreeAt n j i) (arg n (scale j i) 0) :=
    lt_of_lt_of_le zero_lt_one (outside hx _).1
  apply ((chebCost hx (affineCost hu (scale_lt hj hi)) (degreeAt n j i)).mul
    (constCost ((T (degreeAt n j i) (arg n (scale j i) 0))⁻¹))).relax le_rfl
  rw [abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv, div_le_iff₀ hp, mul_pow]
  exact mul_le_mul_of_nonneg_left (power_le_T hx _) (by positivity)

theorem bandsCost (hj : 0 < j) (k : ℕ) (hk : k ≤ layers n j) :
    Cost n (∏ i ∈ Finset.range k, bandPoly n j i)
      (∑ i ∈ Finset.range k, degreeAt n j i) (7 ^ ∑ i ∈ Finset.range k, degreeAt n j i) := by
  induction k with
  | zero => simpa using (oneCost (n:=n))
  | succ k ih =>
    rw [Finset.prod_range_succ,Finset.sum_range_succ,pow_add]
    exact (ih (by omega)).mul (bandCost hj hk)

theorem rootsCost (k : ℕ) (hk : k ≤ j) :
    Cost n (∏ i ∈ Finset.range k, linearRoot i) k
      (((n:ℝ)+j)^k / k.factorial) := by
  induction k with
  | zero => simpa using (oneCost (n:=n))
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have ht := oneCost.sub (varCost (n:=n) |>.mul (constCost (((k:ℝ)+1)⁻¹)))
    apply ((ih (by omega)).mul ht).relax le_rfl
    have hkk : (k:ℝ)+1 ≤ j := by exact_mod_cast hk
    have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    rw [abs_of_pos (by positivity : 0 < ((k:ℝ)+1)⁻¹),Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    rw [mul_comm (k.factorial:ℝ)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hkk (show 0 ≤ ((n:ℝ)+j)^k by positivity)]

theorem rootsBound (hj : 0 < j) (hjn : j ≤ n) :
    ((n:ℝ)+j)^j / j.factorial ≤ exp (3*√((n:ℝ)*j)) := by
  let r := √((n:ℝ)*j) / j
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hr : 0 ≤ r := by unfold r; positivity
  have hr2 : (j:ℝ)*r^2 = n := by
    unfold r
    rw [div_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  have hsum : (n:ℝ)+j ≤ j * exp (2*r) := by
    rw [two_mul,exp_add,← sq]
    have ha : r^2+1 ≤ exp r ^ 2 := by nlinarith [add_one_le_exp r]
    nlinarith [mul_le_mul_of_nonneg_left ha hj'.le]
  have hjr : (j:ℝ) ≤ √((n:ℝ)*j) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [sq_sqrt (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjn) hj'.le
  calc
    _ ≤ ((j:ℝ) * exp (2*r))^j / j.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hsum _) (by positivity)
    _ = ((j:ℝ)^j / j.factorial) * exp ((j:ℝ)*(2*r)) := by
      rw [exp_nat_mul,mul_pow,div_mul_eq_mul_div]
    _ ≤ exp j * exp ((j:ℝ)*(2*r)) :=
      mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp _ hj'.le j) (by positivity)
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      have he : (j:ℝ)*r = √((n:ℝ)*j) := by unfold r; field_simp
      linarith

/-- After substituting the sum of the Boolean variables, the polynomial
admits a signed monomial expansion with degree and log norm both O(√(nj)). -/
theorem expansion (hj : 0 < j) (hjn : j ≤ n) :
    Cost n (P n j) (j + ∑ i ∈ Finset.range (layers n j), degreeAt n j i)
      (exp (993 * √((n:ℝ)*j))) := by
  let k := ∑ i ∈ Finset.range (layers n j), degreeAt n j i
  have hk : (k:ℝ) ≤ 165 * √((n:ℝ)*j) :=
    (Nat.cast_le.mpr (Nat.le_add_left k j)).trans (total_degree hj hjn)
  apply ((rootsCost (n:=n) j le_rfl).mul (bandsCost hj _ le_rfl)).relax le_rfl
  have h7 : (7:ℝ) ≤ exp 6 := by linarith [add_one_le_exp 6]
  calc
    _ ≤ exp (3 * √((n:ℝ)*j)) * (exp 6)^k :=
      mul_le_mul (rootsBound hj hjn) (pow_le_pow_left₀ (by norm_num) h7 k)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      linarith

end RangeParity.CoeffNorm
end
end

/-! ## BatchFilter -/

section
/-! One and the same polynomial has the required tree error, degree
and Boolean expansion at the budgets used by the lower bound. -/
noncomputable section
namespace RangeParity
open Polynomial Real

theorem batch_filter {k v : ℕ} (hk : 0 < k) (hv : 0 < v) :
    let N := k * (v^2)^2
    let J := k * v^2
    let d := 165 * (k * v^3)
    ∃ p : ℝ[X], p.eval 0 = 1 ∧ p.natDegree ≤ d ∧
      CoeffNorm.Cost N p d (exp (993 * ((k * v^3:ℕ):ℝ))) ∧
      ∀ t : Branches.Tree, t.depth ≤ N → (t.result ≠ none → t.needed ≤ J) →
        t.Bounded → |t.eval J (fun e => p.eval (e:ℝ)) - t.ideal| ≤ exp (-10 * (J:ℝ)) := by
  intro N J d
  have hj : 0 < J := by unfold J; positivity
  have hjn : J ≤ N := Nat.mul_le_mul_left k
    (le_self_pow₀ (Nat.one_le_iff_ne_zero.mpr (by positivity : v^2 ≠ 0)) (by decide : 2 ≠ (0:ℕ)))
  have root : √((N:ℝ)*J) = ((k * v^3:ℕ):ℝ) := by
    rw [← Nat.cast_mul, show N*J = (k*v^3)^2 from Scale.budget_product k v, Nat.cast_pow,
      Real.sqrt_sq (by positivity)]
  have deg := Damping.total_degree hj hjn
  rw [root] at deg
  have hd : J + ∑ i ∈ Finset.range (Damping.layers N J), Damping.degreeAt N J i ≤ d := by
    unfold d
    exact_mod_cast deg
  have hdeg := Damping.degree_P hj hjn
  rw [root] at hdeg
  refine ⟨Damping.P N J, Damping.P_zero hj, ?_, ?_, fun t => Damping.polynomial_correct t hj⟩
  · unfold d
    exact_mod_cast hdeg
  · exact (CoeffNorm.expansion hj hjn).relax hd (by rw [root])

end RangeParity
end
end

/-! ## Repeats -/

section
/-!
# Private edges and adaptive repeat counting

The ordered set of visits represents all layers of all batches in an
even-moment expansion. An edge label includes the layer. A repeat is
defined only using earlier unmarked visits. The count of all exceptions
uses an adaptive branching inequality, never independence of repeats.
All probability inequalities for a uniform finite experiment are written
with the denominators cleared.
-/

namespace RangeParity.Repeats

open Finset

section Visits

variable {V E : Type*} [LinearOrder V] [DecidableEq E]

/-- An unmarked visit whose edge has already occurred at an unmarked visit. -/
def repeats (visits marked : Finset V) (edge : V → E) : Finset V :=
  (visits \ marked).filter fun x =>
    ∃ y ∈ visits \ marked, y < x ∧ edge y = edge x

/-- The selected visit uses its edge exactly once, even counting all other visits. -/
def HasPrivate (visits selected : Finset V) (edge : V → E) : Prop :=
  ∃ x ∈ selected, ∀ y ∈ visits, edge y = edge x → y = x

theorem repeats_subset (visits marked : Finset V) (edge : V → E) :
    repeats visits marked edge ⊆ visits := by
  intro x hx
  exact (mem_sdiff.mp (mem_filter.mp hx).1).1

/-- After removing all marked visits and repeats there is at most one
remaining representative of each edge. -/
theorem survivors_injective (visits marked : Finset V) (edge : V → E) :
    Set.InjOn edge ↑(visits \ (marked ∪ repeats visits marked edge)) := by
  have notEarlier :
      ∀ x ∈ visits \ (marked ∪ repeats visits marked edge),
      ∀ y ∈ visits \ (marked ∪ repeats visits marked edge),
      edge y = edge x → ¬ y < x := by
    intro x hx y hy he hlt
    obtain ⟨hxv, hxb⟩ := mem_sdiff.mp hx
    obtain ⟨hyv, hyb⟩ := mem_sdiff.mp hy
    have hxm : x ∉ marked := fun h => hxb (mem_union.mpr (.inl h))
    have hym : y ∉ marked := fun h => hyb (mem_union.mpr (.inl h))
    apply hxb
    apply mem_union.mpr
    right
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxv, hxm⟩, y, mem_sdiff.mpr ⟨hyv, hym⟩, hlt, he⟩
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt (notEarlier x hx y hy he.symm))
    (le_of_not_gt (notEarlier y hy x hx he))

/-- Charge one possible selected survivor plus one removed visit to each
marked visit or repeat. The sets of selected and marked visits may overlap. -/
theorem no_private_card (visits selected marked : Finset V) (edge : V → E)
    (hs : selected ⊆ visits) (hn : ¬ HasPrivate visits selected edge) :
    selected.card ≤ 2 * (marked.card + (repeats visits marked edge).card) := by
  let bad := marked ∪ repeats visits marked edge
  have inj := survivors_injective visits marked edge
  have subset : selected \ bad ⊆ visits \ bad := by
    intro x hx
    exact mem_sdiff.mpr ⟨hs (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  have ht : (selected \ bad).card ≤ (bad.image edge).card := by
    apply card_le_card_of_injOn edge _ (inj.mono (show
      (↑(selected \ bad) : Set V) ⊆ ↑(visits \ bad) from subset))
    intro x hx
    by_contra hb
    apply hn
    refine ⟨x, (mem_sdiff.mp hx).1, ?_⟩
    intro y hy he
    have hyb : y ∉ bad := fun h => hb (mem_image.mpr ⟨y, h, he⟩)
    exact inj (mem_sdiff.mpr ⟨hy, hyb⟩) (subset hx) he
  have ht' : (selected \ bad).card ≤ bad.card := ht.trans card_image_le
  have h₁ : selected.card ≤ (selected \ bad).card + bad.card := card_le_card_sdiff_add_card
  have h₂ : bad.card ≤ marked.card + (repeats visits marked edge).card := card_union_le _ _
  omega

theorem private_of_few_repeats (visits selected marked : Finset V) (edge : V → E)
    (hs : selected ⊆ visits)
    (hsize : 2 * (marked.card + (repeats visits marked edge).card) < selected.card) :
    HasPrivate visits selected edge := by
  by_contra hn
  exact (Nat.not_le_of_lt hsize) (no_private_card visits selected marked edge hs hn)

/-- Integer form of the constants in the butterfly moment comparison. -/
theorem private_of_regular (visits selected marked : Finset V) (edge : V → E)
    (hs : selected ⊆ visits)
    (hsel : visits.card ≤ 1024 * selected.card)
    (hmark : 8192 * marked.card ≤ visits.card)
    (hrep : 4096 * (repeats visits marked edge).card < visits.card) :
    HasPrivate visits selected edge := by
  apply private_of_few_repeats visits selected marked edge hs
  omega

end Visits

section Exposure

variable {V Ω : Type*} [LinearOrder V]

/-- Outcomes at which all positions in a specified set are repeats. -/
def hits (space : Finset Ω) (bad : Ω → Finset V) (I : Finset V) : Finset Ω :=
  space.filter fun ω => I ⊆ bad ω

/-- Condition only on the specified earlier repeat events. It is permissible
for the set of bad digits to depend on the full earlier exposure. -/
def BranchBound (space : Finset Ω) (visits : Finset V) (bad : Ω → Finset V)
    (num den : ℕ) : Prop :=
  ∀ j ∈ visits, ∀ I ⊆ visits, (∀ i ∈ I, i < j) →
    (hits space bad (insert j I)).card * den ≤ (hits space bad I).card * num

/-- Multiplication of the conditional bounds in chronological order. -/
theorem prescribed_bound (space : Finset Ω) (visits : Finset V) (bad : Ω → Finset V)
    (num den : ℕ) (hb : BranchBound space visits bad num den)
    (I : Finset V) (hI : I ⊆ visits) :
    (hits space bad I).card * den ^ I.card ≤ space.card * num ^ I.card := by
  induction I using Finset.induction_on_max with
  | h0 => simp [hits]
  | step j I hlt ih =>
    have hj : j ∈ visits := hI (mem_insert_self _ _)
    have hs : I ⊆ visits := fun i hi => hI (mem_insert_of_mem hi)
    have hn : j ∉ I := fun h => (lt_irrefl j) (hlt j h)
    rw [card_insert_of_not_mem hn, pow_succ, pow_succ]
    calc
      _ = ((hits space bad (insert j I)).card * den) * den ^ I.card := by ac_rfl
      _ ≤ ((hits space bad I).card * num) * den ^ I.card :=
        Nat.mul_le_mul_right _ (hb j hj I hs hlt)
      _ = ((hits space bad I).card * den ^ I.card) * num := by ac_rfl
      _ ≤ (space.card * num ^ I.card) * num := Nat.mul_le_mul_right _ (ih hs)
      _ = _ := Nat.mul_assoc _ _ _

/-- Uniform finite union bound, with the binomial coefficient retained. -/
theorem adaptive_union_bound [DecidableEq Ω] (space : Finset Ω) (visits : Finset V) (bad : Ω → Finset V)
    (num den r : ℕ) (hb : BranchBound space visits bad num den)
    (hsub : ∀ ω ∈ space, bad ω ⊆ visits) :
    (space.filter fun ω => r ≤ (bad ω).card).card * den ^ r ≤
      visits.card.choose r * (space.card * num ^ r) := by
  let candidates := visits.powersetCard r
  have hs : (space.filter fun ω => r ≤ (bad ω).card) ⊆
      candidates.biUnion (hits space bad) := by
    intro ω hω
    obtain ⟨hm, hc⟩ := mem_filter.mp hω
    obtain ⟨I, hi, hcard⟩ := exists_subset_card_eq hc
    exact mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨hi.trans (hsub ω hm), hcard⟩,
      mem_filter.mpr ⟨hm, hi⟩⟩
  calc
    _ ≤ (∑ I ∈ candidates, (hits space bad I).card) * den ^ r :=
      Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ I ∈ candidates, (hits space bad I).card * den ^ r := sum_mul _ _ _
    _ ≤ ∑ _I ∈ candidates, space.card * num ^ r := by
      apply sum_le_sum
      intro I hi
      have hi' := mem_powersetCard.mp hi
      simpa only [hi'.2] using prescribed_bound space visits bad num den hb I hi'.1
    _ = _ := by simp [candidates]


variable [DecidableEq Ω]

/-- Exchange the current digit with a spare independent digit. An injective
exchange that leaves all earlier repeats intact and sends each repeat to
one of at most num possible spare digits gives the branching inequality.
The test for being regular is deliberately absent from these hypotheses. -/
theorem branch_of_exchange {D : Type*} [DecidableEq D]
    (space : Finset Ω) (visits : Finset V) (bad : Ω → Finset V)
    (digits : Finset D) (num : ℕ)
    (forbidden : V → Ω → Finset D)
    (swap : V → Ω × D → Ω × D)
    (hinj : ∀ j ∈ visits, Function.Injective (swap j))
    (hstay : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, (swap j (ω,d)).1 ∈ space)
    (hprev : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits,
      ∀ i ∈ bad ω, i < j → i ∈ bad (swap j (ω,d)).1)
    (hforbid : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, j ∈ bad ω →
      (swap j (ω,d)).2 ∈ forbidden j (swap j (ω,d)).1)
    (hnum : ∀ j ∈ visits, ∀ ω ∈ space, (forbidden j ω).card ≤ num) :
    BranchBound space visits bad num digits.card := by
  intro j hj I _ hlt
  let S := hits space bad I
  let targets := fun ω => ({ω} : Finset Ω) ×ˢ forbidden j ω
  have hcard : ((hits space bad (insert j I)) ×ˢ digits).card ≤ (S.biUnion targets).card := by
    apply card_le_card_of_injOn (swap j) _ (hinj j hj).injOn
    rintro ⟨ω, d⟩ hp
    obtain ⟨hm, hd⟩ := mem_product.mp hp
    obtain ⟨hw, hall⟩ := mem_filter.mp hm
    have hx : (swap j (ω,d)).1 ∈ S := by
      apply mem_filter.mpr
      refine ⟨hstay j hj ω hw d hd, ?_⟩
      intro i hi
      exact hprev j hj ω hw d hd i (hall (mem_insert_of_mem hi)) (hlt i hi)
    apply mem_biUnion.mpr
    refine ⟨_, hx, mem_product.mpr ⟨mem_singleton_self _, ?_⟩⟩
    exact hforbid j hj ω hw d hd (hall (mem_insert_self _ _))
  rw [card_product] at hcard
  calc
    _ ≤ ∑ ω ∈ S, (targets ω).card := hcard.trans card_biUnion_le
    _ ≤ ∑ _ω ∈ S, num := by
      apply sum_le_sum
      intro ω hω
      simpa [targets] using hnum j hj ω (mem_filter.mp hω).1
    _ = _ := by simp [S]

omit [LinearOrder V] in
theorem choose_le_powerset (visits : Finset V) (r : ℕ) :
    visits.card.choose r ≤ 2 ^ visits.card := by
  rw [← card_powersetCard r visits, ← card_powerset visits]
  exact card_le_card fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1

/-- A ceiling threshold, so no divisibility hypothesis on the batch size is needed. -/
def cutoff (n : ℕ) : ℕ := (n + 4095) / 4096

/-- The entire exceptional set after cancellation is contained in the
large-repeat event on the *original* finite space. The parameters num,
den are the branching numerator and denominator, for instance A*v and B. -/
theorem exceptional_bound {E : Type*} [DecidableEq E]
    (space exceptional : Finset Ω) (visits : Finset V)
    (selected marked : Ω → Finset V) (edge : Ω → V → E) (num den : ℕ)
    (hb : BranchBound space visits (fun ω => repeats visits (marked ω) (edge ω)) num den)
    (hex : exceptional ⊆ space)
    (hs : ∀ ω ∈ exceptional, selected ω ⊆ visits)
    (hsel : ∀ ω ∈ exceptional, visits.card ≤ 1024 * (selected ω).card)
    (hmark : ∀ ω ∈ exceptional, 8192 * (marked ω).card ≤ visits.card)
    (hn : ∀ ω ∈ exceptional, ¬ HasPrivate visits (selected ω) (edge ω)) :
    exceptional.card * den ^ cutoff visits.card ≤
      2 ^ visits.card * (space.card * num ^ cutoff visits.card) := by
  let bad := fun ω => repeats visits (marked ω) (edge ω)
  have hsub : exceptional ⊆ space.filter (fun ω => cutoff visits.card ≤ (bad ω).card) := by
    intro ω hw
    refine mem_filter.mpr ⟨hex hw, ?_⟩
    have hrep : ¬ 4096 * (bad ω).card < visits.card := by
      intro h
      exact hn ω hw (private_of_regular visits (selected ω) (marked ω) (edge ω)
        (hs ω hw) (hsel ω hw) (hmark ω hw) h)
    unfold cutoff
    omega
  exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
    ((adaptive_union_bound space visits bad num den (cutoff visits.card) hb
      (fun _ _ => repeats_subset _ _ _)).trans
      (Nat.mul_le_mul_right _ (choose_le_powerset visits _)))

end Exposure

section Digits

variable {V Ω G D : Type*} [LinearOrder V] [DecidableEq Ω] [DecidableEq G] [DecidableEq D]

/-- Here the group name includes both the layer and the entering vertex. -/
def competitors (visits marked : Finset V) (group : V → G) (j : V) : Finset V :=
  (visits \ marked).filter fun i => i < j ∧ group i = group j

/-- A digit can create a repeat only by matching a previous unmarked visit
to the same group. An exchange is allowed to change *any* later quantities.
The bound on earlier competitors need only hold at unmarked visits. -/
theorem repeat_branch_of_digits
    (space : Finset Ω) (visits : Finset V) (marked : Ω → Finset V)
    (group : Ω → V → G) (digit : Ω → V → D) (digits : Finset D) (cap : ℕ)
    (swap : V → Ω × D → Ω × D)
    (hinj : ∀ j ∈ visits, Function.Injective (swap j))
    (hstay : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, (swap j (ω,d)).1 ∈ space)
    (hspare : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, (swap j (ω,d)).2 = digit ω j)
    (hmarks : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, ∀ i ≤ j,
      i ∉ marked ω → i ∉ marked (swap j (ω,d)).1)
    (hgroups : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, ∀ i ≤ j,
      group (swap j (ω,d)).1 i = group ω i)
    (hearlier : ∀ j ∈ visits, ∀ ω ∈ space, ∀ d ∈ digits, ∀ i < j,
      digit (swap j (ω,d)).1 i = digit ω i)
    (hload : ∀ j ∈ visits, ∀ ω ∈ space, j ∉ marked ω →
      (competitors visits (marked ω) (group ω) j).card ≤ cap) :
    BranchBound space visits
      (fun ω => repeats visits (marked ω) (fun i => (group ω i, digit ω i)))
      cap digits.card := by
  let forbidden := fun j ω =>
    if j ∈ marked ω then (∅ : Finset D)
    else (competitors visits (marked ω) (group ω) j).image (digit ω)
  apply branch_of_exchange space visits _ digits cap forbidden swap hinj hstay
  · intro j hj ω hw d hd i hi hij
    obtain ⟨hu, k, hk, hki, he⟩ := mem_filter.mp hi
    obtain ⟨hiv, him⟩ := mem_sdiff.mp hu
    obtain ⟨hkv, hkm⟩ := mem_sdiff.mp hk
    have hkj := lt_trans hki hij
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hiv, hmarks j hj ω hw d hd i hij.le him⟩,
      k, mem_sdiff.mpr ⟨hkv, hmarks j hj ω hw d hd k hkj.le hkm⟩, hki, ?_⟩
    dsimp only
    rw [hgroups j hj ω hw d hd k hkj.le, hgroups j hj ω hw d hd i hij.le,
        hearlier j hj ω hw d hd k hkj, hearlier j hj ω hw d hd i hij]
    exact he
  · intro j hj ω hw d hd hrep
    obtain ⟨hu, i, hi, hij, he⟩ := mem_filter.mp hrep
    have hjm := hmarks j hj ω hw d hd j le_rfl (mem_sdiff.mp hu).2
    obtain ⟨hiv, him⟩ := mem_sdiff.mp hi
    obtain ⟨hg, hx⟩ := Prod.mk.inj he
    dsimp only [forbidden]
    rw [if_neg hjm]
    refine mem_image.mpr ⟨i, mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hiv, hmarks j hj ω hw d hd i hij.le him⟩, hij, ?_⟩, ?_⟩
    · rw [hgroups j hj ω hw d hd i hij.le, hgroups j hj ω hw d hd j le_rfl, hg]
    · rw [hearlier j hj ω hw d hd i hij, hspare j hj ω hw d hd, hx]
  · intro j hj ω hw
    dsimp only [forbidden]
    split
    · simp
    · exact card_image_le.trans (hload j hj ω hw (by assumption))

/-- The simultaneous independent-digit experiment. Once sources are fixed,
assign a fresh digit to each visit. Groups and marks at i must be unchanged
by overwriting any digit at j ≥ i. Later visits can use that digit freely. -/
theorem uniform_digit_branch [Fintype V] [Fintype D]
    (marked : (V → D) → Finset V) (group : (V → D) → V → G) (cap : ℕ)
    (hmarks : ∀ (ω : V → D) (j : V) (d : D), ∀ i ≤ j,
      i ∉ marked ω → i ∉ marked (Function.update ω j d))
    (hgroups : ∀ (ω : V → D) (j : V) (d : D), ∀ i ≤ j,
      group (Function.update ω j d) i = group ω i)
    (hload : ∀ (ω : V → D) (j : V), j ∉ marked ω →
      (competitors univ (marked ω) (group ω) j).card ≤ cap) :
    BranchBound univ univ
      (fun ω => repeats univ (marked ω) (fun i => (group ω i, ω i)))
      cap (Fintype.card D) := by
  let swap := fun (j : V) (p : (V → D) × D) => (Function.update p.1 j p.2, p.1 j)
  have hinv : ∀ j, Function.Involutive (swap j) := by
    rintro j ⟨ω, d⟩
    simp [swap, Function.update_idem, Function.update_eq_self]
  apply repeat_branch_of_digits univ univ marked group (fun ω => ω) univ cap swap
  · exact fun j _ => (hinv j).injective
  · exact fun _ _ _ _ _ _ => mem_univ _
  · exact fun _ _ _ _ _ _ => rfl
  · exact fun j _ ω _ d _ i hi => hmarks ω j d i hi
  · exact fun j _ ω _ d _ i hi => hgroups ω j d i hi
  · exact fun _ _ _ _ _ _ _ hi => Function.update_of_ne hi.ne _ _
  · exact fun j _ ω _ => hload ω j

/-- The complete counting estimate for the exceptional regular expansions.
In the butterfly application card V = k*d*v, card D = B and cap = A*v.
The selected subset can even vary between outcomes. -/
theorem uniform_exceptional_bound [Fintype V] [Fintype D]
    (exceptional : Finset (V → D)) (selected marked : (V → D) → Finset V)
    (group : (V → D) → V → G) (cap : ℕ)
    (hmarks : ∀ (ω : V → D) (j : V) (d : D), ∀ i ≤ j,
      i ∉ marked ω → i ∉ marked (Function.update ω j d))
    (hgroups : ∀ (ω : V → D) (j : V) (d : D), ∀ i ≤ j,
      group (Function.update ω j d) i = group ω i)
    (hload : ∀ (ω : V → D) (j : V), j ∉ marked ω →
      (competitors univ (marked ω) (group ω) j).card ≤ cap)
    (hsel : ∀ ω ∈ exceptional, Fintype.card V ≤ 1024 * (selected ω).card)
    (hmark : ∀ ω ∈ exceptional, 8192 * (marked ω).card ≤ Fintype.card V)
    (hn : ∀ ω ∈ exceptional,
      ¬ HasPrivate univ (selected ω) (fun i => (group ω i, ω i))) :
    exceptional.card * (Fintype.card D) ^ cutoff (Fintype.card V) ≤
      2 ^ Fintype.card V * (Fintype.card (V → D) * cap ^ cutoff (Fintype.card V)) := by
  exact exceptional_bound univ exceptional univ selected marked
    (fun ω i => (group ω i, ω i)) cap (Fintype.card D)
    (uniform_digit_branch marked group cap hmarks hgroups hload)
    (subset_univ _) (fun _ _ => subset_univ _) hsel hmark hn

end Digits

end RangeParity.Repeats
end

/-! ## Envelope -/

section
/-! A finite moment estimate for the large-repeat event. -/
namespace RangeParity.Envelope
open Finset

set_option exponentiation.threshold 16384 in
/-- The threshold pays for the number of summands, the union over subsets,
and the desired power of W. -/
private theorem pay {m W Vn p : ℕ} (hm : m ≤ 2 ^ Vn)
    (hW : 2 ^ 16384 ≤ W) (hp : 8192 * p ≤ Vn) :
    m * 2 ^ Vn * W ^ p ≤ W ^ Repeats.cutoff Vn := by
  let r := Repeats.cutoff Vn
  have hr : Vn ≤ 4096 * r := by clear hW; unfold r Repeats.cutoff; omega
  have hpr : p ≤ r := by clear hW; omega
  have hpow : Vn + Vn ≤ 16384 * (r - p) := by clear hW; omega
  calc
    _ ≤ (2 ^ Vn * 2 ^ Vn) * W ^ p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)
    _ = 2 ^ (Vn + Vn) * W ^ p := by rw [Nat.pow_add]
    _ ≤ 2 ^ (16384 * (r - p)) * W ^ p :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hpow)
    _ = (2 ^ 16384) ^ (r - p) * W ^ p := by rw [Nat.pow_mul 2 16384 (r - p)]
    _ ≤ W ^ (r - p) * W ^ p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hW _)
    _ = W ^ r := by rw [← Nat.pow_add, Nat.sub_add_cancel hpr]

/-- Uniform probability of the large-repeat event, multiplied by m summands
and the target amplification W^p. No independence of the visits is required. -/
theorem bound {Ω : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] {Vn a b m W p : ℕ}
    (bad : Ω → Finset (Fin Vn))
    (hbranch : Repeats.BranchBound univ univ bad a b)
    (hm : m ≤ 2 ^ Vn) (hb : 0 < b) (ha : a * W ≤ b)
    (hW : 2 ^ 16384 ≤ W) (hp : 8192 * p ≤ Vn) :
    (m : ℝ) * ((Fintype.card Ω : ℝ)⁻¹ *
      ↑((univ.filter fun y => Repeats.cutoff Vn ≤ (bad y).card).card)) * (W : ℝ)^p ≤ 1 := by
  let r := Repeats.cutoff Vn
  let C := (univ.filter fun y => r ≤ (bad y).card).card
  let N := Fintype.card Ω
  have hu : C * b^r ≤ 2^Vn * (N * a^r) := by
    have hf := Repeats.adaptive_union_bound univ univ bad a b r hbranch
      (fun _ _ => subset_univ _)
    have he := hf.trans (Nat.mul_le_mul_right _
      (Repeats.choose_le_powerset (univ : Finset (Fin Vn)) r))
    simpa only [Finset.card_univ, Fintype.card_fin] using he
  have hc : m * C * W^p ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hb : 0 < b^r)
    calc
      _ = m * (C * b ^ r) * W ^ p := by rw [Nat.mul_right_comm (m * C), Nat.mul_assoc m C]
      _ ≤ m * (2^Vn * (N * a^r)) * W^p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)
      _ = (m * 2^Vn * W^p) * (N * a^r) := by ac_rfl
      _ ≤ W^r * (N * a^r) := Nat.mul_le_mul_right _ (pay hm hW hp)
      _ = N * (a * W)^r := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ N * b^r := Nat.mul_le_mul_left N (Nat.pow_le_pow_left ha _)
  have hc' : (m : ℝ) * C * (W : ℝ)^p ≤ (N : ℝ) := by exact_mod_cast hc
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change (m : ℝ) * ((N : ℝ)⁻¹ * (C : ℝ)) * (W : ℝ)^p ≤ 1
  calc
    _ = (N : ℝ)⁻¹ * ((m : ℝ) * C * (W : ℝ)^p) := by ac_rfl
    _ ≤ (N : ℝ)⁻¹ * N := mul_le_mul_of_nonneg_left hc' (inv_nonneg.mpr hN.le)
    _ = 1 := inv_mul_cancel₀ hN.ne'

end RangeParity.Envelope
end

/-! ## Moment -/

section
/-!
# Finite butterfly moments and advice

A query batch has type `Q`. Its selected visits have type `I`, for example the
product of selected query indices and layers. The public map `edge` assigns
an edge to each visit. The hidden input is the entire array of edge bits.
-/
noncomputable section
namespace RangeParity.Moment
open Finset
variable {X Y E I Q M : Type*}

def mean [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x, f x

lemma mean_mono [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

lemma mean_comm [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    mean (fun x => mean (f x)) = mean (fun y => mean (fun x => f x y)) := by
  simp only [mean, ← Finset.mul_sum]
  rw [Finset.sum_comm, mul_left_comm]

lemma mean_mul [Fintype X] (a : ℝ) (f : X → ℝ) :
    mean (fun x => a * f x) = a * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_left_comm]

lemma pow_mean [Fintype Q] (f : Q → ℝ) (h : ℕ) :
    mean f ^ h = mean (fun q : Fin h → Q => ∏ j, f (q j)) := by
  have hs := Fintype.prod_sum (κ := fun _ : Fin h => Q) (fun _ q => f q)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hs
  simp only [mean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_pow, inv_pow, hs]

section Signs
variable [Fintype E] [DecidableEq E] [Fintype I]

def sign (b : Bool) : ℝ := if b then -1 else 1

def chi (edge : I → E) (x : E → Bool) : ℝ := ∏ i, sign (x (edge i))

def multiplicity (edge : I → E) (e : E) : ℕ :=
  (Finset.univ.filter fun i => edge i = e).card

lemma chi_by_edge (edge : I → E) (x : E → Bool) :
    chi edge x = ∏ e, sign (x e) ^ multiplicity edge e := by
  simpa only [chi, multiplicity, Finset.prod_const] using
    (Finset.prod_fiberwise' univ edge (fun e => sign (x e))).symm

theorem odd_orthogonality (edge : I → E) (e : E)
    (he : Odd (multiplicity edge e)) : mean (chi edge) = 0 := by
  have hz : (∑ b : Bool, sign b ^ multiplicity edge e) = 0 := by
    simp [Fintype.sum_bool, sign, he.neg_one_pow]
  have hsum : (∑ x, chi edge x) = ∏ a, ∑ b : Bool, sign b ^ multiplicity edge a := by
    simp_rw [chi_by_edge]
    exact (Fintype.prod_sum (κ := fun _ : E => Bool)
      (fun a b => sign b ^ multiplicity edge a)).symm
  rw [mean, hsum, Finset.prod_eq_zero (mem_univ e) hz, mul_zero]

theorem private_orthogonality (edge : I → E) (i : I)
    (hi : ∀ j, edge j = edge i → j = i) : mean (chi edge) = 0 := by
  classical
  have h : (univ.filter fun j => edge j = edge i) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hi j, fun hj => by rw [hj]⟩
  apply odd_orthogonality edge (edge i)
  rw [multiplicity, h, card_singleton]
  exact odd_one

theorem orthogonality (edge : I → E) :
    mean (chi edge) = if ∀ e, Even (multiplicity edge e) then 1 else 0 := by
  split
  · rename_i hev
    have hone : ∀ x, chi edge x = 1 := by
      intro x
      rw [chi_by_edge]
      apply Finset.prod_eq_one
      intro e _
      cases he : x e <;> simp [sign, (hev e).neg_one_pow]
    have hne : (Fintype.card (E → Bool) : ℝ) ≠ 0 := by positivity
    simp [mean, hone, hne]
  · rename_i h
    obtain ⟨e, he⟩ := not_forall.mp h
    exact odd_orthogonality edge e (Nat.not_even_iff_odd.mp he)
end Signs

section Expansion

variable [Fintype E] [DecidableEq E] [Fintype I] [Fintype Q] {h : ℕ}

def visits (edge : Q → I → E) (qs : Fin h → Q) (p : Fin h × I) : E :=
  edge (qs p.1) p.2

def corr (edge : Q → I → E) (g : Q → ℝ) (x : E → Bool) : ℝ :=
  mean (fun q => g q * chi (edge q) x)

theorem moment_expansion (hh : Even h) (edge : Q → I → E) (g : Q → ℝ) :
    mean (fun x => |corr edge g x| ^ h) =
      mean (fun qs : Fin h → Q => (∏ j, g (qs j)) * mean (chi (visits edge qs))) := by
  simp_rw [hh.pow_abs, corr, pow_mean, Finset.prod_mul_distrib]
  rw [mean_comm]
  simp_rw [mean_mul]
  unfold chi
  simp only [Fintype.prod_prod_type, visits]

theorem even_moment (hh : Even h) (edge : Q → I → E) (g : Q → ℝ) :
    mean (fun x => |corr edge g x| ^ h) =
      mean (fun qs : Fin h → Q =>
        if ∀ e, Even (multiplicity (visits edge qs) e) then ∏ j, g (qs j) else 0) := by
  simp only [moment_expansion hh, orthogonality, mul_ite, mul_one, mul_zero]

/-- The graph-specific assumption is `privateEdge`.
No regularity condition is imposed on the hidden labels. -/
theorem moment_le_bad (hh : Even h) (edge : Q → I → E) (g : Q → ℝ)
    (reg : Q → Prop) (bad : (Fin h → Q) → Prop) [DecidablePred bad]
    (hg : ∀ q, |g q| ≤ 1) (hs : ∀ q, g q ≠ 0 → reg q)
    (privateEdge : ∀ qs, (∀ j, reg (qs j)) → ¬ bad qs →
      ∃ i, ∀ j, visits edge qs j = visits edge qs i → j = i) :
    mean (fun x => |corr edge g x| ^ h) ≤
      mean (fun qs => if bad qs then 1 else 0) := by
  rw [moment_expansion hh]
  apply mean_mono
  intro qs
  by_cases hb : bad qs
  · rw [if_pos hb, orthogonality]
    split
    · rw [mul_one]
      apply (le_abs_self _).trans
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hg _)
    · simp
  · rw [if_neg hb]
    by_cases hr : ∀ j, reg (qs j)
    · obtain ⟨i, hi⟩ := privateEdge qs hr hb
      rw [private_orthogonality _ i hi, mul_zero]
    · obtain ⟨j, hj⟩ := not_forall.mp hr
      have hz : g (qs j) = 0 := by
        by_contra hne
        exact hj (hs _ hne)
      rw [Finset.prod_eq_zero (mem_univ j) hz, zero_mul]

end Expansion

section Advice
variable [Fintype X] [Nonempty X] [Fintype M] {h : ℕ} {B : ℝ}

lemma mean_pow_le (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (h : ℕ) :
    mean f ^ h ≤ mean (fun x => f x ^ h) := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have hw : ∑ _ : X, (Fintype.card X : ℝ)⁻¹ = 1 := by simp [hn]
  have hj := (convexOn_pow (𝕜 := ℝ) h).map_sum_le (p := f)
    (fun _ _ => by positivity) hw (fun x _ => hf x)
  simpa only [smul_eq_mul, ← Finset.mul_sum, mean] using hj

/-- Alice may pick any message as a function of the hidden input. -/
theorem advice_bound (f : M → X → ℝ) (choose : X → M)
    (hb : ∀ m, mean (fun x => |f m x| ^ h) ≤ B) :
    mean (fun x => |f (choose x) x|) ^ h ≤ (Fintype.card M : ℝ) * B := by
  apply (mean_pow_le _ (fun _ => abs_nonneg _) h).trans
  calc
    _ ≤ mean (fun x => ∑ m, |f m x| ^ h) := by
      apply mean_mono
      intro x
      exact Finset.single_le_sum (f := fun m => |f m x| ^ h)
        (fun _ _ => by positivity) (mem_univ (choose x))
    _ = ∑ m, mean (fun x => |f m x| ^ h) := by
      simp only [mean, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : M, B := Finset.sum_le_sum fun m _ => hb m
    _ = _ := by simp

end Advice

/-- The same argument bounds the expected pointwise maximum. -/
theorem sup_bound [Fintype X] [Nonempty X] [Fintype M] [Nonempty M]
    {h : ℕ} {B : ℝ} (f : M → X → ℝ)
    (hb : ∀ m, mean (fun x => |f m x| ^ h) ≤ B) :
    mean (fun x => (univ : Finset M).sup' univ_nonempty (fun m => |f m x|)) ^ h ≤
      (Fintype.card M : ℝ) * B := by
  classical
  have hs := fun x => Finset.exists_mem_eq_sup' (s := (univ : Finset M))
    univ_nonempty (fun m => |f m x|)
  choose choose _ he using hs
  simp_rw [he]
  exact advice_bound f choose hb

/-- The advice can depend arbitrarily on the hidden bits. Each candidate
decoder must be fixed before taking the moment over those bits. -/
theorem butterfly_advice [Fintype E] [DecidableEq E] [Fintype I] [Fintype Q]
    [Fintype M] {h : ℕ} (hh : Even h) (edge : Q → I → E) (g : M → Q → ℝ)
    (choose : (E → Bool) → M) (reg : Q → Prop)
    (bad : (Fin h → Q) → Prop) [DecidablePred bad]
    (hg : ∀ m q, |g m q| ≤ 1) (hs : ∀ m q, g m q ≠ 0 → reg q)
    (privateEdge : ∀ qs, (∀ j, reg (qs j)) → ¬ bad qs →
      ∃ i, ∀ j, visits edge qs j = visits edge qs i → j = i) :
    mean (fun x => |corr edge (g (choose x)) x|) ^ h ≤
      (Fintype.card M : ℝ) * mean (fun qs => if bad qs then 1 else 0) :=
  advice_bound (fun m => corr edge (g m)) choose
    (fun m => moment_le_bad hh edge (g m) reg bad (hg m) (hs m) privateEdge)

end RangeParity.Moment
end
end

/-! ## Selector -/

section
/-!
# Random XOR selection and the small-selection cutoff

Use the uniform distribution on subsets of a finite set of indices. The XOR
sign of a selected family is the product of the corresponding signs. Selecting
each index independently with probability one half annihilates the correlation
of any batch containing an error. Deleting selections of size less than one
1024th of the batch changes the average by at most `(506 / 1000)^k`.
This file also gives a positive bound after averaging over a finite weighted
family of batches with the assumed regular all-correct mass.
-/

noncomputable section
namespace RangeParity.Selector

variable {I : Type*}

/-- A uniform subset has weight `2^(-|s|)`. -/
def average (s : Finset I) (f : Finset I → ℝ) : ℝ :=
  (∑ t ∈ s.powerset, f t) / 2 ^ s.card

def sign (b : Bool) : ℝ := if b then -1 else 1

/-- Product of the predicted XOR sign and the true XOR sign. -/
def correlation (pred truth : I → Bool) (t : Finset I) : ℝ :=
  (∏ i ∈ t, sign (pred i)) * (∏ i ∈ t, sign (truth i))

def correct (s : Finset I) (pred truth : I → Bool) : ℝ :=
  if ∀ i ∈ s, pred i = truth i then 1 else 0

private theorem sign_identity (a b : Bool) :
    1 + sign a * sign b = 2 * (if a = b then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> norm_num [sign]

theorem selector_identity (s : Finset I) (pred truth : I → Bool) :
    average s (correlation pred truth) = correct s pred truth := by
  unfold average correlation correct
  simp only [← Finset.prod_mul_distrib]
  rw [← Finset.prod_one_add s]
  simp only [sign_identity, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole]
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem sign_xor (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

theorem sign_fold (xs : List I) (f : I → Bool) :
    sign (xs.foldr (fun i b => f i ^^ b) false) = (xs.map (fun i => sign (f i))).prod := by
  induction xs with
  | nil => simp [sign]
  | cons i xs ih => rw [List.foldr_cons, sign_xor, ih, List.map_cons, List.prod_cons]

def selectedXor (t : Finset I) (f : I → Bool) : Bool :=
  t.toList.foldr (fun i b => f i ^^ b) false

theorem xor_sign (t : Finset I) (f : I → Bool) :
    sign (selectedXor t f) = ∏ i ∈ t, sign (f i) := by
  rw [selectedXor, sign_fold, Finset.prod_map_toList]

theorem selector_xor_identity (s : Finset I) (pred truth : I → Bool) :
    average s (fun t => sign (selectedXor t pred ^^ selectedXor t truth)) =
      correct s pred truth := by
  simp only [sign_xor, xor_sign]
  exact selector_identity s pred truth

theorem correlation_abs (pred truth : I → Bool) (t : Finset I) :
    |correlation pred truth t| = 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [correlation]
  | @insert i t hi ih =>
    unfold correlation at *
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_mul_mul_comm, abs_mul, ih]
    cases h₁ : pred i <;> cases h₂ : truth i <;> norm_num [sign]

/-- The exact event `|t| < |s| / 1024`, without rounded division. -/
def small (s t : Finset I) : Prop := 1024 * t.card < s.card

instance (s t : Finset I) : Decidable (small s t) :=
  inferInstanceAs (Decidable (1024 * t.card < s.card))

def discarded (s : Finset I) : ℝ :=
  average s fun t => if small s t then 1 else 0

def afterCut (s : Finset I) (pred truth : I → Bool) : ℝ :=
  average s fun t => if small s t then 0 else correlation pred truth t

/-- A deletion can lose at most its probability mass in either direction. -/
theorem deletion_error (s : Finset I) (pred truth : I → Bool) :
    |afterCut s pred truth - correct s pred truth| ≤ discarded s := by
  rw [← selector_identity s pred truth]
  unfold afterCut discarded average
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ s.card)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro t _
  by_cases h : small s t <;> simp [h, correlation_abs]

private theorem weight_step : (1024 : ℝ) ≤ (101 / 100 : ℝ) ^ (1024 : Nat) := by
  calc
    (1024 : ℝ) = (2 : ℝ) ^ (10 : Nat) := by norm_num
    _ ≤ ((101 / 100 : ℝ) ^ (100 : Nat)) ^ (10 : Nat) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ (101 / 100 : ℝ) ^ (1024 : Nat) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by decide)

/-- Exponential majorant of the event of a small selection. -/
private theorem small_majorant (s t : Finset I) :
    (if small s t then (1 : ℝ) else 0) ≤
    (101 / 100 : ℝ) ^ s.card * (1 / 1024 : ℝ) ^ t.card := by
  by_cases hs : small s t
  · rw [if_pos hs]
    have bound : (1024 : ℝ) ^ t.card ≤ (101 / 100 : ℝ) ^ s.card := by
      calc
        _ ≤ ((101 / 100 : ℝ) ^ (1024 : Nat)) ^ t.card :=
          pow_le_pow_left₀ (by norm_num) weight_step _
        _ ≤ _ := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt hs)
    rw [div_pow (1 : ℝ) 1024 t.card, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
    exact bound
  · rw [if_neg hs]
    positivity

theorem discarded_bound (s : Finset I) :
    discarded s ≤ (506 / 1000 : ℝ) ^ s.card := by
  unfold discarded average
  calc
    _ ≤ (∑ t ∈ s.powerset,
            (101 / 100 : ℝ) ^ s.card * (1 / 1024 : ℝ) ^ t.card) / 2 ^ s.card :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _ => small_majorant s t))
        (by positivity)
    _ = ((101 / 100 : ℝ) * (1 / 1024 + 1) / 2) ^ s.card := by
      have h := Finset.sum_pow_mul_eq_add_pow (1 / 1024 : ℝ) 1 s
      simp only [one_pow, mul_one] at h
      rw [← Finset.mul_sum, h, div_pow _ (2 : ℝ) s.card, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) _

/-- Integer-power form of the bound by `2^(-0.98 k)`. -/
theorem discarded_power_bound (s : Finset I) :
    (discarded s) ^ (50 : Nat) ≤ (1 / 2 : ℝ) ^ (49 * s.card) := by
  have hd : 0 ≤ discarded s := by
    unfold discarded average
    exact div_nonneg (Finset.sum_nonneg (fun t _ => by split <;> norm_num)) (by positivity)
  calc
    _ ≤ ((506 / 1000 : ℝ) ^ s.card) ^ (50 : Nat) :=
      pow_le_pow_left₀ hd (discarded_bound s) _
    _ ≤ _ := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem small_relative (s : Finset I) (hk : 16 ≤ s.card) :
    discarded s ≤ (58 / 100 : ℝ) ^ s.card / 4 := by
  refine (discarded_bound s).trans ?_
  have h : ((506 / 1000 : ℝ) / (58 / 100)) ^ s.card ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (by norm_num)
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

section Batches

variable {Batch : Type*}

/-- `eligible` includes the regularity test and the requirement that no query
aborted. Neither test is allowed to depend on the selector. -/
def goodMass (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) : ℝ :=
  ∑ b ∈ batches, w b * (if eligible b then correct s (pred b) (truth b) else 0)

def ideal (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) : ℝ :=
  ∑ b ∈ batches, w b * (if eligible b then afterCut s (pred b) (truth b) else 0)

theorem ideal_error (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (hw : ∀ b ∈ batches, 0 ≤ w b) (hn : ∑ b ∈ batches, w b = 1)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) :
    |ideal s batches w eligible pred truth - goodMass s batches w eligible pred truth| ≤
      discarded s := by
  unfold ideal goodMass
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ batches, w b * discarded s := by
      apply Finset.sum_le_sum
      intro b hb
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw b hb)]
      apply mul_le_mul_of_nonneg_left _ (hw b hb)
      cases he : eligible b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, abs_zero]
        exact (abs_nonneg _).trans (deletion_error s (pred b) (truth b))
      | true =>
        simp only [↓reduceIte]
        exact deletion_error s (pred b) (truth b)
    _ = discarded s := by rw [← Finset.sum_mul, hn, one_mul]

/-- If the regular all-correct mass is at least half of `0.58 ^ k`, the
cutoff still leaves a positive correlation of order `2^(-O(k))`. -/
theorem ideal_lower (s : Finset I) (hk : 16 ≤ s.card)
    (batches : Finset Batch) (w : Batch → ℝ)
    (hw : ∀ b ∈ batches, 0 ≤ w b) (hn : ∑ b ∈ batches, w b = 1)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool)
    (hgood : (58 / 100 : ℝ) ^ s.card / 2 ≤ goodMass s batches w eligible pred truth) :
    (58 / 100 : ℝ) ^ s.card / 4 ≤ ideal s batches w eligible pred truth := by
  have hh := (abs_sub_le_iff.mp (ideal_error s batches w hw hn eligible pred truth)).2
  linarith only [hh, hgood, small_relative s hk]

theorem ideal_positive (s : Finset I) (hk : 16 ≤ s.card)
    (batches : Finset Batch) (w : Batch → ℝ)
    (hw : ∀ b ∈ batches, 0 ≤ w b) (hn : ∑ b ∈ batches, w b = 1)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool)
    (hgood : (58 / 100 : ℝ) ^ s.card / 2 ≤ goodMass s batches w eligible pred truth) :
    0 < ideal s batches w eligible pred truth :=
  lt_of_lt_of_le (by positivity) (ideal_lower s hk batches w hw hn eligible pred truth hgood)

def selected (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) (t : Finset I) : ℝ :=
  ∑ b ∈ batches, w b * (if eligible b then
    (if small s t then 0 else correlation (pred b) (truth b) t) else 0)

theorem swap_averages (s : Finset I) (batches : Finset Batch) (w : Batch → ℝ)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool) :
    average s (selected s batches w eligible pred truth) =
      ideal s batches w eligible pred truth := by
  unfold average selected ideal
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  cases he : eligible b with
  | false => simp
  | true =>
    simp only [↓reduceIte, afterCut, average, ← Finset.mul_sum, div_eq_mul_inv, mul_assoc]

/-- The absolute value may be taken after averaging over queries and before
averaging over the public selector. -/
theorem average_abs_lower (s : Finset I) (hk : 16 ≤ s.card)
    (batches : Finset Batch) (w : Batch → ℝ)
    (hw : ∀ b ∈ batches, 0 ≤ w b) (hn : ∑ b ∈ batches, w b = 1)
    (eligible : Batch → Bool) (pred truth : Batch → I → Bool)
    (hgood : (58 / 100 : ℝ) ^ s.card / 2 ≤ goodMass s batches w eligible pred truth) :
    (58 / 100 : ℝ) ^ s.card / 4 ≤
      average s (fun t => |selected s batches w eligible pred truth t|) := by
  refine (ideal_lower s hk batches w hw hn eligible pred truth hgood).trans ?_
  rw [← swap_averages]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun _ _ => le_abs_self _)) (by positivity)

end Batches

end RangeParity.Selector
end
end

/-! ## Batching -/

section
/-!
# From one correct query to a regular all-correct batch

For a fixed row `x`, the good queries form a subset of the query space.
Independent uniform queries conditioned on all succeeding are independent
uniform points in that subset. The proof below uses an explicit equivalence
of finite types and works even if a row has no good queries.

The regularity estimate is a hypothesis *only on the dense rows*. Jensen's
inequality applies to the original uniform law on rows, before the estimator
discards the others.
-/

noncomputable section
namespace RangeParity.Batching
open RangeParity.Moment Finset

variable {X Q : Type*} [Fintype X] [Fintype Q] {k : ℕ}

/-- The conditional query space for one row. -/
abbrev Good (f : Q → Bool) := {q // f q = true}

def density (f : Q → Bool) : ℝ := mean (fun q => if f q then 1 else 0)

def goodBatch (f : Q → Bool) (qs : Fin k → Q) : Prop :=
  ∀ j, f (qs j) = true

instance (f : Q → Bool) (qs : Fin k → Q) : Decidable (goodBatch f qs) :=
  inferInstanceAs (Decidable (∀ j, f (qs j) = true))

def batchMass (f : Q → Bool) (regular : (Fin k → Q) → Bool) : ℝ :=
  mean (fun qs => if goodBatch f qs ∧ regular qs = true then 1 else 0)

def conditionalRegularity (f : Q → Bool) (regular : (Fin k → Q) → Bool) : ℝ :=
  mean (fun qs : Fin k → Good f => if regular (fun j => (qs j).val) then 1 else 0)

theorem density_nonneg (f : Q → Bool) : 0 ≤ density f := by
  unfold density mean
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by split <;> norm_num))

theorem batchMass_nonneg (f : Q → Bool) (regular : (Fin k → Q) → Bool) :
    0 ≤ batchMass f regular := by
  unfold batchMass mean
  exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by split <;> norm_num))

/-- The event of `k` independent successes is the `k`th power of one-query success. -/
theorem all_success (f : Q → Bool) (k : ℕ) :
    mean (fun qs : Fin k → Q => if goodBatch f qs then 1 else 0) = density f ^ k := by
  rw [density, pow_mean]
  simp only [goodBatch, Finset.prod_boole, Finset.mem_univ, forall_const]

/-- Separate the event mass and the uniform conditional law without assuming
that the event has positive probability. -/
theorem mean_on_event {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p]
    (g : A → ℝ) :
    mean (fun a => if p a then g a else 0) =
      mean (fun a => if p a then 1 else 0) * mean (fun a : Subtype p => g a.val) := by
  have hs : (∑ a, if p a then g a else 0) = ∑ a : Subtype p, g a.val := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) g
  unfold mean
  rw [hs, Finset.sum_boole, ← Fintype.card_subtype p]
  by_cases hc : (Fintype.card (Subtype p) : ℝ) = 0
  · have hc' : Fintype.card (Subtype p) = 0 := by exact_mod_cast hc
    haveI : IsEmpty (Subtype p) := Fintype.card_eq_zero_iff.mp hc'
    simp
  · rw [mul_assoc, ← mul_assoc (Fintype.card (Subtype p) : ℝ), mul_inv_cancel₀ hc, one_mul]

def batchEquiv (f : Q → Bool) (k : ℕ) :
    {qs : Fin k → Q // goodBatch f qs} ≃ (Fin k → Good f) where
  toFun qs := fun j => ⟨qs.val j, qs.property j⟩
  invFun qs := ⟨(fun j => (qs j).val), fun j => (qs j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem batch_factor (f : Q → Bool) (regular : (Fin k → Q) → Bool) :
    batchMass f regular = density f ^ k * conditionalRegularity f regular := by
  let p : (Fin k → Q) → Prop := goodBatch f
  let g : (Fin k → Q) → ℝ := fun qs => if regular qs then 1 else 0
  have ha : batchMass f regular = mean (fun qs => if p qs then g qs else 0) := by
    unfold batchMass
    congr 1
    funext qs
    by_cases h : goodBatch f qs <;> simp [p, g, h]
  rw [ha, mean_on_event p g, ← all_success f k]
  congr 1
  unfold conditionalRegularity mean
  rw [Fintype.card_congr (batchEquiv f k)]
  congr 1
  exact Fintype.sum_equiv (batchEquiv f k) _ _ (by intro qs; rfl)

/-- Dense rows keep at least half of the all-success probability. On other
rows the omitted all-success probability is at most the threshold to power k. -/
theorem row_bound (f : Q → Bool) (regular : (Fin k → Q) → Bool)
    {threshold : ℝ} (ht : 0 ≤ threshold) (hd : threshold ≤ density f →
      (1 / 2 : ℝ) ≤ conditionalRegularity f regular) :
    density f ^ k ≤ 2 * batchMass f regular + threshold ^ k := by
  by_cases h : threshold ≤ density f
  · have hn := density_nonneg f
    have hmul := mul_le_mul_of_nonneg_left (hd h) (pow_nonneg hn k)
    rw [batch_factor]
    have hth := pow_nonneg ht k
    linarith
  · have hpow := pow_le_pow_left₀ (density_nonneg f) (le_of_not_ge h) k
    linarith only [hpow, batchMass_nonneg f regular]

theorem power_margin {k : ℕ} (hk : 16 ≤ k) :
    2 * (58 / 100 : ℝ) ^ k + (60 / 100 : ℝ) ^ k ≤ (63 / 100 : ℝ) ^ k := by
  have h₁ : ((58 / 100 : ℝ) / (63 / 100)) ^ k ≤ ((58 / 100 : ℝ) / (63 / 100)) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h₂ : ((60 / 100 : ℝ) / (63 / 100)) ^ k ≤ ((60 / 100 : ℝ) / (63 / 100)) ^ 16 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h : 2 * ((58 / 100 : ℝ) / (63 / 100)) ^ k +
      ((60 / 100 : ℝ) / (63 / 100)) ^ k ≤ 1 := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num)) h₂) ?_
    norm_num
  rw [div_pow _ (63 / 100 : ℝ) k, div_pow _ (63 / 100 : ℝ) k,
      ← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity), one_mul] at h
  exact h

/-- All row averages are uniform, including the outer average over the row.
The regularity bound is under independent uniform sampling from the successful
queries of a *single* row. -/
theorem batch_lower [Nonempty X] {k : ℕ} (hk : 16 ≤ k)
    (success : X → Q → Bool) (regular : (Fin k → Q) → Bool)
    (hs : (63 / 100 : ℝ) ≤ mean (fun x => density (success x)))
    (hr : ∀ x, (60 / 100 : ℝ) ≤ density (success x) →
      (1 / 2 : ℝ) ≤ conditionalRegularity (success x) regular) :
    (58 / 100 : ℝ) ^ k ≤ mean (fun x => batchMass (success x) regular) := by
  have hs' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 63 / 100) hs k
  have hj := mean_pow_le (fun x => density (success x))
    (fun x => density_nonneg (success x)) k
  have hb := mean_mono (fun x => row_bound (success x) regular (by norm_num : (0 : ℝ) ≤ 60 / 100) (hr x))
  have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
  have he : mean (fun x => 2 * batchMass (success x) regular + (60 / 100 : ℝ) ^ k) =
      2 * mean (fun x => batchMass (success x) regular) + (60 / 100 : ℝ) ^ k := by
    simp only [mean, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ,
      nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    ring
  rw [he] at hb
  linarith only [power_margin hk, hs'.trans (hj.trans hb)]

section SelectorBridge

/-- Uniform weight for the joint row and query experiment. -/
def weight {A : Type*} [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

theorem weight_sum {A : Type*} [Fintype A] [Nonempty A] : ∑ x : A, weight x = 1 := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [weight, hc]

theorem joint_mean {A : Type*} [Fintype A] (f : X × A → ℝ) :
    mean f = mean (fun x => mean (fun a => f (x, a))) := by
  simp only [mean, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← Finset.mul_sum, mul_inv, mul_assoc]

variable (success : X → Q → Bool) (regular : (Fin k → Q) → Bool)
    (eligible : X × (Fin k → Q) → Bool)
    (pred truth : X × (Fin k → Q) → Fin k → Bool)

/-- The batch may abort. On a regular batch in which each individual query
succeeds, the batch must be eligible and all its output bits must be correct. -/
def Faithful : Prop :=
  ∀ x qs, goodBatch (success x) qs → regular qs = true →
    eligible (x, qs) = true ∧ ∀ j, pred (x, qs) j = truth (x, qs) j

theorem goodMass_lower (hf : Faithful success regular eligible pred truth) :
    mean (fun x => batchMass (success x) regular) ≤
      Selector.goodMass univ univ weight eligible pred truth := by
  let z : X × (Fin k → Q) → ℝ := fun b =>
    if eligible b then Selector.correct univ (pred b) (truth b) else 0
  have he : Selector.goodMass univ univ weight eligible pred truth = mean z := by
    simp only [Selector.goodMass, weight, z, mean, ← Finset.mul_sum]
  rw [he, joint_mean]
  apply mean_mono
  intro x
  apply mean_mono
  intro qs
  by_cases h : goodBatch (success x) qs ∧ regular qs = true
  · obtain ⟨ha, hb⟩ := hf x qs h.1 h.2
    simp [h, h.1, h.2, z, ha, Selector.correct, hb]
  · rw [if_neg h]
    unfold z Selector.correct
    split
    · split <;> norm_num
    · exact le_rfl

/-- Combined Jensen, independent sampling, regularity and selector bound.
Averaging takes place over all rows as well as all query tuples. -/
theorem selector_lower [Nonempty X] [Nonempty Q] (hk : 16 ≤ k)
    (hs : (63 / 100 : ℝ) ≤ mean (fun x => density (success x)))
    (hr : ∀ x, (60 / 100 : ℝ) ≤ density (success x) →
      (1 / 2 : ℝ) ≤ conditionalRegularity (success x) regular)
    (hf : Faithful success regular eligible pred truth) :
    3 * (58 / 100 : ℝ) ^ k / 4 ≤
      Selector.ideal univ univ weight eligible pred truth := by
  have hgood := (batch_lower hk success regular hs hr).trans
    (goodMass_lower success regular eligible pred truth hf)
  have hw : ∀ b ∈ (univ : Finset (X × (Fin k → Q))), 0 ≤ weight b := by
    intros
    unfold weight
    positivity
  have he := (abs_sub_le_iff.mp
    (Selector.ideal_error univ univ weight hw weight_sum eligible pred truth)).2
  have hcut := Selector.small_relative (univ : Finset (Fin k)) (by simpa using hk)
  simp only [Finset.card_univ, Fintype.card_fin] at hcut
  linarith only [hgood, he, hcut]

/-- A fixed row's expected signed agreement at one fixed selector. -/
def rowCorrelation (s : Finset (Fin k)) (x : X) : ℝ :=
  mean (fun qs : Fin k → Q =>
    if eligible (x, qs) then
      (if Selector.small univ s then 0 else Selector.correlation (pred (x, qs)) (truth (x, qs)) s)
    else 0)

theorem selected_mean (s : Finset (Fin k)) :
    Selector.selected univ univ weight eligible pred truth s =
      mean (rowCorrelation eligible pred truth s) := by
  unfold rowCorrelation
  let f : X × (Fin k → Q) → ℝ := fun b =>
    if eligible b then
      (if Selector.small univ s then 0 else Selector.correlation (pred b) (truth b) s)
    else 0
  refine Eq.trans (b := mean f) ?_ (joint_mean f)
  simp only [Selector.selected, weight, mean, f, ← Finset.mul_sum]

/-- The outer expectations over the fair selector and the hidden row may
take an absolute value after the query-batch average. -/
theorem selector_abs_lower [Nonempty X] [Nonempty Q] (hk : 16 ≤ k)
    (hs : (63 / 100 : ℝ) ≤ mean (fun x => density (success x)))
    (hr : ∀ x, (60 / 100 : ℝ) ≤ density (success x) →
      (1 / 2 : ℝ) ≤ conditionalRegularity (success x) regular)
    (hf : Faithful success regular eligible pred truth) :
    3 * (58 / 100 : ℝ) ^ k / 4 ≤
      Selector.average univ (fun s => mean (fun x => |rowCorrelation eligible pred truth s x|)) := by
  refine (selector_lower success regular eligible pred truth hk hs hr hf).trans ?_
  rw [← Selector.swap_averages]
  unfold Selector.average
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro s _
  rw [selected_mean]
  exact mean_mono (fun _ => le_abs_self _)

end SelectorBridge
end RangeParity.Batching
end
end

/-! ## Load -/

section
/-!
# Load test for independent queries

The input type may itself be a subset of the queries. We assume every
vertex in a fixed layer has mass at most 2/k under the uniform law on
that type. There is no independence assumption between layers.
-/

noncomputable section
namespace RangeParity.Load
open Finset RangeParity.Moment

variable {Q V : Type*} [DecidableEq V] {k d : ℕ}

/-- All batch indices with the same vertex as index i. -/
def peers (v : Q → V) (x : Fin k → Q) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => v (x j) = v (x i)

def marked (v : Fin d → Q → V) (x : Fin k → Q) : Finset (Fin d × Fin k) :=
  univ.filter fun t => 32768 < (peers (v t.1) x t.2).card

def regular (v : Fin d → Q → V) (x : Fin k → Q) : Bool :=
  decide (8192 * (marked v x).card ≤ d * k)

theorem load_of_unmarked (v : Fin d → Q → V) (x : Fin k → Q) (t : Fin d × Fin k)
    (ht : t ∉ marked v x) : (peers (v t.1) x t.2).card ≤ 32768 := by
  exact le_of_not_gt fun h => ht (mem_filter.mpr ⟨mem_univ _, h⟩)

variable [Fintype Q]

/-- A cardinality form of the 2/k fiber bound, avoiding division. -/
def Small (k : ℕ) (v : Q → V) : Prop :=
  ∀ a, k * (univ.filter fun q => v q = a).card ≤ 2 * Fintype.card Q

def collision (v : Q → V) (x : Fin k → Q) (i j : Fin k) : ℕ :=
  if j ≠ i ∧ v (x j) = v (x i) then 1 else 0

/-- Swap a coordinate with a fresh query. The counted pair must have
different indices, otherwise the collision indicator is zero. -/
theorem pair_bound [Nonempty Q] (v : Q → V) (h : Small k v) (i j : Fin k) :
    k * (∑ x : Fin k → Q, collision v x i j) ≤ 2 * Fintype.card (Fin k → Q) := by
  by_cases hji : j = i
  · simp [collision, hji]
  let swap := fun z : (Fin k → Q) × Q => (Function.update z.1 j z.2, z.1 j)
  have hi : Function.Involutive swap := by
    rintro ⟨x, q⟩
    simp [swap, Function.update_idem, Function.update_eq_self]
  have he := Fintype.sum_equiv (Function.Involutive.toPerm swap hi)
    (fun z => collision v z.1 i j)
    (fun z => if v z.2 = v (z.1 i) then (1 : ℕ) else 0)
    (by
      rintro ⟨x, q⟩
      change collision v x i j =
        if v (x j) = v (Function.update x j q i) then 1 else 0
      simp [collision, hji, Function.update_of_ne (Ne.symm hji)])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [sum_const, card_univ, smul_eq_mul,
    ← mul_sum, sum_boole, Nat.cast_id] at he
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := Q))
  rw [mul_left_comm, he, mul_sum]
  calc
    _ ≤ ∑ _x : Fin k → Q, 2 * Fintype.card Q := sum_le_sum (fun x _ => h (v (x i)))
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]; ring

omit [Fintype Q] in
theorem visit_cost (v : Q → V) (x : Fin k → Q) (i : Fin k) :
    32768 * (if 32768 < (peers v x i).card then 1 else 0) ≤
      ∑ j, collision v x i j := by
  have he : (univ.filter fun j => j ≠ i ∧ v (x j) = v (x i)) = (peers v x i).erase i := by
    ext j
    simp [peers]
  have hm : i ∈ peers v x i := by simp [peers]
  unfold collision
  rw [sum_boole, he, Nat.cast_id]
  have hcard := card_erase_add_one hm
  split <;> omega

theorem visit_bound [Nonempty Q] (v : Q → V) (h : Small k v) (i : Fin k) :
    32768 * (∑ x : Fin k → Q, if 32768 < (peers v x i).card then 1 else 0) ≤
      2 * Fintype.card (Fin k → Q) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt i.isLt)
  calc
    _ ≤ k * ∑ x : Fin k → Q, ∑ j, collision v x i j := by
      apply Nat.mul_le_mul_left
      rw [mul_sum]
      exact sum_le_sum (fun x _ => visit_cost v x i)
    _ = ∑ j, k * ∑ x : Fin k → Q, collision v x i j := by rw [sum_comm, mul_sum]
    _ ≤ ∑ _j : Fin k, 2 * Fintype.card (Fin k → Q) :=
      sum_le_sum (fun j _ => pair_bound v h i j)
    _ = _ := by simp

theorem total_bound [Nonempty Q] (v : Fin d → Q → V) (h : ∀ l, Small k (v l)) :
    32768 * (∑ x : Fin k → Q, (marked v x).card) ≤
      (d * k) * (2 * Fintype.card (Fin k → Q)) := by
  have he (x : Fin k → Q) : (marked v x).card =
      ∑ t : Fin d × Fin k, if 32768 < (peers (v t.1) x t.2).card then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    rfl
  simp_rw [he]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ _t : Fin d × Fin k, 2 * Fintype.card (Fin k → Q) :=
      sum_le_sum (fun t _ => visit_bound _ (h t.1) t.2)
    _ = _ := by simp

theorem regular_count [Nonempty Q] (v : Fin d → Q → V) (h : ∀ l, Small k (v l)) :
    Fintype.card (Fin k → Q) ≤
      2 * (univ.filter fun x : Fin k → Q => regular v x = true).card := by
  by_cases hdk : d * k = 0
  · have hz (x : Fin k → Q) : regular v x = true := by
      have hb : (marked v x).card ≤ d * k := by
        simpa only [card_univ, Fintype.card_prod, Fintype.card_fin] using
          (card_le_univ (marked v x))
      rw [hdk] at hb
      simp [regular, Nat.eq_zero_of_le_zero hb]
    simp [hz]
    omega
  have hc := total_bound v h
  have hx (x : Fin k → Q) :
      d * k ≤ d * k * (if regular v x then 1 else 0) + 8192 * (marked v x).card := by
    unfold regular
    simp only [decide_eq_true_eq]
    split <;> omega
  have hs := sum_le_sum (s := univ) (fun x _ => hx x)
  rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum,
    ← mul_sum, sum_boole, Nat.cast_id] at hs
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hdk)
  rw [mul_comm (Fintype.card _) (d*k)] at hs
  rw [mul_left_comm (d*k) 2] at hc ⊢
  omega

theorem regular_mean [Nonempty Q] (v : Fin d → Q → V) (h : ∀ l, Small k (v l)) :
    (1 / 2 : ℝ) ≤ mean (fun x : Fin k → Q => if regular v x then 1 else 0) := by
  have hc : (0 : ℝ) < Fintype.card (Fin k → Q) := by positivity
  rw [mean, sum_boole, le_inv_mul_iff₀ hc]
  have hh : (Fintype.card (Fin k → Q) : ℝ) ≤
      2 * ((univ.filter fun x : Fin k → Q => regular v x = true).card : ℝ) := by
    exact_mod_cast regular_count v h
  linarith

open RangeParity.Batching

/-- The unconditioned fiber bound passes to the successful queries, with
at most a factor of two loss at density at least one half. -/
theorem small_on_good [Nonempty Q] (v : Q → V) (f : Q → Bool)
    (hv : ∀ a, k * (univ.filter fun q => v q = a).card ≤ Fintype.card Q)
    (hf : (1 / 2 : ℝ) ≤ density f) :
    Small k (fun q : Good f => v q.val) := by
  have hc : (0 : ℝ) < Fintype.card Q := by positivity
  rw [density, mean, sum_boole, ← Fintype.card_subtype, le_inv_mul_iff₀ hc] at hf
  have hh : Fintype.card Q ≤ 2 * Fintype.card (Good f) := by
    have hr : (Fintype.card Q : ℝ) ≤ 2 * Fintype.card (Good f) := by
      unfold Good
      linarith
    exact_mod_cast hr
  intro a
  refine le_trans (Nat.mul_le_mul_left k ?_) ((hv a).trans hh)
  apply card_le_card_of_injOn (fun q : Good f => q.val)
  · intro q hq
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h

/-- The regularity input of the batch theorem follows from the layer fibers. -/
theorem conditional [Nonempty Q] (v : Fin d → Q → V) (f : Q → Bool)
    (hv : ∀ l a, k * (univ.filter fun q => v l q = a).card ≤ Fintype.card Q)
    (hf : (1 / 2 : ℝ) ≤ density f) :
    (1 / 2 : ℝ) ≤ conditionalRegularity (k := k) f (regular v) := by
  have hc : (0 : ℝ) < Fintype.card Q := by positivity
  have hf' := hf
  rw [density, mean, sum_boole, ← Fintype.card_subtype, le_inv_mul_iff₀ hc] at hf'
  haveI : Nonempty (Good f) := by
    apply Fintype.card_pos_iff.mp
    have hr : (0 : ℝ) < Fintype.card (Good f) := by
      unfold Good
      linarith
    exact_mod_cast hr
  exact regular_mean (k := k) (fun l (q : Good f) => v l q.val)
    (fun l => small_on_good (v l) f (hv l) hf)

/-- Instantiation of the average all-correct regular batch bound.
Only the single-query success probability and the original vertex fiber
bounds are required. -/
theorem batch_lower_of_fibers {X : Type*} [Fintype X] [Nonempty X] [Nonempty Q]
    (hk : 16 ≤ k) (success : X → Q → Bool) (v : Fin d → Q → V)
    (hs : (63 / 100 : ℝ) ≤ mean (fun x => density (success x)))
    (hv : ∀ l a, k * (univ.filter fun q => v l q = a).card ≤ Fintype.card Q) :
    (58 / 100 : ℝ) ^ k ≤
      mean (fun x => batchMass (k := k) (success x) (regular v)) := by
  exact batch_lower hk success (regular v) hs
    (fun x hx => conditional v (success x) hv (le_trans (by norm_num) hx))

end RangeParity.Load
end
end

/-! ## Separation -/

section
/-! Numeric separation between a signed decoder and the moment. -/

noncomputable section
namespace RangeParity.Separation

/-- Pay the cost of all candidate messages before taking the root. -/
theorem incompatible {c W B : ℝ} {A k r m g : ℕ}
    (hW : 1 < W) (hk : 0 < k) (hr : 0 < r)
    (hc : 0 ≤ c)
    (signal : 1 ≤ c * W ^ (k * A))
    (moment : c ^ r ≤ m * B)
    (envelope : (m:ℝ) * B * W ^ (k * g * r) ≤ 1)
    (gap : A < g) : False := by
  have hc' : 0 < c := by
    by_contra! h
    have h0 := le_antisymm h hc
    rw [h0, zero_mul] at signal
    norm_num at signal
  have hw : 0 < W := by linarith
  have hcmp : W ^ (k * A * r) < W ^ (k * g * r) :=
    pow_lt_pow_right₀ hW (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left gap hk) hr)
  have hx : 1 ≤ c ^ r * W ^ (k * A * r) := by
    rw [pow_mul W (k * A), ← mul_pow]
    simpa using pow_le_pow_left₀ (zero_le_one' ℝ) signal r
  exact (lt_irrefl (1:ℝ)) (calc
    (1:ℝ) ≤ c ^ r * W ^ (k * A * r) := hx
    _ < c ^ r * W ^ (k * g * r) := mul_lt_mul_of_pos_left hcmp (pow_pos hc' _)
    _ ≤ m * B * W ^ (k * g * r) := mul_le_mul_of_nonneg_right moment (by positivity)
    _ ≤ 1 := envelope)

/-- The replay amplitude costs C v³ per query. The moment allows g. -/
theorem gap {v D R C g : ℕ}
    (hR : 0 < R) (hv : 0 < v)
    (hsmall : 4 * R * (C + 1) * v ^ 3 ≤ D)
    (hlarge : D ≤ R * g) :
    C * v^3 + 1 < g := by
  have hh : 1 ≤ v ^ 3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hv.ne')
  have hn : 0 ≤ (C:ℕ) * v^3 := Nat.zero_le _
  have h1 : C * v^3 + 1 < 4 * (C+1) * v^3 := by nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a := R)
  calc
    R * (C * v^3 + 1) < R * (4 * (C+1) * v^3) := Nat.mul_lt_mul_of_pos_left h1 hR
    _ = 4 * R * (C+1) * v^3 := by ring
    _ ≤ D := hsmall
    _ ≤ R * g := hlarge

end RangeParity.Separation
end
end

/-! ## Static -/

section
/-!
# One fixed public tape and selector

There are q+1 batches and e independent hidden bits. Each batch selects n
visits. V counts all chronological visits in the full r-tuple. The map site
connects selected visits in the Fourier expansion to the full exposure.
The counting hypothesis applies to the original space before any load test.
-/
noncomputable section
namespace RangeParity
open Finset

structure Exposure (k D R : ℕ) where
  W : ℕ
  large : 2^16384 ≤ W
  wide : 4 ≤ W
  r : ℕ
  positive : 0 < r
  even : Even r
  g : ℕ
  scale : D ≤ R * g
  V : ℕ
  size : 8192 * (k * g * r) ≤ V
  e : ℕ
  q : ℕ
  n : ℕ
  m : ℕ
  advice : m ≤ 2^V
  edge : Fin (q+1) → Fin n → Fin e
  code : (Fin e → Bool) → Fin m
  decoder : Fin m → Fin (q+1) → ℝ
  bounded : ∀ msg y, |decoder msg y| ≤ 1
  regular : Fin (q+1) → Prop
  support : ∀ msg y, decoder msg y ≠ 0 → regular y
  full : (Fin r → Fin (q+1)) → Fin V → Fin e
  site : (Fin r × Fin n) ↪ Fin V
  consistent : ∀ ys j, full ys (site j) = Moment.visits edge ys j
  selected : V ≤ 1024 * (univ.image site).card
  marks : (Fin r → Fin (q+1)) → Finset (Fin V)
  light : ∀ ys, (∀ j, regular (ys j)) → 8192 * (marks ys).card ≤ V
  a : ℕ
  b : ℕ
  denom : 0 < b
  rare : a * W ≤ b
  branch : Repeats.BranchBound univ univ
    (fun ys => Repeats.repeats univ (marks ys) (full ys)) a b

namespace Exposure
variable {k D R : ℕ} (z : Exposure k D R)

def rep (ys : Fin z.r → Fin (z.q+1)) :=
  Repeats.repeats univ (z.marks ys) (z.full ys)

def c := Moment.mean fun x => |Moment.corr z.edge (z.decoder (z.code x)) x|

theorem nonneg : 0 ≤ z.c := by
  unfold c Moment.mean
  positivity

theorem private_visit (ys : Fin z.r → Fin (z.q+1))
    (hr : ∀ j, z.regular (ys j)) (hf : ¬ Repeats.cutoff z.V ≤ (z.rep ys).card) :
    ∃ i, ∀ j, Moment.visits z.edge ys j = Moment.visits z.edge ys i → j = i := by
  have hn : (univ : Finset (Fin z.V)).card = z.V := by simp
  have hrep : 4096 * (z.rep ys).card < z.V := by
    unfold Repeats.cutoff at hf
    omega
  obtain ⟨a, ha, hp⟩ := Repeats.private_of_regular univ (univ.image z.site)
    (z.marks ys) (z.full ys) (subset_univ _) (hn.le.trans z.selected)
    ((z.light ys hr).trans hn.ge) (hrep.trans_eq hn.symm)
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  refine ⟨i, fun j he => z.site.injective (hp _ (mem_univ _) ?_)⟩
  rw [z.consistent, z.consistent, he]

def prob := Moment.mean fun ys =>
  if Repeats.cutoff z.V ≤ (z.rep ys).card then (1:ℝ) else 0

theorem moment : z.c ^ z.r ≤ (z.m:ℝ) * z.prob := by
  have h := Moment.butterfly_advice z.even z.edge z.decoder z.code z.regular
    (fun ys => Repeats.cutoff z.V ≤ (z.rep ys).card) z.bounded z.support z.private_visit
  rw [Fintype.card_fin] at h
  exact h

theorem envelope : (z.m:ℝ) * z.prob * (z.W:ℝ)^(k*z.g*z.r) ≤ 1 := by
  have h := Envelope.bound z.rep z.branch z.advice z.denom z.rare z.large z.size
  unfold prob Moment.mean
  simpa only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] using h

theorem small {C v : ℕ} (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) :
    z.c * (z.W:ℝ)^(k*(C*v^3+1)) < 1 := by
  have hW : (1:ℝ) < z.W := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < (4:ℕ)) z.wide)
  by_contra! hs
  exact Separation.incompatible hW hk z.positive z.nonneg hs z.moment z.envelope
    (Separation.gap hR hv budget z.scale)

end Exposure
end RangeParity
end
end

/-! ## Presentation -/

section
/-!
# Removing the public coins

A finite public-coin simulation can be checked one batch and one row at a
time. Its random tape and row are reindexed as public data and uniform hidden
bits. No conditioning on good executions is permitted in this reindexing.
-/
noncomputable section
namespace RangeParity
open Finset Moment

namespace Moment
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem mean_equiv (e : X ≃ Y) (f : Y → ℝ) :
    mean (fun x => f (e x)) = mean f := by
  rw [mean, mean, Fintype.card_congr e, Equiv.sum_comp]

theorem mean_const [Nonempty X] (c : ℝ) : mean (fun _ : X => c) = c := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [mean, ← mul_assoc, h]

theorem mean_add (f g : X → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, sum_add_distrib, mul_add]

theorem mean_le_const [Nonempty X] {c : ℝ} {f : X → ℝ} (h : ∀ x, f x ≤ c) :
    mean f ≤ c := (mean_mono h).trans_eq (mean_const _)

end Moment

namespace Exposure
variable {k D R : ℕ} (z : Exposure k D R)

/-- Signed normalized decoder, multiplied by the true XOR sign. -/
def signed (A : ℕ) (x : Fin z.e → Bool) (y : Fin (z.q+1)) :=
  (z.W:ℝ)^(k*A) * (z.decoder (z.code x) y * chi (z.edge y) x)

theorem signed_bound {C v : ℕ} (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) :
    mean (fun x => mean (z.signed (C*v^3) x)) ≤ (58/100:ℝ)^k/2 := by
  have hW : (4:ℝ) ≤ z.W := by exact_mod_cast z.wide
  have hw : 0 < (z.W:ℝ) := by linarith
  have hc : mean (fun x => mean (z.signed (C*v^3) x)) ≤ (z.W:ℝ)^(k*(C*v^3))*z.c := by
    unfold signed
    simp only [mean_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mean_mono (fun _ => le_abs_self _)
  apply hc.trans
  apply le_of_mul_le_mul_right _ (pow_pos hw k)
  calc
    _ = z.c * (z.W:ℝ)^(k*(C*v^3+1)) := by rw [Nat.mul_add, Nat.mul_one, pow_add]; ring
    _ ≤ 1 := (z.small hk hR hv budget).le
    _ ≤ (58/100:ℝ)^k / 2 * (z.W:ℝ)^k := by
      have h : (2:ℝ) ≤ (58 / 100 * z.W : ℝ)^k :=
        (show (2:ℝ) ≤ 58 / 100 * (z.W:ℝ) by linarith).trans
          (le_self_pow₀ (by linarith : (1:ℝ) ≤ 58/100 * (z.W:ℝ)) hk.ne')
      rw [mul_pow] at h
      linarith

end Exposure

/-- A uniform tape Z is sampled independently of the row X and query Q.
For a fixed public input the function code is chosen before the batch is
seen. The frame and both equivalences may depend on that public input. -/
structure Presentation (X Q : Type) (k D R : ℕ) where
  tapes : ℕ
  publicSize : ℕ
  bits : ℕ
  split : (X × Fin (tapes+1)) ≃ (Fin (publicSize+1) × (Fin bits → Bool))
  frame : Fin (publicSize+1) → Exposure k D R
  labels : ∀ a, (Fin bits → Bool) ≃ (Fin (frame a).e → Bool)
  queries : ∀ a, Q ≃ Fin ((frame a).q + 1)

namespace Presentation
variable {X Q : Type} [Fintype X] [Fintype Q] {k D R : ℕ} (z : Presentation X Q k D R)

def output (A : ℕ) (u : Fin (z.publicSize+1) × (Fin z.bits → Bool)) (q : Q) :=
  (z.frame u.1).signed A (z.labels u.1 u.2) (z.queries u.1 q)

def estimate (A : ℕ) (x : X) (q : Q) :=
  mean (fun t => z.output A (z.split (x,t)) q)

theorem upper {C v : ℕ} (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) :
    mean (fun x => mean (z.estimate (C*v^3) x)) ≤ (58/100:ℝ)^k/2 := by
  have hs : ∀ x, mean (z.estimate (C*v^3) x) =
      mean (fun t => mean (z.output (C*v^3) (z.split (x,t)))) := by
    intro x
    exact mean_comm (fun q t => z.output (C*v^3) (z.split (x,t)) q)
  simp_rw [hs]
  have he := mean_equiv z.split (fun u => mean (z.output (C*v^3) u))
  rw [Batching.joint_mean, Batching.joint_mean (fun u => mean (z.output (C*v^3) u))] at he
  rw [he]
  apply mean_le_const
  intro a
  have hq : ∀ x, mean (z.output (C*v^3) (a,x)) =
      mean ((z.frame a).signed (C*v^3) (z.labels a x)) :=
    fun x => mean_equiv (z.queries a) _
  simp_rw [hq]
  exact (mean_equiv (z.labels a) (fun x => mean ((z.frame a).signed (C*v^3) x))).le.trans
    ((z.frame a).signed_bound hk hR hv budget)

theorem compare [Nonempty X] [Nonempty Q] {C v : ℕ}
    (hk : 0 < k) (hR : 0 < R) (hv : 0 < v) (budget : 4*R*(C+1)*v^3 ≤ D)
    (f : X → Q → ℝ) (h : ∀ x q, |z.estimate (C*v^3) x q - f x q| ≤ (58/100:ℝ)^k/8) :
    mean (fun x => mean (f x)) ≤ 5*(58/100:ℝ)^k/8 := by
  let ε := (58/100:ℝ)^k/8
  have hn : ∀ x, mean (f x) ≤ mean (z.estimate (C*v^3) x) + ε := by
    intro x
    rw [← mean_const (X := Q) ε, ← mean_add]
    apply mean_mono
    intro q
    exact (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h x q)).2)
  have hl := mean_mono hn
  rw [mean_add, mean_const] at hl
  unfold ε at hl
  linarith only [hl, z.upper hk hR hv budget]

end Presentation
end RangeParity
end
end

/-! ## Experiment -/

section
/-!
# Comparing the two simulations at one epoch

The first experiment may abort separately on each query. The second one
sees a selector and a tuple, and its real output has a pointwise error
budget. Only the first experiment defines the successful query sets.
-/

noncomputable section
namespace RangeParity
open Finset Moment Batching

structure Experiment (k : ℕ) where
  rows : ℕ
  queries : ℕ
  depth : ℕ
  vertices : ℕ
  vertex : Fin depth → Fin (queries+1) → Fin vertices
  fibers : ∀ l a, k * (univ.filter fun q => vertex l q = a).card ≤
    Fintype.card (Fin (queries+1))
  returns : Fin (rows+1) → Fin (queries+1) → Bool
  guess : Fin (rows+1) → Fin (queries+1) → Bool
  target : Fin (rows+1) → Fin (queries+1) → Bool

namespace Experiment
variable {k : ℕ} (z : Experiment k)

abbrev X := Fin (z.rows+1)
abbrev Q := Fin (z.queries+1)
abbrev Batch := Fin k → z.Q

def success (x : z.X) (q : z.Q) := z.returns x q && (z.guess x q == z.target x q)

def rate := mean fun x => density (z.success x)

def eligible (b : z.X × z.Batch) : Bool :=
  Load.regular z.vertex b.2 && decide (∀ j, z.returns b.1 (b.2 j) = true)

def pred (b : z.X × z.Batch) (i : Fin k) := z.guess b.1 (b.2 i)
def truth (b : z.X × z.Batch) (i : Fin k) := z.target b.1 (b.2 i)

theorem faithful : Faithful z.success (Load.regular z.vertex) z.eligible z.pred z.truth := by
  intro x qs good reg
  have h : ∀ i, z.returns x (qs i) = true ∧ z.guess x (qs i) = z.target x (qs i) := by
    intro i
    simpa [success] using good i
  exact ⟨by simp [eligible, reg, fun i => (h i).1], fun i => (h i).2⟩

def ideal (s : Finset (Fin k)) (x : z.X) (qs : z.Batch) : ℝ :=
  if z.eligible (x,qs) then
    (if Selector.small univ s then 0 else
      Selector.correlation (z.pred (x,qs)) (z.truth (x,qs)) s)
  else 0

def score (s : Finset (Fin k)) := mean fun x => mean (z.ideal s x)

/-- The only approximation required of a presentation is on each fixed
row and fixed tuple. There is no absolute value inside the tape average. -/
def Represented (D R C v : ℕ) : Prop :=
  ∀ s : Finset (Fin k), ¬ Selector.small univ s →
    ∃ p : Presentation z.X z.Batch k D R, ∀ x qs,
      |p.estimate (C*v^3) x qs - z.ideal s x qs| ≤ (58/100:ℝ)^k/8

theorem lower (hk : 16 ≤ k) (hs : (63/100:ℝ) ≤ z.rate) :
    3 * (58/100:ℝ)^k / 4 ≤ Selector.average univ z.score := by
  have h := selector_lower z.success (Load.regular z.vertex) z.eligible z.pred z.truth
    hk hs (fun x hx => Load.conditional z.vertex (z.success x) z.fibers
      (le_trans (by norm_num) hx)) z.faithful
  rw [← Selector.swap_averages] at h
  have he : Selector.selected univ univ weight z.eligible z.pred z.truth = z.score := by
    funext s
    exact selected_mean _ _ _ _
  rw [he] at h
  exact h

theorem upper {D R C v : ℕ} (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) (hp : z.Represented D R C v) :
    Selector.average univ z.score ≤ 5 * (58/100:ℝ)^k / 8 := by
  have hu : ∀ s, z.score s ≤ 5 * (58/100:ℝ)^k / 8 := by
    intro s
    by_cases small : Selector.small univ s
    · have hzero : z.score s = 0 := by simp [score, ideal, small, mean]
      rw [hzero]
      positivity
    obtain ⟨p, h⟩ := hp s small
    exact p.compare hk hR hv budget (z.ideal s) h
  rw [Selector.average, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum (fun i _ => hu i)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

theorem rate_lt {D R C v : ℕ} (hk : 16 ≤ k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D) (hp : z.Represented D R C v) :
    z.rate < 63/100 := by
  by_contra! h
  have hpos : 0 < (58/100:ℝ)^k := by positivity
  linarith only [hpos, z.lower hk h, z.upper (by omega) hR hv budget hp]

end Experiment
end RangeParity
end
end

/-! ## FirstMask -/

section
/-!
# Preservation under the first independent mask

The source law first draws a finite history, then a query and an independent
mask. A row of the target experiment can depend on the history and the mask,
but the row map receives no query. The two scalar identities specify the
masses in these coordinates. The error estimates are derived from replay.
-/

noncomputable section
namespace RangeParity.FirstMask
open Finset

variable {A Q : Type} [DecidableEq A]

theorem expect_add (p : ℝ) (xs : List A) (f g : Finset A → ℝ) :
    Mask.expect p xs (fun R => f R + g R) = Mask.expect p xs f + Mask.expect p xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons a ys ih =>
    rw [Mask.expect, Mask.expect, Mask.expect,
      ih (fun R => f (insert a R)) (fun R => g (insert a R)), ih f g]
    ring

/-- The test need only hold on sets actually supported by the sample. -/
theorem expect_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (xs : List A)
    (f g : Finset A → ℝ) (h : ∀ R, R ⊆ xs.toFinset → f R ≤ g R) :
    Mask.expect p xs f ≤ Mask.expect p xs g := by
  let f' := fun R => if R ⊆ xs.toFinset then f R else g R
  have he : Mask.expect p xs f = Mask.expect p xs f' := by
    apply Mask.expect_congr
    intro R hR
    simp [f', hR]
  rw [he]
  apply Mask.expect_mono hp hp'
  intro R
  by_cases ht : R ⊆ xs.toFinset
  · simpa [f', ht] using h R ht
  · simp [f', ht]

/-- Integrate a pointwise success guarantee, paying for the two replay errors and the hard cap
on the very same mask. There is no independence requirement between them. -/
theorem compare_events {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (xs : List A) (qs : Finset Q) (μ : Q → ℝ) (hμ : ∀ q ∈ qs, 0 ≤ μ q)
    (good : Q → Bool) (success err test : Q → Finset A → Bool) (cap : ℕ)
    (h : ∀ q ∈ qs, ∀ S, S ⊆ xs.toFinset → good q = true →
      err q S = false → test q S = false → S.card ≤ cap → success q S = true) :
    (∑ q ∈ qs, μ q * (if good q then 1 else 0)) ≤
      Mask.eventProb p xs qs μ success + (Mask.eventProb p xs qs μ err +
        Mask.eventProb p xs qs μ test +
        Mask.eventProb p xs qs μ (fun _ S => decide (cap < S.card))) := by
  unfold Mask.eventProb
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  rw [← mul_add, ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hμ q hq)
  rw [← expect_add, ← expect_add, ← expect_add]
  refine le_trans (Mask.expect_const p xs (if good q then 1 else 0)).symm.le ?_
  apply expect_le hp hp'
  intro S hS
  have hc := h q hq S hS
  by_cases ho : cap < S.card <;>
    cases hg : good q <;> cases he : err q S <;> cases ht : test q S <;>
    cases hs : success q S <;> norm_num [hg,he,ht,hs,ho, Nat.le_of_not_lt] at hc ⊢

variable {k : ℕ} {b : Experiment k} {mass : ℝ} {c : ℕ}

/-- A concrete address and word type, with the queries of the target batch. -/
abbrev Source (b : Experiment k) (addresses words : ℕ) :=
  Overlay.Experiment (Fin addresses) (Fin words) Bool b.Q

/-- Realize the target success probability by a finite history distribution
and conditionally independent masks. The identities are definitions of the
two marginals in the source coordinates. The cap uses a numerical generating-function condition. -/
structure Coupling (b : Experiment k) (mass : ℝ) (c : ℕ) where
  histories : ℕ
  addresses : ℕ
  words : ℕ
  law : Fin histories → ℝ
  law_nonneg : ∀ i, 0 ≤ law i
  law_sum : (∑ i, law i) = 1
  source : Fin histories → Source b addresses words
  row : Fin histories → Finset (Option (Fin addresses)) → b.X
  good : Fin histories → b.Q → Bool
  p : ℝ
  s : ℝ
  U : ℝ
  hp : 0 < p
  hp' : p ≤ 1
  hs : 0 < s
  hU : 2 ≤ U
  cap : ℕ
  room : ∀ i, (1+p)^(source i).support.toList.length / 2^(cap+1) ≤ 1/400
  weights : ∀ i, ∀ q ∈ (source i).queries, 0 ≤ (source i).weight q
  normalized : ∀ i, (∑ q ∈ (source i).queries, (source i).weight q) = 1
  changes : ∀ i a, (source i).memory a ≠ (source i).fallback a → a ∈ (source i).changes
  size : ∀ i, ((source i).changes.card : ℝ) ≤ s * U^4
  time : ∀ i, ((source i).depth : ℝ) ≤ U^2
  budget : ∀ i, ∀ q ∈ (source i).queries, good i q = true →
    ∀ j < (source i).depth, ((source i).prefixSet j q).card ≤ c
  mass_eq : mass = ∑ i, law i * ∑ q ∈ (source i).queries,
    (source i).weight q * (if good i q then 1 else 0)
  rate_eq : b.rate = ∑ i, law i *
    Mask.eventProb p (source i).support.toList (source i).queries (source i).weight
      (fun q S => b.success (row i S) q)
  faithful : ∀ i, ∀ q ∈ (source i).queries, ∀ S, S ⊆ (source i).support →
    good i q = true →
    let τ := p^c / (s * U^16)
    let L := τ * p^c / U^16
    (source i).actual q = (source i).simulated τ q S →
    (source i).unlikelyTest c τ L q S = false →
    S.card ≤ cap → b.success (row i S) q = true

namespace Coupling

theorem error_budget (U : ℝ) (hU : 2 ≤ U) :
    1 / U^10 + 1 / U^14 ≤ 1/400 := by
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^10)
    (pow_le_pow_left₀ (by norm_num) hU 10)
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^14)
    (pow_le_pow_left₀ (by norm_num) hU 14)
  exact le_trans (add_le_add h₁ h₂) (by norm_num)

private theorem false_decision {P : Prop} {d : Decidable P} (h : @decide P d = false) : ¬ P :=
  @of_decide_eq_false P d h

theorem single (z : Coupling b mass c) (i : Fin z.histories) :
    (∑ q ∈ (z.source i).queries, (z.source i).weight q * (if z.good i q then 1 else 0)) ≤
    Mask.eventProb z.p (z.source i).support.toList (z.source i).queries (z.source i).weight
      (fun q S => b.success (z.row i S) q) + 1/200 := by
  let E := z.source i
  let τ := z.p^c / (z.s*z.U^16)
  let L := τ*z.p^c/z.U^16
  have hb := E.replay_bounds z.hp z.hp' (z.weights i) (z.normalized i).le (z.changes i)
    z.hs (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) z.hU) (z.size i) (z.time i) c
  refine le_trans (compare_events z.hp.le z.hp' E.support.toList E.queries E.weight
    (z.weights i) (z.good i) (fun q S => b.success (z.row i S) q)
    (E.discrepancy c τ) (E.unlikelyTest c τ L) z.cap ?_) ?_
  · intro q hq S hS hg he ht
    rw [Finset.toList_toFinset] at hS
    have hagree : E.actual q = E.simulated τ q S := by
      by_contra hne
      unfold Overlay.Experiment.discrepancy at he
      exact (false_decision he) ⟨hne, fun j hj _ => z.budget i q hq hg j hj⟩
    exact z.faithful i q hq S hS hg hagree ht
  · have hov : Mask.eventProb z.p E.support.toList E.queries E.weight
        (fun _ S => decide (z.cap < S.card)) ≤ 1/400 := by
      unfold Mask.eventProb
      simp only [decide_eq_true_eq, ← Finset.sum_mul, show (∑ q ∈ E.queries, E.weight q) = 1
        from z.normalized i, one_mul]
      exact (Verification.overflow_bound z.hp.le z.hp' E.support.nodup_toList z.cap).trans
        (z.room i)
    apply add_le_add le_rfl
    exact (add_le_add ((add_le_add hb.1 hb.2).trans (error_budget z.U z.hU)) hov).trans
      (by norm_num)

theorem preserve (z : Coupling b mass c) : mass ≤ b.rate + 1/200 := by
  rw [z.mass_eq, z.rate_eq]
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (single z i) (z.law_nonneg i))
  simp only [mul_add, sum_add_distrib, ← sum_mul, z.law_sum, one_mul] at h
  exact h

end Coupling
end RangeParity.FirstMask
end
end

/-! ## SecondMask -/

section
/-! The expansion concerns a fixed input, selector and batch, before
the last mask is sampled. The presentation accounts for advice separately. -/
noncomputable section
namespace RangeParity.SecondMask
open RangeParity.Mask RangeParity.MaskImplementation

structure Expansion (k v : ℕ) (target estimate : ℝ) where
  tree : Branches.Tree
  depth : tree.depth ≤ k * (v^2)^2
  needed : tree.result ≠ none → tree.needed ≤ k * v^2
  bounded : tree.Bounded
  ideal : tree.ideal = target
  p : ℝ
  pos : 0 < p
  prob : p ≤ 1
  addresses : ℕ
  words : ℕ
  count : ℕ
  xs : List (Fin addresses)
  nodup : xs.Nodup
  mem : Fin addresses → Option (Fin words)
  support : ∀ a, mem a ≠ none → a ∈ xs.toFinset
  coeff : Fin count → ℝ
  plans : Fin count → Plan (Fin addresses) (Fin words)
  d : ℕ
  budget : ℕ
  L : ℝ
  nonneg : 0 ≤ L
  requests : ∀ i ∈ Finset.univ, (need ((plans i).run mem)).card ≤ d
  values : ∀ i ∈ Finset.univ, |value ((plans i).run mem)| ≤ 1
  mass : ∑ i, |coeff i| ≤ L
  expand : (∑ i, coeff i * value ((plans i).run mem)) =
    tree.eval (k*v^2) (fun e => (Damping.P (k*(v^2)^2) (k*v^2)).eval (e:ℝ))
  tape : expect p xs (capped budget (decoder p mem Finset.univ coeff plans)) = estimate
  slack : L / p ^ d * ((1+p)^xs.length / 2^(budget+1)) ≤
    Real.exp (-10 * ((k*v^2:ℕ):ℝ))

theorem decay {k v : ℕ} (hk : 16 ≤ k) (hv : 0 < v) :
    2 * Real.exp (-10 * ((k*v^2:ℕ):ℝ)) ≤ (58/100:ℝ)^k/8 := by
  have hkv : k ≤ k*v^2 := Nat.le_mul_of_pos_right k (by positivity)
  have hle : Real.exp (-10 * ((k*v^2:ℕ):ℝ)) ≤ (Real.exp (-10))^k := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    linarith only [show (k:ℝ) ≤ (↑(k*v^2:ℕ):ℝ) by exact_mod_cast hkv]
  have hh : Real.exp (-10) * 4 ≤ (58/100:ℝ) := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 10]
  have hp := pow_le_pow_left₀ (show 0 ≤ Real.exp (-10) * 4 by positivity) hh k
  rw [mul_pow] at hp
  have hl : (16:ℝ) ≤ 4^k := (show (16:ℝ) ≤ 4^2 by norm_num).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have hq := mul_le_mul_of_nonneg_left hl (pow_pos (Real.exp_pos (-10)) k).le
  linarith only [hle, hp, hq]

theorem Expansion.error {k v : ℕ} {target estimate : ℝ}
    (z : Expansion k v target estimate) (hk : 16 ≤ k) (hv : 0 < v) :
    |estimate - target| ≤ (58/100:ℝ)^k/8 := by
  have hk' : 0 < k := by omega
  have hj : 0 < k*v^2 := by positivity
  have h := Verification.signed_mask_error z.pos z.prob z.xs z.nodup z.mem z.support
    Finset.univ z.coeff z.plans z.d z.budget z.L _ z.nonneg z.requests z.values z.mass
    z.tree (k*(v^2)^2) (k*v^2) (fun e => (Damping.P (k*(v^2)^2) (k*v^2)).eval (e:ℝ))
    z.depth z.needed z.bounded (by simp only [Nat.cast_zero]; exact Damping.P_zero hj) (Damping.P_tail hj) z.expand
  rw [z.tape, z.ideal] at h
  linarith only [h, z.slack, decay hk hv]

end RangeParity.SecondMask
end
end

/-! ## FiveThirds -/

section
/-!
# A conditional five-thirds lower bound

The epoch simulation is an explicit hypothesis. This file does not construct
it from an arbitrary cell-probe algorithm. See Simulates and
Experiment.Represented for the exact conditions.
-/
noncomputable section
namespace RangeParity
namespace Run
variable {Ω σ : Type} [Fintype Ω] {E : Finset ℕ} (z : Run Ω σ E)

/-- Replay must preserve the mass of correct, short, within-budget queries
up to 1/200. For every retained selector there must also be a pointwise
approximation by a query-independent advice scheme on uniform hidden bits.
The scheme may use an arbitrary independent finite random tape. -/
def Simulates (R C : ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → 4*R*(C+1)*v^3 ≤ E.card → ∀ i ∈ E,
    ∃ k : ℕ, 16 ≤ k ∧ ∃ b : Experiment k,
      (z.trials (v^2)).mass i ≤ b.rate + 1/200 ∧
      b.Represented E.card R C v

/-- The cost is an expectation. The conclusion is an actual real power,
including the integer effects of both replay cutoffs. -/
theorem five_thirds {R C : ℕ} (hR : 0 < R) (hD : 4*R*(C+1) ≤ E.card)
    (simulation : z.Simulates R C) :
    (E.card:ℝ) ^ (5/3:ℝ) ≤ 200 * ((4*R*(C+1):ℕ):ℝ) * z.cost := by
  by_contra! fast
  obtain ⟨v, hv, hsmall, i, hi, hm⟩ := z.cheap_epoch _ (by positivity) hD fast
  obtain ⟨k, hk, b, keep, repr⟩ := simulation v hv hsmall i hi
  have hu := b.rate_lt hk hR hv hsmall repr
  linarith only [hu, hm, keep]

/-- Transfer to an external scale L, such as log n / log log n.
Constructing the epoch schedule and proving the scale comparison are
separate obligations. -/
theorem five_thirds_scale {R C : ℕ} {a L : ℝ}
    (hR : 0 < R) (hD : 4*R*(C+1) ≤ E.card) (simulation : z.Simulates R C)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (scale : L ≤ a * E.card) :
    L ^ (5/3:ℝ) ≤ a ^ (5/3:ℝ) * (200 * ((4*R*(C+1):ℕ):ℝ) * z.cost) := by
  refine (Real.rpow_le_rpow hL scale (by norm_num : (0:ℝ) ≤ 5/3)).trans ?_
  rw [Real.mul_rpow ha (by positivity)]
  exact mul_le_mul_of_nonneg_left (z.five_thirds hR hD simulation) (by positivity)

end Run
end RangeParity
end
end

/-! ## Certified -/

section
/-!
# Lower bound with explicit mask witnesses

This form does not assume an error estimate for either mask. To use it,
supply the coupling, the fixed-message exposure data and the exact expansion
for each row and query tuple. The construction from a cell-probe program is
not part of this theorem.
-/
noncomputable section
namespace RangeParity.Run
variable {Ω σ : Type} [Fintype Ω] {E : Finset ℕ} (z : Run Ω σ E)

def HasCertificates (R C : ℕ) : Prop :=
  ∀ v : ℕ, 0 < v → 4*R*(C+1)*v^3 ≤ E.card → ∀ i ∈ E,
    ∃ k : ℕ, 16 ≤ k ∧ ∃ b : Experiment k,
      Nonempty (FirstMask.Coupling b ((z.trials (v^2)).mass i) (v^2)) ∧
      ∀ s : Finset (Fin k), ¬ Selector.small Finset.univ s →
        ∃ p : Presentation b.X b.Batch k E.card R, ∀ x qs,
          Nonempty (SecondMask.Expansion k v (b.ideal s x qs) (p.estimate (C*v^3) x qs))

theorem of_certificates {R C : ℕ} (cert : z.HasCertificates R C) : z.Simulates R C := by
  intro v hv h i hi
  obtain ⟨k, hk, b, ⟨z₁⟩, rest⟩ := cert v hv h i hi
  refine ⟨k, hk, b, z₁.preserve, ?_⟩
  intro s hs
  obtain ⟨p, he⟩ := rest s hs
  refine ⟨p, fun x q => ?_⟩
  obtain ⟨z₂⟩ := he x q
  exact z₂.error hk hv

theorem five_thirds_of_certificates {R C : ℕ}
    (hR : 0 < R) (hD : 4*R*(C+1) ≤ E.card) (cert : z.HasCertificates R C) :
    (E.card:ℝ) ^ (5/3:ℝ) ≤ 200 * ((4*R*(C+1):ℕ):ℝ) * z.cost :=
  z.five_thirds hR hD (z.of_certificates cert)

end RangeParity.Run
end
end

/-! ## Interaction -/

section
/-!
# Interaction before the query is revealed

Fix the public coins and Bob's side information when applying the moment.
Alice sends bits. Bob's next message may have any alphabet, represented by
the continuation he selects from his input and the current transcript.
A leaf describes Bob's view, which can include every earlier message.
Only the decoder receives the query. There is no uniform round bound.
-/
noncomputable section
namespace RangeParity
namespace Prequery

inductive Protocol (X B M : Type) where
  | done (view : M)
  | alice (bit : X → Bool) (zero one : Protocol X B M)
  | bob (next : B → Protocol X B M)

namespace Protocol
variable {X B M : Type}

def play : Protocol X B M → X → B → M
  | .done m, _, _ => m
  | .alice f l r, x, b => if f x then r.play x b else l.play x b
  | .bob next, x, b => (next b).play x b

/-- This budget charges only bits sent by Alice. -/
def budget : Protocol X B M → ℕ → Prop
  | .done _, _ => True
  | .alice _ l r, n => 0 < n ∧ l.budget (n-1) ∧ r.budget (n-1)
  | .bob next, n => ∀ b, (next b).budget n

variable [DecidableEq M]
def views : Protocol X B M → B → Finset M
  | .done m, _ => {m}
  | .alice _ l r, b => l.views b ∪ r.views b
  | .bob next, b => (next b).views b

theorem mem_views (p : Protocol X B M) (x : X) (b : B) : p.play x b ∈ p.views b := by
  induction p with
  | done m => simp [play, views]
  | alice f l r hl hr => cases h : f x <;> simp [play, views, h, hl, hr]
  | bob next ih => exact ih b

theorem views_bound (p : Protocol X B M) (b : B) {n : ℕ} (h : p.budget n) :
    (p.views b).card ≤ 2^n := by
  induction p generalizing n with
  | done m =>
    simp only [views, Finset.card_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | alice f l r hl hr =>
    simp only [budget] at h
    cases n with
    | zero => exact False.elim ((Nat.lt_irrefl _) h.1)
    | succ n =>
      refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (hl h.2.1) (hr h.2.2)).trans ?_)
      simp [pow_succ, Nat.mul_two]
  | bob next ih => exact ih b (h b)

end Protocol
end Prequery

namespace Exposure
open Moment Prequery

/-- Apply the same moment bound to arbitrary pre-reveal interaction.
For each fixed b the uniform hidden labels must remain uniform. Bob
may adapt freely to the query after the transcript has been fixed. -/
theorem interactive_small {k D R C v : ℕ} (z : Exposure k D R)
    (hk : 0 < k) (hR : 0 < R) (hv : 0 < v)
    (budget : 4*R*(C+1)*v^3 ≤ D)
    {B M : Type} (p : Protocol (Fin z.e → Bool) B M) (b : B)
    (communication : p.budget z.V) (decode : M → Fin (z.q+1) → ℝ)
    (bounded : ∀ m q, |decode m q| ≤ 1)
    (support : ∀ m q, decode m q ≠ 0 → z.regular q) :
    mean (fun x => |corr z.edge (decode (p.play x b)) x|) *
      (z.W:ℝ)^(k*(C*v^3+1)) < 1 := by
  classical
  let S := p.views b
  let e := Fintype.equivFin (↥S)
  let a : (Fin z.e → Bool) → ↥S := fun x => ⟨p.play x b, p.mem_views x b⟩
  have hm : Fintype.card (↥S) ≤ 2^z.V := by
    rw [Fintype.card_coe]
    exact p.views_bound b communication
  let y : Exposure k D R := { z with
    m := Fintype.card (↥S)
    advice := hm
    code := fun x => e (a x)
    decoder := fun i => decode (e.symm i).val
    bounded := fun i => bounded (e.symm i).val
    support := fun i => support (e.symm i).val }
  have hx : y.c = mean (fun x => |corr z.edge (decode (p.play x b)) x|) := by
    change mean (fun x => |corr z.edge (decode (e.symm (e (a x))).val) x|) = _
    simp only [Equiv.symm_apply_apply, a]
  rw [← hx]
  exact y.small hk hR hv budget

end Exposure
end RangeParity
end
end
