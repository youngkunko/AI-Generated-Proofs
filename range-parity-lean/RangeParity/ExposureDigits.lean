import RangeParity.Repeats
import RangeParity.Load
import RangeParity.Static
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The repeat bound for full butterfly query batches

The random object is an unrestricted tuple of independent batches. Both
coordinate strings are retained in full, including the unused digits beyond
the selected depth. A site is ordered by layer, then copy and query number.
Only the vertical digit at that site is exchanged with an auxiliary digit.
The load cutoff is exactly the one in `Load.marked`.
-/
noncomputable section

namespace RangeParity.ExposureDigits
open Finset Repeats

abbrev Query (ℓ B : ℕ) := (Fin ℓ → Fin B) × (Fin ℓ → Fin B)
abbrev Batch (ℓ B k : ℕ) := Fin k → Query ℓ B
abbrev Sample (ℓ B k r : ℕ) := Fin r → Batch ℓ B k
abbrev Site (d r k : ℕ) := Fin (d * (r * k))
abbrev Vertex (d B : ℕ) := Fin d → Fin B
abbrev Edge (d B : ℕ) := (Fin d × Vertex d B) × Fin B

variable {d ℓ B k r : ℕ}

/-- The first coordinate is the layer in zero-based numbering. -/
def index (d r k : ℕ) : Site d r k ≃ Fin d × Fin r × Fin k :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

theorem layer_mono {i j : Site d r k} (h : i ≤ j) :
    (index d r k i).1 ≤ (index d r k j).1 := by
  change i.val / (r * k) ≤ j.val / (r * k)
  exact Nat.div_le_div_right h

/-- At layer t, use the first t vertical and first d−t horizontal digits.
The horizontal part is stored in reverse order. -/
def vertex (hd : d ≤ ℓ) (t : Fin d) (q : Query ℓ B) : Vertex d B :=
  fun u => if u < t then q.2 (Fin.castLE hd u) else q.1 (Fin.castLE hd u.rev)

def group (hd : d ≤ ℓ) (ω : Sample ℓ B k r) (i : Site d r k) :=
  let a := index d r k i
  (a.1, vertex hd a.1 (ω a.2.1 a.2.2))

def digit (hd : d ≤ ℓ) (ω : Sample ℓ B k r) (i : Site d r k) :=
  let a := index d r k i
  (ω a.2.1 a.2.2).2 (Fin.castLE hd a.1)

def full (hd : d ≤ ℓ) (ω : Sample ℓ B k r) (i : Site d r k) : Edge d B :=
  (group hd ω i, digit hd ω i)

def marks (hd : d ≤ ℓ) (ω : Sample ℓ B k r) : Finset (Site d r k) :=
  univ.filter fun i =>
    let a := index d r k i
    (a.1, a.2.2) ∈ Load.marked (vertex hd) (ω a.2.1)

theorem mem_marks (hd : d ≤ ℓ) (ω : Sample ℓ B k r) (i : Site d r k) :
    i ∈ marks hd ω ↔
      ((index d r k i).1, (index d r k i).2.2) ∈
        Load.marked (vertex hd) (ω (index d r k i).2.1) := by
  simp [marks]

/-- The per-copy regularity test implies the pooled mark bound. -/
theorem light (hd : d ≤ ℓ) (ω : Sample ℓ B k r)
    (h : ∀ c, Load.regular (vertex hd) (ω c) = true) :
    8192 * (marks hd ω).card ≤ d * (r * k) := by
  let A := fun c => Load.marked (vertex hd) (ω c)
  let f := fun (c : Fin r) (p : Fin d × Fin k) => (index d r k).symm (p.1,c,p.2)
  have sub : marks hd ω ⊆ univ.biUnion (fun c => (A c).image (f c)) := by
    intro i hi
    refine mem_biUnion.mpr ⟨(index d r k i).2.1, mem_univ _, mem_image.mpr
      ⟨((index d r k i).1, (index d r k i).2.2), (mem_marks hd ω i).mp hi, ?_⟩⟩
    exact (index d r k).symm_apply_apply i
  have hc (c : Fin r) : 8192 * (A c).card ≤ d * k := by
    exact of_decide_eq_true (h c)
  calc
    _ ≤ 8192 * ∑ c, ((A c).image (f c)).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ ≤ ∑ _c : Fin r, d * k := by
      rw [mul_sum]
      exact sum_le_sum fun c _ => (Nat.mul_le_mul_left _ card_image_le).trans (hc c)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm]

/-- Among visits from one copy at a particular layer and vertex, all
unmarked visits lie in one peer set of size at most 32768. -/
def members (hd : d ≤ ℓ) (x : Batch ℓ B k) (t : Fin d) (v : Vertex d B) :=
  univ.filter fun a =>
    (t,a) ∉ Load.marked (vertex hd) x ∧ vertex hd t (x a) = v

theorem members_le (hd : d ≤ ℓ) (x : Batch ℓ B k) (t : Fin d) (v : Vertex d B) :
    (members hd x t v).card ≤ 32768 := by
  rcases (members hd x t v).eq_empty_or_nonempty with he | ⟨a,ha⟩
  · simp [he]
  obtain ⟨hu,he⟩ := (mem_filter.mp ha).2
  have sub : members hd x t v ⊆ Load.peers (vertex hd t) x a := by
    intro b hb
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2.2.trans he.symm⟩
  exact (card_le_card sub).trans (Load.load_of_unmarked (vertex hd) x (t,a) hu)

/-- This bound holds before imposing any restrictions on the batches. -/
theorem competitors_le (hd : d ≤ ℓ) (ω : Sample ℓ B k r) (j : Site d r k) :
    (competitors univ (marks hd ω) (group hd ω) j).card ≤ 32768 * r := by
  let G := group hd ω j
  let A := fun c => members hd (ω c) G.1 G.2
  let f := fun (c : Fin r) (a : Fin k) => (index d r k).symm (G.1,c,a)
  have sub : competitors univ (marks hd ω) (group hd ω) j ⊆
      univ.biUnion (fun c => (A c).image (f c)) := by
    intro i hi
    obtain ⟨hm, _, he⟩ := mem_filter.mp hi
    have hu := mt (mem_marks hd ω i).mpr (mem_sdiff.mp hm).2
    have ht : (index d r k i).1 = G.1 := congrArg (@Prod.fst (Fin d) (Vertex d B)) he
    have hv : vertex hd (index d r k i).1
        (ω (index d r k i).2.1 (index d r k i).2.2) = G.2 := congrArg Prod.snd he
    refine mem_biUnion.mpr ⟨(index d r k i).2.1, mem_univ _, mem_image.mpr
      ⟨(index d r k i).2.2, ?_, ?_⟩⟩
    · change _ ∈ members hd _ G.1 G.2
      rw [← ht]
      exact mem_filter.mpr ⟨mem_univ _, hu, hv⟩
    · dsimp only [f]
      rw [← ht]
      exact (index d r k).symm_apply_apply i
  calc
    _ ≤ ∑ c, ((A c).image (f c)).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _c : Fin r, 32768 := sum_le_sum fun c _ =>
      card_image_le.trans (members_le hd (ω c) G.1 G.2)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/- Overwrite just the vertical digit at (t,c,a). -/
def write (hd : d ≤ ℓ) (ω : Sample ℓ B k r)
    (t : Fin d) (c : Fin r) (a : Fin k) (b : Fin B) : Sample ℓ B k r :=
  Function.update ω c (Function.update (ω c) a
    ((ω c a).1, Function.update (ω c a).2 (Fin.castLE hd t) b))

def swap (hd : d ≤ ℓ) (j : Site d r k) (p : Sample ℓ B k r × Fin B) :=
  let a := index d r k j
  (write hd p.1 a.1 a.2.1 a.2.2 p.2, digit hd p.1 j)

theorem swap_involutive (hd : d ≤ ℓ) (j : Site d r k) :
    Function.Involutive (swap (B := B) hd j) := by
  rintro ⟨ω,b⟩
  simp [swap, digit, write, Function.update_idem, Function.update_eq_self]

private theorem cast_ne {s t : Fin d} (hd : d ≤ ℓ) (h : s ≠ t) :
    Fin.castLE hd s ≠ Fin.castLE hd t :=
  fun he => h (Fin.ext (congrArg (@Fin.val ℓ) he))

/-- The whole peer set is fixed, including peers later in the same layer. -/
theorem vertex_write (hd : d ≤ ℓ) (ω : Sample ℓ B k r) {s t : Fin d} (hst : s ≤ t)
    (c c' : Fin r) (a a' : Fin k) (b : Fin B) :
    vertex hd s (write hd ω t c a b c' a') = vertex hd s (ω c' a') := by
  by_cases hc : c' = c
  · subst c'
    by_cases ha : a' = a
    · subst a'
      funext u
      by_cases hu : u < s
      · have hne := cast_ne hd (lt_of_lt_of_le hu hst).ne
        simp [vertex, hu, write, Function.update_of_ne hne]
      · simp [vertex, hu, write]
    · simp [write, Function.update_of_ne ha]
  · simp [write, Function.update_of_ne hc]

theorem group_swap (hd : d ≤ ℓ) (ω : Sample ℓ B k r) (b : Fin B)
    {i j : Site d r k} (h : i ≤ j) :
    group hd (swap hd j (ω,b)).1 i = group hd ω i := by
  exact Prod.ext rfl (vertex_write hd ω (layer_mono h) _ _ _ _ b)

theorem marks_swap (hd : d ≤ ℓ) (ω : Sample ℓ B k r) (b : Fin B)
    {i j : Site d r k} (h : i ≤ j) :
    i ∉ marks hd ω → i ∉ marks hd (swap hd j (ω,b)).1 := by
  let x := index d r k i
  let y := index d r k j
  have fixed : ∀ a, vertex hd x.1 ((swap hd j (ω,b)).1 x.2.1 a) =
      vertex hd x.1 (ω x.2.1 a) :=
    fun a => vertex_write hd ω (layer_mono h) y.2.1 x.2.1 y.2.2 a b
  have eq : Load.peers (vertex hd x.1) ((swap hd j (ω,b)).1 x.2.1) x.2.2 =
      Load.peers (vertex hd x.1) (ω x.2.1) x.2.2 := by
    ext a
    simp only [Load.peers, mem_filter, fixed]
  rw [mem_marks, mem_marks]
  change (x.1,x.2.2) ∉ Load.marked (vertex hd) (ω x.2.1) →
    (x.1,x.2.2) ∉ Load.marked (vertex hd) ((swap hd j (ω,b)).1 x.2.1)
  simp only [Load.marked, mem_filter, eq, imp_self]

theorem digit_swap (hd : d ≤ ℓ) (ω : Sample ℓ B k r) (b : Fin B)
    {i j : Site d r k} (h : i < j) :
    digit hd (swap hd j (ω,b)).1 i = digit hd ω i := by
  have aux : ∀ (x y : Fin d × Fin r × Fin k), x ≠ y →
      (write hd ω y.1 y.2.1 y.2.2 b x.2.1 x.2.2).2 (Fin.castLE hd x.1) =
        (ω x.2.1 x.2.2).2 (Fin.castLE hd x.1) := by
    rintro ⟨s,c',a'⟩ ⟨t,c,a⟩ hne
    by_cases hc : c' = c
    · subst c'
      by_cases ha : a' = a
      · subst a'
        have hst : s ≠ t := by
          intro he
          exact hne (by rw [he])
        simp [write, Function.update_of_ne (cast_ne hd hst)]
      · simp [write, Function.update_of_ne ha]
    · simp [write, Function.update_of_ne hc]
  exact aux _ _ ((index d r k).injective.ne h.ne)

/-- The conditional repeat probability is at most 32768 r / B, even
conditional on any set of earlier repeat events. -/
theorem branch (hd : d ≤ ℓ) :
    BranchBound (univ : Finset (Sample ℓ B k r)) (univ : Finset (Site d r k))
      (fun ω => repeats univ (marks hd ω) (full hd ω)) (32768 * r) B := by
  have h := repeat_branch_of_digits (univ : Finset (Sample ℓ B k r))
    (univ : Finset (Site d r k)) (marks hd) (group hd) (digit hd)
    (univ : Finset (Fin B)) (32768 * r) (swap hd)
    (fun j _ => (swap_involutive hd j).injective)
    (fun _ _ _ _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ => rfl)
    (fun _ _ ω _ b _ _ hij => marks_swap hd ω b hij)
    (fun _ _ ω _ b _ _ hij => group_swap hd ω b hij)
    (fun _ _ ω _ b _ _ hij => digit_swap hd ω b hij)
    (fun j _ ω _ _ => competitors_le hd ω j)
  rw [card_univ, Fintype.card_fin] at h
  exact h

section Encoding
variable {q e : ℕ}

/-- Reindexing by finite alphabets preserves the entire law of repeat events. -/
theorem encoded_branch (hd : d ≤ ℓ)
    (batches : Fin (q+1) ≃ Batch ℓ B k) (edges : Edge d B ≃ Fin e) :
    BranchBound (univ : Finset (Fin r → Fin (q+1))) (univ : Finset (Site d r k))
      (fun ys => repeats univ (marks hd (batches ∘ ys))
        (fun i => edges (full hd (batches ∘ ys) i))) (32768 * r) B := by
  have same (ω : Sample ℓ B k r) :
      repeats univ (marks hd ω) (fun i => edges (full hd ω i)) =
        repeats univ (marks hd ω) (full hd ω) := by
    ext i
    simp only [repeats, mem_filter, Equiv.apply_eq_iff_eq]
  have counts (I : Finset (Site d r k)) :
      (hits (univ : Finset (Fin r → Fin (q+1)))
        (fun ys => repeats univ (marks hd (batches ∘ ys))
          (fun i => edges (full hd (batches ∘ ys) i))) I).card =
      (hits (univ : Finset (Sample ℓ B k r))
        (fun ω => repeats univ (marks hd ω) (full hd ω)) I).card := by
    apply card_equiv ((Equiv.refl (Fin r)).arrowCongr batches)
    intro ys
    simp only [hits, mem_filter, mem_univ, true_and, same]
    rfl
  intro j hj I hI hlt
  rw [counts, counts]
  exact branch hd j hj I hI hlt

/-- A selected site is one layer and one retained query index. -/
def pick (d : ℕ) (I : Finset (Fin k)) : Fin (d * I.card) ≃ Fin d × ↥I :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) I.equivFin.symm)

def site (d r : ℕ) (I : Finset (Fin k)) :
    (Fin r × Fin (d * I.card)) ↪ Site d r k where
  toFun p := (index d r k).symm ((pick d I p.2).1, p.1, (pick d I p.2).2.val)
  inj' := by
    rintro ⟨x,p⟩ ⟨y,z⟩ h
    obtain ⟨ht, hc⟩ := Prod.mk.inj ((index d r k).symm.injective h)
    obtain ⟨hxy,hpz⟩ := Prod.mk.inj hc
    exact Prod.ext hxy ((pick d I).injective (Prod.ext ht (Subtype.ext hpz)))

theorem selected (I : Finset (Fin k)) (hI : k ≤ 1024 * I.card) :
    d * (r * k) ≤ 1024 * (univ.image (site d r I)).card := by
  rw [card_image_of_injective _ (site d r I).injective, card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  calc
    _ ≤ d * (r * (1024 * I.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hI)
    _ = _ := by ac_rfl

/-- The edge read by a particular query at one particular layer. -/
def edge (hd : d ≤ ℓ) (t : Fin d) (x : Query ℓ B) : Edge d B :=
  ((t, vertex hd t x), x.2 (Fin.castLE hd t))

def chosen (hd : d ≤ ℓ) (I : Finset (Fin k)) (x : Batch ℓ B k)
    (j : Fin (d * I.card)) : Edge d B :=
  edge hd (pick d I j).1 (x (pick d I j).2.val)

theorem consistent (hd : d ≤ ℓ) (I : Finset (Fin k))
    (batches : Fin (q+1) ≃ Batch ℓ B k) (edges : Edge d B ≃ Fin e)
    (ys : Fin r → Fin (q+1)) (j : Fin r × Fin (d * I.card)) :
    edges (full hd (batches ∘ ys) (site d r I j)) =
      Moment.visits (fun y a => edges (chosen hd I (batches y) a)) ys j := by
  simp [site, full, group, digit, Moment.visits, chosen, edge]

end Encoding

set_option exponentiation.threshold 16384 in
/-- Concrete exposure for any bounded decoder on encoded butterfly batches.
The only support condition is the usual per-batch load test. In particular,
neither a probabilistic branching assumption nor a mark estimate is needed. -/
def frame {q e m W D R g : ℕ} (hd : d ≤ ℓ)
    (batches : Fin (q+1) ≃ Batch ℓ B k) (edges : Edge d B ≃ Fin e)
    (I : Finset (Fin k)) (hI : k ≤ 1024 * I.card)
    (large : 2^16384 ≤ W) (positive : 0 < r) (even : Even r)
    (scale : D ≤ R * g) (size : 8192 * (k * g * r) ≤ d * (r * k))
    (advice : m ≤ 2^(d * (r * k))) (denom : 0 < B) (rare : 32768 * r * W ≤ B)
    (code : (Fin e → Bool) → Fin m) (decoder : Fin m → Fin (q+1) → ℝ)
    (bounded : ∀ msg y, |decoder msg y| ≤ 1)
    (support : ∀ msg y, decoder msg y ≠ 0 → Load.regular (vertex hd) (batches y) = true) :
    Exposure k D R where
  W := W
  large := large
  wide := le_trans (by decide : 4 ≤ (2:ℕ)^16384) large
  r := r
  positive := positive
  even := even
  g := g
  scale := scale
  V := d * (r * k)
  size := size
  e := e
  q := q
  n := d * I.card
  m := m
  advice := advice
  edge y a := edges (chosen hd I (batches y) a)
  code := code
  decoder := decoder
  bounded := bounded
  regular y := Load.regular (vertex hd) (batches y) = true
  support := support
  full ys i := edges (full hd (batches ∘ ys) i)
  site := site d r I
  consistent := consistent hd I batches edges
  selected := selected I hI
  marks ys := marks hd (batches ∘ ys)
  light ys h := light hd (batches ∘ ys) h
  a := 32768 * r
  b := B
  denom := denom
  rare := rare
  branch := encoded_branch hd batches edges

end RangeParity.ExposureDigits

namespace RangeParity.ExposureDigits
open Finset
variable {d ℓ B k : ℕ}

/-- Replace the d source and target coordinates determining an entering
vertex, leaving every other coordinate (including both suffixes) alone. -/
def replaceVertex (t : Fin d) (v : Vertex d B) (q : Query ℓ B) : Query ℓ B :=
  (fun j =>
     if hj : j.val < d then
       if (⟨j.val,hj⟩ : Fin d).rev < t then q.1 j else v (⟨j.val,hj⟩ : Fin d).rev
     else q.1 j,
   fun j =>
     if hj : j.val < d then
       if (⟨j.val,hj⟩ : Fin d) < t then v ⟨j.val,hj⟩ else q.2 j
     else q.2 j)

theorem vertex_replace (hd : d ≤ ℓ) (t : Fin d) (v : Vertex d B) (q : Query ℓ B) :
    vertex hd t (replaceVertex t v q) = v := by
  funext a
  by_cases ha : a < t
  · simp [vertex,replaceVertex,ha,a.isLt]
  · change (if a < t then _ else _) = _
    rw [if_neg ha]
    change (if hj : a.rev.val < d then
        if (⟨a.rev.val,hj⟩ : Fin d).rev < t then q.1 (Fin.castLE hd a.rev)
        else v (⟨a.rev.val,hj⟩ : Fin d).rev
      else q.1 (Fin.castLE hd a.rev)) = v a
    rw [dif_pos a.rev.isLt]
    change (if a.rev.rev < t then _ else v a.rev.rev) = v a
    rw [Fin.rev_rev, if_neg ha]

theorem replace_back (hd : d ≤ ℓ) (t : Fin d) (v : Vertex d B) (q : Query ℓ B) :
    replaceVertex t (vertex hd t q) (replaceVertex t v q) = q := by
  apply Prod.ext
  · funext j
    by_cases hj : j.val < d
    · by_cases ht : (⟨j.val,hj⟩ : Fin d).rev < t <;>
        simp [vertex, replaceVertex, hj, ht]
    · simp [replaceVertex, hj]
  · funext j
    by_cases hj : j.val < d
    · by_cases ht : (⟨j.val,hj⟩ : Fin d) < t <;>
        simp [vertex, replaceVertex, hj, ht]
    · simp [replaceVertex, hj]

/-- The original uniform-query fiber hypothesis in Experiment. The batch
size is exactly B^d. Replace the prescribed vertex by an arbitrary new
vertex, then recover the query by writing back the original one. -/
theorem fibers {Q : Type} [Fintype Q] {m : ℕ} (hd : d ≤ ℓ)
    (qs : Q ≃ Query ℓ B) (vs : Vertex d B ≃ Fin m) (t : Fin d) (a : Fin m) :
    B^d * (univ.filter fun q => vs (vertex hd t (qs q)) = a).card ≤ Fintype.card Q := by
  let S := univ.filter fun q => vs (vertex hd t (qs q)) = a
  let f : Vertex d B × Q → Query ℓ B := fun p => replaceVertex t p.1 (qs p.2)
  have inj : Set.InjOn f ↑((univ : Finset (Vertex d B)) ×ˢ S) := by
    rintro ⟨x,p⟩ hp ⟨y,z⟩ hz he
    have hp' : vs (vertex hd t (qs p)) = a := (mem_filter.mp (mem_product.mp hp).2).2
    have hz' : vs (vertex hd t (qs z)) = a := (mem_filter.mp (mem_product.mp hz).2).2
    have huv := vs.injective (hp'.trans hz'.symm)
    change replaceVertex t x (qs p) = replaceVertex t y (qs z) at he
    refine Prod.ext ?_ (qs.injective ?_)
    · rw [← vertex_replace hd t x (qs p), he, vertex_replace]
    · calc
        _ = replaceVertex t (vertex hd t (qs p)) (replaceVertex t x (qs p)) :=
          (replace_back hd t x (qs p)).symm
        _ = qs z := by rw [he, huv, replace_back]
  have hc := card_le_card_of_injOn f (fun _ _ => mem_univ _) inj
  rw [card_product, card_univ, card_univ, ← Fintype.card_congr qs] at hc
  simpa only [Vertex, Fintype.card_fun, Fintype.card_fin] using hc

/-- Encoding the queries and vertices does not change the load test. -/
theorem regular_encoded {Q : Type} {m : ℕ} (hd : d ≤ ℓ)
    (qs : Q ≃ Query ℓ B) (vs : Vertex d B ≃ Fin m) (x : Fin k → Q) :
    Load.regular (fun t q => vs (vertex hd t (qs q))) x =
      Load.regular (vertex hd) (qs ∘ x) := by
  simp [Load.regular, Load.marked, Load.peers]

end RangeParity.ExposureDigits

namespace RangeParity.ExposureDigits
open Finset
variable {d ℓ B k e : ℕ}

/-- The selected edges are indexed by all pairs (layer, selected query).
This is an identity of signed products, with repeated edges retained. -/
theorem chosen_chi (hd : d ≤ ℓ) (edges : Edge d B ≃ Fin e)
    (I : Finset (Fin k)) (x : Batch ℓ B k) (X : Fin e → Bool) :
    Moment.chi (fun i => edges (chosen hd I x i)) X =
      ∏ j ∈ I, ∏ t : Fin d, Moment.sign (X (edges (edge hd t (x j)))) := by
  unfold Moment.chi
  calc
    _ = ∏ p : Fin d × ↥I, Moment.sign (X (edges (edge hd p.1 (x p.2.val)))) :=
      Fintype.prod_equiv (pick d I) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.prod_prod_type, Finset.prod_comm]
      exact prod_coe_sort I (fun j => ∏ t : Fin d, Moment.sign (X (edges (edge hd t (x j)))))

/-- The hidden contribution of one butterfly cycle to a single query. -/
def hidden (hd : d ≤ ℓ) (edges : Edge d B ≃ Fin e)
    (X : Fin e → Bool) (q : Query ℓ B) : Bool :=
  Selector.selectedXor univ (fun t => X (edges (edge hd t q)))

/-- The receiver uses the guessed bits and the public outside contribution.
Only the signed comparison multiplies by the hidden character. -/
theorem correction (hd : d ≤ ℓ) (edges : Edge d B ≃ Fin e)
    (I : Finset (Fin k)) (x : Batch ℓ B k) (X : Fin e → Bool)
    (pred truth outside : Fin k → Bool)
    (ht : ∀ j, truth j = (outside j ^^ hidden hd edges X (x j))) :
    Selector.correlation pred outside I * Moment.chi (fun i => edges (chosen hd I x i)) X =
      Selector.correlation pred truth I := by
  rw [chosen_chi]
  simp only [Selector.correlation, ht, Selector.sign_xor, hidden, Selector.xor_sign,
    Finset.prod_mul_distrib, mul_assoc]
  rfl

section Parameters
variable {W D : ℕ}

theorem frame_scale (depth : 8192 ≤ d) (epochs : D ≤ d + 1) :
    D ≤ 16384 * (d / 8192) := by omega

theorem frame_size (d k r : ℕ) :
    8192 * (k * (d / 8192) * r) ≤ d * (r * k) := by
  calc
    _ = (8192 * (d / 8192)) * (r * k) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)

theorem frame_rare (hw : 32768 ≤ W) : 32768 * W^126 * W ≤ W^128 := by
  calc
    _ ≤ W * W^126 * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw)
    _ = W^128 := by rw [mul_comm W, ← pow_succ, ← pow_succ]

set_option exponentiation.threshold 16384 in
/-- The parameters for the dynamic construction. For a large epoch of
depth d the number of large epochs D is at most d+1. -/
def frameAt {q m : ℕ} (hd : d ≤ ℓ)
    (batches : Fin (q+1) ≃ Batch ℓ (W^128) k) (edges : Edge d (W^128) ≃ Fin e)
    (I : Finset (Fin k)) (hI : k ≤ 1024 * I.card)
    (large : 2^16384 ≤ W) (even : Even W)
    (depth : 8192 ≤ d) (epochs : D ≤ d + 1)
    (advice : m ≤ 2^(d * (W^126 * k)))
    (code : (Fin e → Bool) → Fin m) (decoder : Fin m → Fin (q+1) → ℝ)
    (bounded : ∀ msg y, |decoder msg y| ≤ 1)
    (support : ∀ msg y, decoder msg y ≠ 0 → Load.regular (vertex hd) (batches y) = true) :
    Exposure k D 16384 :=
  let hW : 32768 ≤ W := le_trans (by decide : 32768 ≤ (2:ℕ)^16384) large
  let hw : 0 < W := lt_of_lt_of_le (by decide) hW
  frame hd batches edges I hI large (Nat.pow_pos hw) (even.pow_of_ne_zero (by decide))
    (frame_scale depth epochs) (frame_size _ _ _) advice (Nat.pow_pos hw) (frame_rare hW)
    code decoder bounded support

end Parameters
end RangeParity.ExposureDigits
