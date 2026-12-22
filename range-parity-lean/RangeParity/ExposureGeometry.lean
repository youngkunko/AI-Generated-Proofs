import RangeParity.ExposureDigits
import RangeParity.Geometry

/-!
# Connecting butterfly query digits to dominance parity

The query coordinates are the base-B values of two complete strings.
The lookup on the prefix-defined edge list in Geometry is precisely the
hidden XOR used by the selected-edge moment. No change to the query law
or conditioning on the actual hidden labels is required.
-/
noncomputable section
namespace RangeParity.ExposureDigits
open Finset Geometry

variable {d ℓ B e k : ℕ}

/-- Value of the initial n digits, most significant digit first. -/
def value (x : Fin ℓ → Fin B) : ℕ → ℕ
  | 0 => 0
  | n+1 => B * value x n + if hn : n < ℓ then (x ⟨n,hn⟩).val else 0

def coordinates (q : Query ℓ B) : Point := (value q.1 ℓ, value q.2 ℓ)

theorem value_lt (x : Fin ℓ → Fin B) {n : ℕ} (hn : n ≤ ℓ) :
    value x n < B^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    have h : n < ℓ := hn
    have h' := ih h.le
    rw [value, dif_pos h, Nat.pow_succ']
    calc
      _ < B * value x n + B := Nat.add_lt_add_left (x ⟨n,h⟩).isLt _
      _ = B * (value x n + 1) := (Nat.mul_succ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left B h'

theorem valid_coordinates (q : Query ℓ B) : ValidQuery B ℓ (coordinates q) :=
  ⟨value_lt q.1 le_rfl, value_lt q.2 le_rfl⟩

/-- Dropping the last n−s digits produces the value of the first s. -/
theorem value_div (hB : 0 < B) (x : Fin ℓ → Fin B) {s n : ℕ}
    (hs : s ≤ n) (hn : n ≤ ℓ) : value x n / B^(n-s) = value x s := by
  induction n, hs using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    have hl : n < ℓ := hn
    have he : n+1-s = (n-s)+1 := by omega
    rw [he, Nat.pow_succ', ← Nat.div_div_eq_div_mul, value, dif_pos hl,
      Nat.mul_add_div hB, Nat.div_eq_of_lt (x ⟨n,hl⟩).isLt, Nat.add_zero]
    exact ih hl.le

def readDigit (hB : 0 < B) (n a j : ℕ) : Fin B :=
  ⟨(a / B^(n-(j+1))) % B, Nat.mod_lt _ hB⟩

theorem read_value (hB : 0 < B) (x : Fin ℓ → Fin B) {n : ℕ}
    (j : Fin ℓ) (hj : j.val < n) (hn : n ≤ ℓ) :
    readDigit hB n (value x n) j.val = x j := by
  apply Fin.ext
  change value x n / B^(n-(j.val+1)) % B = (x j).val
  rw [value_div hB x (show j.val+1 ≤ n from hj) hn, value, dif_pos j.isLt,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (x j).isLt]

/-- Reading back each digit makes the encoding injective. -/
theorem coordinates_injective (hB : 0 < B) :
    Function.Injective (coordinates (ℓ := ℓ) (B := B)) := by
  have hv : Function.Injective (fun x : Fin ℓ → Fin B => value x ℓ) := by
    intro x y h
    funext j
    change value x ℓ = value y ℓ at h
    rw [← read_value hB x j j.isLt le_rfl, h, read_value hB y j j.isLt le_rfl]
  intro q q' he
  exact Prod.ext (hv (Prod.mk.inj he).1) (hv (Prod.mk.inj he).2)

/-- Recover the entering vertex and the fresh vertical digit from the
integer source and target prefixes at a fixed layer. -/
def unpack (hB : 0 < B) (t : Fin d) (u v : ℕ) : Edge d B :=
  ((t, fun j => if j < t then readDigit hB (t.val+1) v j.val
                else readDigit hB (d-t.val) u j.rev.val),
   readDigit hB (t.val+1) v t.val)

theorem unpack_value (hB : 0 < B) (hd : d ≤ ℓ) (t : Fin d) (q : Query ℓ B) :
    unpack hB t (value q.1 (d-t.val)) (value q.2 (t.val+1)) = edge hd t q := by
  have ht : t.val + 1 ≤ ℓ := le_trans t.isLt hd
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · funext j
    dsimp only [unpack, edge, vertex]
    by_cases h : j < t
    · rw [if_pos h, if_pos h]
      exact read_value hB q.2 (Fin.castLE hd j) (Nat.lt_succ_of_lt h) ht
    · rw [if_neg h, if_neg h]
      have hl : (Fin.castLE hd j.rev).val < d - t.val := by
        change j.rev.val < d - t.val
        rw [Fin.val_rev]
        omega
      exact read_value hB q.1 (Fin.castLE hd j.rev) hl (by omega)
  · exact read_value hB q.2 (Fin.castLE hd t) (Nat.lt_succ_self _) ht

def cycleLabels (hB : 0 < B) (edges : Edge d B ≃ Fin e) (X : Fin e → Bool) : Labels :=
  fun j u v => if hj : j-1 < d then X (edges (unpack hB ⟨j-1,hj⟩ u v)) else false

theorem cycle_lookup (hB : 0 < B) (hd : d ≤ ℓ) (edges : Edge d B ≃ Fin e)
    (X : Fin e → Bool) (q : Query ℓ B) (t : Fin d) :
    cycleLabels hB edges X (t.val+1)
      (leading B ℓ (d+1-(t.val+1)) (coordinates q).1)
      (leading B ℓ (t.val+1) (coordinates q).2) = X (edges (edge hd t q)) := by
  have ht : t.val+1 ≤ ℓ := le_trans t.isLt hd
  have hx : d-t.val ≤ ℓ := by omega
  simp only [cycleLabels, Nat.add_sub_cancel, dif_pos t.isLt, Nat.add_sub_add_right,
    coordinates, leading, value_div hB q.1 hx le_rfl, value_div hB q.2 ht le_rfl]
  exact congrArg (fun y => X (edges y)) (unpack_value hB hd t q)


private theorem sign_injective : Function.Injective Selector.sign := by
  intro a b
  cases a <;> cases b <;> norm_num [Selector.sign]

/-- The XOR over an ordered list of layers agrees with the XOR over Fin d. -/
theorem xor_range (n : ℕ) (f : ℕ → Bool) :
    xorRange n f = Selector.selectedXor univ (fun i : Fin n => f i.val) := by
  apply sign_injective
  rw [xorRange, Selector.sign_fold, Selector.xor_sign,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range, Finset.prod_range]

theorem lookup_hidden (hB : 0 < B) (hd : d ≤ ℓ) (edges : Edge d B ≃ Fin e)
    (X : Fin e → Bool) (q : Query ℓ B) :
    lookupParity B ℓ d (coordinates q) (cycleLabels hB edges X) = hidden hd edges X q := by
  rw [lookupParity, xor_range]
  simp only [cycle_lookup hB hd, hidden]

/-- A full cycle interleaved in any order with outside deposits. The outside
contribution is computed without seeing any of the hidden labels. -/
theorem interleaved_hidden (hB : 0 < B) (hd : d ≤ ℓ) (edges : Edge d B ≃ Fin e)
    (X : Fin e → Bool) (q : Query ℓ B) (outside : List Deposit)
    {ds : List Deposit} {width : ℕ}
    (hds : ds.Perm (allEdges B d (cycleLabels hB edges X) ++ outside))
    (hc : 4 * ds.length ≤ width) :
    dominanceParity (cutoff width (coordinates q)) (insertions B ℓ width ds) =
      (pathParity B ℓ (coordinates q) outside ^^ hidden hd edges X q) := by
  rw [interleaved_reduction hB hd (valid_coordinates q) _ outside hds hc,
    lookup_hidden hB hd, Bool.xor_comm]

/-- The sign evaluated by the static exposure equals the actual agreement
sign for dominance parity on all selected queries of the batch. -/
theorem interleaved_correction (hB : 0 < B) (hd : d ≤ ℓ) (edges : Edge d B ≃ Fin e)
    (I : Finset (Fin k)) (x : Batch ℓ B k) (X : Fin e → Bool)
    (pred : Fin k → Bool) (outside : List Deposit)
    {ds : List Deposit} {width : ℕ}
    (hds : ds.Perm (allEdges B d (cycleLabels hB edges X) ++ outside))
    (hc : 4 * ds.length ≤ width) :
    Selector.correlation pred (fun j => pathParity B ℓ (coordinates (x j)) outside) I *
      Moment.chi (fun a => edges (chosen hd I x a)) X =
    Selector.correlation pred (fun j =>
      dominanceParity (cutoff width (coordinates (x j))) (insertions B ℓ width ds)) I :=
  correction hd edges I x X pred _ _
    (fun j => interleaved_hidden hB hd edges X (x j) outside hds hc)

/-- The label array has precisely d·B^d·B bits. -/
def edgeAlphabet (d B : ℕ) : Edge d B ≃ Fin (d * B^d * B) :=
  Fintype.equivFinOfCardEq (by
    simp only [Edge, Vertex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin])

/-- Each coordinate pair is encoded with equal probability. -/
def queryAlphabet (ℓ B : ℕ) : Fin (B^ℓ * B^ℓ) ≃ Query ℓ B :=
  (Fintype.equivFinOfCardEq (by
    simp only [Query, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin])).symm

def vertexAlphabet (d B : ℕ) : Vertex d B ≃ Fin (B^d) :=
  Fintype.equivFinOfCardEq (by
    simp only [Vertex, Fintype.card_fun, Fintype.card_fin])

end RangeParity.ExposureDigits
