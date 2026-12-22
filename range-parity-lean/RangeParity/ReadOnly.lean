import RangeParity.ReplayProgram

/-!
# Eliminating query-local writes

For a single invocation we store all writes and all first read replies in a
private cache. The compiled tree sees an immutable initial memory. Its probes
form a sublist of the source probes whenever the source returns, and each
address is probed at most once. No assertion is made about a subsequent
operation on the source machine's final memory.

Eliminating probes can turn a timeout into a return. To keep an exact source
cutoff, use the capped compiler below with an explicit timeout result.
-/

namespace RangeParity.ReplayProgram
open Replay

variable {A V R B : Type} [DecidableEq A]

namespace PrivateCache

def view (m : Memory A V) (s : A → Option V) : Memory A V :=
  fun a => (s a).getD (m a)

theorem view_put (m : Memory A V) (s : A → Option V) (a : A) (v : V) :
    view m (put s a (some v)) = put (view m s) a v := by
  funext b
  by_cases h : b = a <;> simp [view, put, h]

theorem view_fill (m : Memory A V) (s : A → Option V) (a : A) (h : s a = none) :
    view m (put s a (some (m a))) = view m s := by
  funext b
  by_cases hb : b = a <;> simp [view, put, hb, h]

/-- Only a cache miss generates a probe. Branching on a reply inserts the
reply in the cache of that branch. A write always replaces the old entry. -/
def compile : Tree A V R → (A → Option V) → Tree A V R
  | .halt r, _ => .halt r
  | .write a v k, s => compile k (put s a (some v))
  | .read a k, s =>
    match s a with
    | some v => compile (k v) s
    | none => .read a (fun v => compile (k v) (put s a (some v)))

theorem readOnly (t : Tree A V Bool) (s : A → Option V) : ReadOnly (compile t s) := by
  induction t generalizing s with
  | halt => simp [compile, ReadOnly]
  | write a v k ih => exact ih _
  | read a k ih =>
    rw [compile]
    cases s a with
    | some v => exact ih v s
    | none => exact fun v => ih v _

/-- The compiled run can spend the same budget, or any larger one. -/
theorem returns (m : Memory A V) {t : Tree A V R} {s : A → Option V} {r : R}
    {n l : ℕ} (hn : n ≤ l) (hr : (run n t (view m s)).answer = some r) :
    (run l (compile t s) m).answer = some r ∧
    (run l (compile t s) m).trace.Sublist (run n t (view m s)).trace := by
  induction n generalizing t s l with
  | zero =>
    cases t with
    | halt => cases l <;> exact ⟨hr, .slnil⟩
    | read | write => contradiction
  | succ n ih =>
    cases t with
    | halt => cases l <;> exact ⟨hr, .slnil⟩
    | write a v k =>
      simp only [run, Outcome.push, compile, ← view_put] at hr ⊢
      obtain ⟨h,hs⟩ := ih (Nat.le_of_succ_le hn) hr
      exact ⟨h,hs.cons _⟩
    | read a k =>
      rw [compile]
      simp only [run, Outcome.push] at hr ⊢
      cases ha : s a with
      | some v =>
        have he : view m s a = v := by simp [view, ha]
        rw [he] at hr ⊢
        obtain ⟨h,hs⟩ := ih (Nat.le_of_succ_le hn) hr
        exact ⟨h,hs.cons _⟩
      | none =>
        have he : view m s a = m a := by simp [view, ha]
        rw [he] at hr ⊢
        cases l with
        | zero => omega
        | succ l =>
          have hh := ih (s := put s a (some (m a))) (t := k (m a))
            (Nat.le_of_succ_le_succ hn) (by rw [view_fill m s a ha]; exact hr)
          rw [view_fill m s a ha] at hh
          exact ⟨hh.1,hh.2.cons₂ _⟩

/-- Even a truncated compiled trace has no duplicate address and can only
request addresses that were absent at entry. -/
theorem fresh (m : Memory A V) (t : Tree A V R) (s : A → Option V) (l : ℕ) :
    let p := (run l (compile t s) m).trace.map Event.address
    p.Nodup ∧ ∀ a ∈ p, s a = none := by
  induction t generalizing s l with
  | halt => simp [compile, run]
  | write a v k ih =>
    obtain ⟨nd,hs⟩ := ih (put s a (some v)) l
    refine ⟨nd,fun b hb => ?_⟩
    have he := hs b hb
    by_cases h : b = a
    · simp [put, h] at he
    · simpa [put, h] using he
  | read a k ih =>
    rw [compile]
    cases ha : s a with
    | some v => exact ih v s l
    | none =>
      cases l with
      | zero => simp [run]
      | succ l =>
        obtain ⟨nd,hs⟩ := ih (m a) (put s a (some (m a))) l
        simp only [run, Outcome.push, List.map_cons, Event.address, List.nodup_cons]
        refine ⟨⟨fun h => ?_,nd⟩, fun b hb => ?_⟩
        · have he := hs a h
          simp at he
        · rcases List.mem_cons.mp hb with rfl | h
          · exact ha
          · have he := hs b h
            by_cases hab : b = a
            · simp [put, hab] at he
            · simpa [put, hab] using he

theorem full_budget (n : ℕ) (t : Tree A V R) (m : Memory A V)
    (ht : (run n t m).answer = none) : (run n t m).trace.length = n := by
  induction n generalizing t m with
  | zero => exact Nat.eq_zero_of_le_zero (run_length_le _ _ _)
  | succ n ih =>
    cases t with
    | halt => contradiction
    | read a k => exact congrArg Nat.succ (ih (k (m a)) m ht)
    | write a v k => exact congrArg Nat.succ (ih k (put m a v) ht)

end PrivateCache

/-- The compiler receives the source program alone. -/
def compress (t : Tree A V R) := PrivateCache.compile t fun _ => none

theorem compress_readOnly (t : Tree A V Bool) : ReadOnly (compress t) :=
  PrivateCache.readOnly t _

theorem compress_returns {t : Tree A V R} {m : Memory A V} {n : ℕ} {r : R}
    (h : (run n t m).answer = some r) :
    (run n (compress t) m).answer = some r ∧
    (run n (compress t) m).trace.Sublist (run n t m).trace :=
  PrivateCache.returns m (s := fun _ => none) (t := t) le_rfl h

theorem compress_length_le (n : ℕ) (t : Tree A V R) (m : Memory A V) :
    (run n (compress t) m).trace.length ≤ (run n t m).trace.length := by
  cases h : (run n t m).answer with
  | none => rw [PrivateCache.full_budget n t m h]; exact run_length_le _ _ _
  | some r => exact (compress_returns h).2.length_le

theorem compress_nodup (n : ℕ) (t : Tree A V R) (m : Memory A V) :
    ((run n (compress t) m).trace.map Event.address).Nodup :=
  (PrivateCache.fresh m t (fun _ => none) n).1

namespace PrivateCache

/-- Stop at the source deadline before removing any probes. -/
def clip (finish : Option R → B) : ℕ → Tree A V R → Tree A V B
  | _, .halt r => .halt (finish (some r))
  | 0, .write .. | 0, .read .. => .halt (finish none)
  | n+1, .write a v k => .write a v (clip finish n k)
  | n+1, .read a k => .read a (fun v => clip finish n (k v))

theorem clip_spec (finish : Option R → B) (n : ℕ) (t : Tree A V R) (m : Memory A V) :
    run n (clip finish n t) m =
      ⟨(run n t m).trace, some (finish (run n t m).answer)⟩ := by
  induction n generalizing t m with
  | zero => cases t <;> rfl
  | succ n ih =>
    cases t with
    | halt => rfl
    | read | write => simp [clip, run, ih, Outcome.push]

end PrivateCache

/-- Choose `id` to retain the timeout symbol or a Boolean function to
implement the desired output on a timeout. -/
def compressCapped (finish : Option R → B) (n : ℕ) (t : Tree A V R) :=
  compress (PrivateCache.clip finish n t)

theorem compressCapped_readOnly (finish : Option R → Bool) (n : ℕ) (t : Tree A V R) :
    ReadOnly (compressCapped finish n t) := compress_readOnly _

theorem compressCapped_spec (finish : Option R → B) (n : ℕ) (t : Tree A V R)
    (m : Memory A V) :
    (run n (compressCapped finish n t) m).answer = some (finish (run n t m).answer) ∧
    (run n (compressCapped finish n t) m).trace.Sublist (run n t m).trace := by
  have hc := PrivateCache.clip_spec finish n t m
  have ha := compress_returns (congrArg Outcome.answer hc)
  rw [hc] at ha
  exact ha

end RangeParity.ReplayProgram
