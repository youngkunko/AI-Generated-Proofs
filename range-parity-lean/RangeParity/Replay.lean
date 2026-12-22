import Std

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
        rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.take_succ_cons]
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
