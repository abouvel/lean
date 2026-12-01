import Mathlib

/-!
Executable allocation policies for the three customers in source.txt.
Statement handoff: initial statements; no /spec/feedback.json was supplied,
so there are no feedback-driven statement revisions.
-/
namespace Research.GPU

/-- Coordinates are in the fixed tie-breaking order A, B, C. -/
inductive Customer where
  | A | B | C
  deriving DecidableEq, Repr

/-- Used both for integer weights and for allocation counts. -/
structure Triple where
  A : ℕ
  B : ℕ
  C : ℕ
  deriving DecidableEq, Repr

def Triple.get (t : Triple) : Customer → ℕ
  | .A => t.A
  | .B => t.B
  | .C => t.C

def Customer.index : Customer → ℕ
  | .A => 0
  | .B => 1
  | .C => 2

def Triple.total (t : Triple) : ℕ := t.A + t.B + t.C

def PositiveWeights (w : Triple) : Prop := 0 < w.A ∧ 0 < w.B ∧ 0 < w.C

/-- Integer parts of the three quotas. -/
def quotaBases (w : Triple) (n : ℕ) : Triple :=
  ⟨n * w.A / w.total, n * w.B / w.total, n * w.C / w.total⟩

/-- Integer remainders, with common denominator `w.total`. -/
def quotaRemainders (w : Triple) (n : ℕ) : Triple :=
  ⟨n * w.A % w.total, n * w.B % w.total, n * w.C % w.total⟩

def leftover (w : Triple) (n : ℕ) : ℕ := n - (quotaBases w n).total

/-- The number of customers preceding a customer in decreasing remainder
order, breaking ties by A, B, C. Each rank lies in {0,1,2}. -/
def remainderRank (r : Triple) : Customer → ℕ
  | .A => (if r.B > r.A then 1 else 0) + (if r.C > r.A then 1 else 0)
  | .B => (if r.A ≥ r.B then 1 else 0) + (if r.C > r.B then 1 else 0)
  | .C => (if r.A ≥ r.C then 1 else 0) + (if r.B ≥ r.C then 1 else 0)

/-- Current policy: each coordinate gets its quota base and at most one extra,
exactly when its rank is less than the number of leftover GPUs. -/
def largestRemainder (w : Triple) (n : ℕ) : Triple :=
  let b := quotaBases w n
  let r := quotaRemainders w n
  let l := leftover w n
  ⟨b.A + (if remainderRank r .A < l then 1 else 0),
   b.B + (if remainderRank r .B < l then 1 else 0),
   b.C + (if remainderRank r .C < l then 1 else 0)⟩

/-- Exact rational priority used to specify correctness of the integer selector. -/
def priority (w g : Triple) (i : Customer) : ℚ :=
  (w.get i : ℚ) / (2 * (g.get i : ℚ) + 1)

/-- Exact comparison by cross multiplication. Denominators are positive. -/
def priorityGE (w g : Triple) (i j : Customer) : Prop :=
  w.get i * (2 * g.get j + 1) ≥ w.get j * (2 * g.get i + 1)

instance (w g : Triple) (i j : Customer) : Decidable (priorityGE w g i j) :=
  inferInstanceAs (Decidable (_ ≥ _))

/-- Tournament in priority order: an equality retains the earlier customer. -/
def selectCustomer (w g : Triple) : Customer :=
  let first := if priorityGE w g .A .B then Customer.A else Customer.B
  if priorityGE w g first .C then first else Customer.C

def award (g : Triple) : Customer → Triple
  | .A => ⟨g.A + 1, g.B, g.C⟩
  | .B => ⟨g.A, g.B + 1, g.C⟩
  | .C => ⟨g.A, g.B, g.C + 1⟩

/-- One executable step of the proposed policy. -/
def sequentialStep (w g : Triple) : Triple := award g (selectCustomer w g)

/-- Proposed policy, computed from the empty allocation by repeated exact steps. -/
def sequentialAllocation (w : Triple) : ℕ → Triple
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => sequentialStep w (sequentialAllocation w n)

/-- Concrete weights that an engineer can use to replay the failure. -/
def exampleWeights : Triple := ⟨5, 3, 1⟩

/-- Cross multiplication agrees with comparison of the intended rational scores. -/
theorem priorityGE_iff (w g : Triple) (i j : Customer) :
    priorityGE w g i j ↔ priority w g j ≤ priority w g i := by
  unfold priorityGE priority
  have hi : (0 : ℚ) < 2 * (g.get i : ℚ) + 1 := by positivity
  have hj : (0 : ℚ) < 2 * (g.get j : ℚ) + 1 := by positivity
  rw [div_le_div_iff₀ hj hi]
  exact_mod_cast Iff.rfl

/-- The executable selector maximizes the exact rational priority and selects
A before B before C among all tied maximizers. -/
theorem selectCustomer_correct (w g : Triple) :
    (∀ i : Customer, priority w g i ≤ priority w g (selectCustomer w g)) ∧
    (∀ i : Customer, priority w g i = priority w g (selectCustomer w g) →
      (selectCustomer w g).index ≤ i.index) := by
  by_cases hAB : priorityGE w g .A .B <;>
    by_cases hAC : priorityGE w g .A .C <;>
    by_cases hBC : priorityGE w g .B .C
  all_goals
    simp only [selectCustomer, hAB, hAC, hBC, ↓reduceIte]
    simp only [priorityGE_iff, not_le] at hAB hAC hBC
    constructor
    · intro i
      cases i <;> (first | exact le_rfl | linarith)
    · intro i heq
      cases i <;> norm_num [Customer.index] <;> linarith

/-- The full concrete arithmetic, complete policy outputs, and loss to C.
The strict remainder orders imply pairwise distinctness at both capacities. -/
theorem largestRemainder_counterexample :
    PositiveWeights exampleWeights ∧
    exampleWeights.total = 9 ∧
    quotaBases exampleWeights 4 = ⟨2, 1, 0⟩ ∧
    quotaBases exampleWeights 5 = ⟨2, 1, 0⟩ ∧
    quotaRemainders exampleWeights 4 = ⟨2, 3, 4⟩ ∧
    quotaRemainders exampleWeights 5 = ⟨7, 6, 5⟩ ∧
    leftover exampleWeights 4 = 1 ∧
    leftover exampleWeights 5 = 2 ∧
    (quotaRemainders exampleWeights 4).A < (quotaRemainders exampleWeights 4).B ∧
    (quotaRemainders exampleWeights 4).B < (quotaRemainders exampleWeights 4).C ∧
    (quotaRemainders exampleWeights 5).C < (quotaRemainders exampleWeights 5).B ∧
    (quotaRemainders exampleWeights 5).B < (quotaRemainders exampleWeights 5).A ∧
    largestRemainder exampleWeights 4 = ⟨2, 1, 1⟩ ∧
    largestRemainder exampleWeights 5 = ⟨3, 2, 0⟩ ∧
    (largestRemainder exampleWeights 4).C = 1 ∧
    (largestRemainder exampleWeights 5).C = 0 ∧
    (largestRemainder exampleWeights 5).C < (largestRemainder exampleWeights 4).C := by
  unfold PositiveWeights
  decide

/-- Each actual step adds exactly one GPU and never decreases a coordinate. -/
theorem sequentialStep_invariants (w g : Triple) :
    (sequentialStep w g).total = g.total + 1 ∧
    (∀ i : Customer, g.get i ≤ (sequentialStep w g).get i) := by
  unfold sequentialStep
  cases selectCustomer w g <;>
    simp [award, Triple.total, Triple.get, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  all_goals intro i; cases i <;> simp [Triple.get]

/-- For arbitrary fixed positive integer weights and every natural capacity,
the executable proposed policy allocates the whole pool and no customer loses
a GPU when the pool increases by one. -/
theorem sequentialAllocation_guarantees
    (w : Triple) (hA : 0 < w.A) (hB : 0 < w.B) (hC : 0 < w.C) (n : ℕ) :
    (sequentialAllocation w n).total = n ∧
    (sequentialAllocation w n).A ≤ (sequentialAllocation w (n + 1)).A ∧
    (sequentialAllocation w n).B ≤ (sequentialAllocation w (n + 1)).B ∧
    (sequentialAllocation w n).C ≤ (sequentialAllocation w (n + 1)).C := by
  have total_eq : ∀ k, (sequentialAllocation w k).total = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sequentialAllocation, (sequentialStep_invariants w _).1, ih]
  refine ⟨total_eq n, ?_, ?_, ?_⟩
  · exact (sequentialStep_invariants w (sequentialAllocation w n)).2 .A
  · exact (sequentialStep_invariants w (sequentialAllocation w n)).2 .B
  · exact (sequentialStep_invariants w (sequentialAllocation w n)).2 .C

end Research.GPU
