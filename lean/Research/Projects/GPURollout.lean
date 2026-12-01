import Research.Projects.GPUAllocation

namespace Research.GPU

/-- Keep the incumbent allocation and use the weighted rule for each new GPU. -/
def growPool (weights incumbent : Triple) : ℕ → Triple
  | 0 => incumbent
  | k + 1 => sequentialStep weights (growPool weights incumbent k)

/-- After k additions the pool has grown by exactly k, and each next addition
    preserves every team's previous count. This holds for any incumbent split. -/
theorem growPool_guarantee (w initial : Triple) (k : ℕ) :
    (growPool w initial k).total = initial.total + k ∧
    ∀ i : Customer, (growPool w initial k).get i ≤ (growPool w initial (k+1)).get i := by
  constructor
  · induction k with
    | zero => rfl
    | succ k ih =>
      simp only [growPool, (sequentialStep_invariants w (growPool w initial k)).1, ih,
        Nat.add_assoc]
  · exact (sequentialStep_invariants w (growPool w initial k)).2

/-- The old and repaired runs start with the same four live assignments. -/
theorem live_fifth_gpu :
    largestRemainder exampleWeights 4 = ⟨2, 1, 1⟩ ∧
    largestRemainder exampleWeights 5 = ⟨3, 2, 0⟩ ∧
    growPool exampleWeights (largestRemainder exampleWeights 4) 1 = ⟨3, 1, 1⟩ := by
  decide

end Research.GPU
