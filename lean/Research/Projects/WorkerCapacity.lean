import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic.NormNum

namespace Research.WorkerCapacity

/-- All jobs have the same size. Each worker offers exactly capacity slots. -/
def MeetsSpec (workers : ℕ → ℕ → ℕ) : Prop :=
  ∀ jobs capacity, 0 < capacity →
    jobs ≤ capacity * workers jobs capacity ∧
    ∀ n, jobs ≤ capacity * n → workers jobs capacity ≤ n

def roundDown (jobs capacity : ℕ) : ℕ := jobs / capacity

def roundUp (jobs capacity : ℕ) : ℕ := (jobs + capacity - 1) / capacity

theorem roundDown_refuted : ¬ MeetsSpec roundDown := by
  intro h
  have enough := (h 10 4 (by decide)).1
  norm_num [roundDown] at enough

theorem roundUp_verified : MeetsSpec roundUp := by
  intro jobs capacity positive
  have fits (n : ℕ) : roundUp jobs capacity ≤ n ↔ jobs ≤ capacity * n :=
    ceilDiv_le_iff_le_mul positive
  exact ⟨(fits _).1 le_rfl, fun n h => (fits n).2 h⟩

end Research.WorkerCapacity
