import Mathlib

namespace MixedPrecisionBlockJacobi

/-- Absorption of the computed-correction term uses only eta < 1. -/
theorem correction_absorption {C F η : ℝ} (hη : η < 1)
    (hC : C ≤ F + η * C) : C ≤ F / (1 - η) := by
  apply (le_div_iff₀ (sub_pos.mpr hη)).mpr
  nlinarith

/-- Algebraic identity used to recover exactly the source's coefficient. -/
theorem update_coefficient_identity {η us Q : ℝ} (hη : η < 1) :
    Q + (η + us) * (1 + Q) / (1 - η) =
      (η + us + (1 + us) * Q) / (1 - η) := by
  field_simp [ne_of_gt (sub_pos.mpr hη)]
  ring

/-- Geometric consequences, kept separate from the operation-level error
analysis. The recurrence here is a premise of this helper only. -/
theorem error_recurrence_consequences (E : ℕ → ℝ) (a b : ℝ)
    (hE : ∀ k, 0 ≤ E k) (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hstep : ∀ k, E (k + 1) ≤ a * E k + b) :
    (∀ k, E k ≤ a ^ k * E 0 + (1 - a ^ k) / (1 - a) * b) ∧
      Filter.limsup E Filter.atTop ≤ b / (1 - a) := by
  have hden : 1 - a ≠ 0 := ne_of_gt (sub_pos.mpr ha1)
  have hbound : ∀ k, E k ≤ a ^ k * E 0 + (1 - a ^ k) / (1 - a) * b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        E (k + 1) ≤ a * E k + b := hstep k
        _ ≤ a * (a ^ k * E 0 + (1 - a ^ k) / (1 - a) * b) + b :=
          by simpa [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left ih ha0) b
        _ = a ^ (k + 1) * E 0 + (1 - a ^ (k + 1)) / (1 - a) * b := by
          rw [pow_succ]
          field_simp [hden]
          ring
  refine ⟨hbound, ?_⟩
  have hp : Filter.Tendsto (fun k : ℕ => a ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  have ht : Filter.Tendsto
      (fun k : ℕ => a ^ k * E 0 + (1 - a ^ k) / (1 - a) * b)
      Filter.atTop (nhds (b / (1 - a))) := by
    convert (hp.mul_const (E 0)).add
      (((tendsto_const_nhds.sub hp).div_const (1 - a)).mul_const b) using 1
    simp [div_eq_mul_inv, mul_comm]
  calc
    Filter.limsup E Filter.atTop ≤ Filter.limsup
        (fun k : ℕ => a ^ k * E 0 + (1 - a ^ k) / (1 - a) * b) Filter.atTop :=
      Filter.limsup_le_limsup (Filter.Eventually.of_forall hbound)
        (Filter.isCoboundedUnder_le_of_le Filter.atTop hE) ht.isBoundedUnder_le
    _ = b / (1 - a) := ht.limsup_eq

end MixedPrecisionBlockJacobi
