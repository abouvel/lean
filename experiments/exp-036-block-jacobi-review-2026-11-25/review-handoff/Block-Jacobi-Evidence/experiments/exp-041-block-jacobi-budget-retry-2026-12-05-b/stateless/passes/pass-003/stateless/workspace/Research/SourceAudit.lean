import Research.Constructions

/-! Independent audit: SPD and the local relative rounding model do not imply
successful execution of the supplied Cholesky implementation. This does not
refute the target theorem, which explicitly assumes successful execution. -/
namespace MixedPrecisionBlockJacobi.SourceAudit

noncomputable def auditArithmetic : Arithmetic (1 / 100 : ℝ) where
  round site z := if site = [0, 0, 0, 1] then z * (99 / 100) else z
  relative_error site z := by
    by_cases h : site = [0, 0, 0, 1]
    · refine ⟨-1 / 100, ?_, ?_⟩
      · norm_num
      · simp only [if_pos h]
        ring
    · refine ⟨0, ?_, ?_⟩
      · norm_num
      · simp [h]

noncomputable def auditMatrix : Mat 2 := !![1, 1; 1, (10001 / 10000 : ℝ)]

theorem auditMatrix_posDef : auditMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [auditMatrix, Matrix.conjTranspose_apply]
  · intro v hv
    have hn : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push_neg at h
      apply hv
      ext i
      fin_cases i <;> simp [h]
    simp only [auditMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_trivial, one_mul]
    rcases hn with h | h
    · have hsq := sq_nonneg (v 0 + v 1)
      have hs1 := sq_nonneg (v 1)
      have hs0 := sq_pos_of_ne_zero h
      nlinarith
    · have hsq := sq_nonneg (v 0 + v 1)
      have hs1 := sq_pos_of_ne_zero h
      nlinarith

/-- The second pivot is negative even though the exact input is SPD. -/
theorem audit_negative_pivot :
    (10001 / 10000 : ℝ) - (100 / 99) * (100 / 99) < 0 := by norm_num

/-- The failure occurs in the unchanged supplied algorithm, with a valid
`Arithmetic` contract and with `(T + 1) * uc < 1`. -/
theorem audit_computedCholesky_failure :
    computedCholesky auditArithmetic [0, 0] auditMatrix = none := by
  norm_num [computedCholesky, List.finRange, List.ofFn_succ, choleskyRow,
    subtractProducts, roundedSum, auditArithmetic, auditMatrix, Matrix.of_apply]

theorem audit_no_computed_factor :
    ¬ ∃ R, computedCholesky auditArithmetic [0, 0] auditMatrix = some R := by
  simp [audit_computedCholesky_failure]

theorem audit_gamma_condition : ((2 + 1 : ℕ) : ℝ) * (1 / 100) < 1 := by norm_num

/-- The failure example satisfies the mixed-precision and tile-gamma restrictions
with solution precision 1/10000 and tile size one. Successful factorization is
therefore an independent execution condition, not a consequence of those
restrictions and positive definiteness. -/
theorem audit_mixed_precision_conditions :
    (0 : ℝ) ≤ 1 / 10000 ∧ (1 / 10000 : ℝ) < 1 / 100 ∧
      (1 : ℕ) ∣ 2 ∧
      ((1 + 2 / 1 - 1 : ℕ) : ℝ) * (1 / 10000) < 1 ∧
      ((2 + 1 : ℕ) : ℝ) * (1 / 100) < 1 := by
  norm_num

/-- A checked obstruction to reading the original statement as guaranteeing
successful execution for every SPD block. This does not negate the conditional
error estimate in Submission.lean. -/
theorem not_all_spd_factorizations_succeed :
    ¬ (∀ D : Mat 2, D.PosDef →
      ∃ R, computedCholesky auditArithmetic [0, 0] D = some R) := by
  intro h
  exact audit_no_computed_factor (h auditMatrix auditMatrix_posDef)

end MixedPrecisionBlockJacobi.SourceAudit
