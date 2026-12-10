import Research.Projects.BlockJacobi.Bounds

namespace MixedPrecisionBlockJacobi

open scoped Matrix.Norms.Operator

lemma matrixInf_eq_opNorm {n : ℕ} (A : Mat n) : matrixInf A = ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  unfold matrixInf
  congr 1
  apply Finset.sup_congr rfl
  intro i _
  apply NNReal.eq
  simp [Finset.sum_nonneg, Real.norm_eq_abs]

/-- The Neumann inverse is order preserving, and its maximum absolute row sum
is bounded by the same denominator used in the scalar recurrence. -/
theorem resolvent_bounds {n : ℕ} (M : Mat n) (hM : ∀ i j, 0 ≤ M i j) (hs : matrixInf M < 1) :
    IsUnit (1 - M).det ∧ (∀ i j, 0 ≤ (1 - M)⁻¹ i j) ∧
      matrixInf (1 - M)⁻¹ ≤ 1 / (1 - matrixInf M) := by
  have hn : ‖M‖ < 1 := by rwa [← matrixInf_eq_opNorm]
  have hsum := hasSum_geom_series_inverse M hn
  rw [← Matrix.nonsing_inv_eq_ringInverse] at hsum
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_norm_lt_one hn), ?_, ?_⟩
  · intro i j
    have h := ((continuous_id.matrix_elem i j).continuousAt.tendsto.comp hsum)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds h
    intro s
    simpa [Matrix.sum_apply] using Finset.sum_nonneg
      (s := s) (fun k _ => Matrix.pow_apply_nonneg hM k i j)
  · rcases isEmpty_or_nonempty (Fin n) with hempty | hnonempty
    · have hz (Q : Mat n) : matrixInf Q = 0 := by simp [matrixInf]
      simp [hz]
    · have hone : ‖(1 : Mat n)‖ = 1 := Matrix.linfty_opNormOneClass.norm_one
      have h := tsum_geometric_le_of_norm_lt_one M hn
      rw [hsum.tsum_eq, hone, sub_self, zero_add] at h
      simpa only [matrixInf_eq_opNorm, one_div] using h

lemma mulVec_mono {n : ℕ} {M : Mat n} (hM : ∀ i j, 0 ≤ M i j) {a b : Vec n} (hab : a ≤ b) :
    M.mulVec a ≤ M.mulVec b := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (hM i j)

theorem absorb_componentwise {n : ℕ} (M : Mat n) (hM : ∀ i j, 0 ≤ M i j)
    (hs : matrixInf M < 1) (a b : Vec n) (h : a ≤ b + M.mulVec a) :
    a ≤ (1 - M)⁻¹.mulVec b := by
  obtain ⟨hunit, hpos, _⟩ := resolvent_bounds M hM hs
  have h' : (1 - M).mulVec a ≤ b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_le_iff_le_add.mpr h
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] using
    mulVec_mono hpos h'

end MixedPrecisionBlockJacobi
