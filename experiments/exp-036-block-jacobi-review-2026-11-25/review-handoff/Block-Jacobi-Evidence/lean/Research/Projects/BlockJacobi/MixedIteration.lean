import Research.Projects.BlockJacobi.Residual
import Research.Projects.BlockJacobi.CholeskySolve
import Research.Projects.BlockJacobi

namespace MixedPrecisionBlockJacobi

open Research.BlockJacobi (assembleBlocks correction_backward_error)
open Research.CholeskySolve (SolveTrace cholesky_solve)

noncomputable section

/-- One successful step, with the actual matvec, residual, converted right-hand
side, Cholesky substitutions and rounded update linked in original coordinates.
The local solve trace contains only elementary operation equations. -/
structure Step {n B T : ℕ} (layout : Fin n ≃ Fin B × Fin T) (S : ℕ)
    (s t : ℝ) (blocks factors : Fin B → Mat T) (A : Mat n) (b v next : Vec n) where
  matvec : BlockMatrixVector.RoundingTrace n
  matvec_valid : matvec.Valid n S s
  ds : Vec n
  dc : Vec n
  du : Vec n
  sub_valid : ∀ i, |ds i| ≤ s
  cast_valid : ∀ i, |dc i| ≤ t
  add_valid : ∀ i, |du i| ≤ s
  correction : Vec n
  intermediate : Fin B → Vec T
  solve : ∀ k, SolveTrace t (blocks k)
    (fun j => converted b (BlockMatrixVector.computed A v S matvec) ds dc (layout.symm (k,j)))
    (factors k) (intermediate k) (fun j => correction (layout.symm (k,j)))
  update : ∀ i, next i = (v i + correction i) * (1 + du i)

lemma assembled_det_unit {n B T : ℕ} (layout : Fin n ≃ Fin B × Fin T)
    (blocks : Fin B → Mat T) (h : ∀ k, (blocks k).PosDef) :
    IsUnit (assembleBlocks layout blocks).det := by
  simp only [assembleBlocks, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (h k).isUnit).ne_zero

lemma step_backward_error {n B T S : ℕ} {layout : Fin n ≃ Fin B × Fin T}
    {blocks factors : Fin B → Mat T} {A : Mat n} {b v next : Vec n} {s t : ℝ}
    (step : Step layout S s t blocks factors A b v next)
    (ht : 0 ≤ t) (hsmall : ((T + 1 : ℕ) : ℝ) * t < 1) (hSPD : ∀ k, (blocks k).PosDef) :
    let rhs := converted b (BlockMatrixVector.computed A v S step.matvec) step.ds step.dc
    let D := assembleBlocks layout blocks
    let R := assembleBlocks layout factors
    ∃ Δ : Mat n, (D + Δ).mulVec step.correction = rhs ∧
      ∀ i j, |Δ i j| ≤ c₂ T t * (matrixAbs R.transpose * matrixAbs R) i j := by
  apply correction_backward_error layout blocks factors
  intro k
  have hsym : (blocks k).transpose = blocks k := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hSPD k).isHermitian.eq
  obtain ⟨Δ, heq, h₁, h₂⟩ := cholesky_solve t _ _ _ _ _ ht hsmall (hSPD k) hsym (step.solve k)
  refine ⟨Δ, heq, fun i j => (h₁ i j).trans ?_⟩
  simpa only [c₂, gamma, Research.CholeskySolve.gamma, add_comm] using h₂ i j

lemma full_tile_count {n S : ℕ} (hS : 0 < S) (hdiv : S ∣ n) :
    BlockMatrixVector.errorCount n S = S + n / S - 1 := by
  unfold BlockMatrixVector.errorCount BlockMatrixVector.blockCount
  rw [show n + S - 1 = n + (S - 1) by omega, Nat.add_div_of_dvd_right hdiv,
    Nat.div_eq_of_lt (show S - 1 < S by omega), Nat.add_zero]

lemma feedback_bound {n T : ℕ} {t : ℝ} (D R Δ : Mat n) (c : Vec n)
    (hΔ : ∀ i j, |Δ i j| ≤ c₂ T t * (matrixAbs R.transpose * matrixAbs R) i j) :
    vectorInf ((D⁻¹ * Δ).mulVec c) ≤ eta T t D R * vectorInf c := by
  apply (vectorInf_mulVec_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (vectorInf_nonneg _)
  apply matrixInf_le _ (matrixInf_nonneg _)
  intro i
  exact (Finset.sum_le_sum fun j _ => (inverse_perturbation_majorant D R Δ hΔ i j).trans
    (le_abs_self _)).trans (rowSum_le_matrixInf _ i)

/-- Cancellation occurs before taking norms. This yields q = ‖D⁻¹ N‖∞ even
when the error in the block solve is nonzero. -/
lemma correction_identity {n : ℕ} (D N Δ : Mat n) (c e rhs : Vec n)
    (hunit : IsUnit D.det) (hsolve : (D + Δ).mulVec c = rhs) :
    e + c = -(D⁻¹ * N).mulVec e + D⁻¹.mulVec (rhs + (D + N).mulVec e) -
      (D⁻¹ * Δ).mulVec c := by
  rw [← hsolve]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul D hunit, Matrix.one_mulVec]
  abel

theorem mixed_step {n B T S : ℕ} (layout : Fin n ≃ Fin B × Fin T)
    (hS : 0 < S) (hdiv : S ∣ n) (blocks factors : Fin B → Mat T)
    (hSPD : ∀ k, (blocks k).PosDef) (A N : Mat n)
    (hA : A = assembleBlocks layout blocks + N) (b x v next : Vec n)
    (hx : A.mulVec x = b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hg : ((S + n / S - 1 : ℕ) : ℝ) * s < 1) (hf : ((T + 1 : ℕ) : ℝ) * t < 1)
    (step : Step layout S s t blocks factors A b v next)
    (heta : eta T t (assembleBlocks layout blocks) (assembleBlocks layout factors) < 1) :
    let D := assembleBlocks layout blocks
    let R := assembleBlocks layout factors
    vectorInf (next - x) ≤ alpha T S s t D N A R * vectorInf (v - x) + beta T S s t D A R x b := by
  let D := assembleBlocks layout blocks
  let R := assembleBlocks layout factors
  let c := step.correction
  let e := v - x
  let z := BlockMatrixVector.computed A v S step.matvec
  let rhs := converted b z step.ds step.dc
  have hcount := full_tile_count hS hdiv
  obtain ⟨ΔA, hz, hΔA⟩ := BlockMatrixVector.block_matrix_vector_product A v s step.matvec
    hS hs step.matvec_valid (by simpa only [hcount] using hg)
  rw [hcount] at hΔA
  have hw := converted_residual_bound D⁻¹ A ΔA b x v z step.ds step.dc hs ht hg hx hz hΔA
    step.sub_valid step.cast_valid
  obtain ⟨Δ, heq, hΔ⟩ := step_backward_error step ht hf hSPD
  have hfb := feedback_bound D R Δ c hΔ
  have hid := correction_identity D N Δ c e rhs (assembled_det_unit layout blocks hSPD) heq
  change A = D + N at hA
  rw [← hA] at hid
  let E := vectorInf e
  let X := vectorInf v
  let C := vectorInf c
  let F := (1 + t) * (s * (matrixInf D⁻¹ * vectorInf b) + c₁ n S s * p D A * X)
  change vectorInf (D⁻¹.mulVec (rhs + A.mulVec e)) ≤ t * p D A * E + F at hw
  have hq : vectorInf ((D⁻¹ * N).mulVec e) ≤ q D N * E := vectorInf_mulVec_le _ _
  have hbase : vectorInf (e + c) ≤ (q D N + t * p D A) * E + F + eta T t D R * C := by
    rw [hid]
    apply (vectorInf_sub_le _ _).trans
    have hadd := vectorInf_add_le (-(D⁻¹ * N).mulVec e) (D⁻¹.mulVec (rhs + A.mulVec e))
    rw [vectorInf_neg] at hadd
    linarith only [hadd, hq, hw, hfb]
  have hC : C ≤ (1 + q D N + t * p D A) * E + F + eta T t D R * C := by
    have h := vectorInf_sub_le (e + c) e
    rw [add_sub_cancel_left] at h
    linarith only [h, hbase]
  let du : Vec n := fun i => step.du i * (v + c) i
  have herr : next - x = e + c + du := by
    funext i
    simp only [du, e, c, Pi.sub_apply, Pi.add_apply, step.update]
    ring
  have hu := scaled_vector_bound step.du (v + c) hs step.add_valid
  have hupdate : vectorInf (next - x) ≤ (q D N + t * p D A) * E + F + s * X +
      (eta T t D R + s) * C := by
    rw [herr]
    apply (vectorInf_add_le _ _).trans
    have hdu : vectorInf du ≤ s * (X + C) :=
      hu.trans (mul_le_mul_of_nonneg_left (vectorInf_add_le v c) hs)
    linarith only [hbase, hdu]
  have hX : X ≤ vectorInf x + E := by
    have h := vectorInf_add_le x (v - x)
    rwa [add_sub_cancel] at h
  have result := one_step_norm_algebra hs ht (c₁_nonneg hs hg) (matrixInf_nonneg _)
    (matrixInf_nonneg _) heta hX hC hupdate
  simpa only [alpha, beta, p, eta, E, e, D, R, mul_assoc, add_assoc] using result

/-- Main manuscript theorem for every successful sequence of elementary operation
traces, with the finite-time estimate and the asymptotic error floor. -/
theorem mixed_precision_update_form_block_jacobi_in_floating_point_arithmetic
    {n B T S : ℕ} (layout : Fin n ≃ Fin B × Fin T) (hS : 0 < S) (hdiv : S ∣ n)
    (blocks factors : Fin B → Mat T) (hSPD : ∀ k, (blocks k).PosDef)
    (A N : Mat n) (hA : A = assembleBlocks layout blocks + N) (b x : Vec n)
    (hx : A.mulVec x = b) (s t : ℝ) (hs : 0 ≤ s) (hprec : s < t)
    (hg : ((S + n / S - 1 : ℕ) : ℝ) * s < 1) (hf : ((T + 1 : ℕ) : ℝ) * t < 1)
    (v : ℕ → Vec n) (steps : ∀ k, Step layout S s t blocks factors A b (v k) (v (k+1)))
    (heta : eta T t (assembleBlocks layout blocks) (assembleBlocks layout factors) < 1) :
    let D := assembleBlocks layout blocks
    let R := assembleBlocks layout factors
    let a := alpha T S s t D N A R
    let z := beta T S s t D A R x b
    let E := fun k => vectorInf (v k - x)
    (∀ k, E (k+1) ≤ a * E k + z) ∧
      (a < 1 → (∀ k, E k ≤ a^k * E 0 + (1 - a^k) / (1 - a) * z) ∧
        Filter.limsup E Filter.atTop ≤ z / (1 - a)) := by
  dsimp only
  have ht := hs.trans hprec.le
  have hstep k := mixed_step layout hS hdiv blocks factors hSPD A N hA b x _ _ hx hs ht hg hf
    (steps k) heta
  have ha := alpha_nonneg _ N A _ hs ht hg heta
  exact ⟨hstep, fun h => ⟨affine_recurrence_bound _ ha h hstep,
    affine_recurrence_limsup _ ha h (fun _ => vectorInf_nonneg _) hstep⟩⟩

end
end MixedPrecisionBlockJacobi
