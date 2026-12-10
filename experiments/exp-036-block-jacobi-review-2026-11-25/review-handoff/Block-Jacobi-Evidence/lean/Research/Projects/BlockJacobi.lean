import Mathlib

/-! # Assembling the block Jacobi correction

The backward-error equations for the individual Cholesky solves give one
backward-error equation in the original coordinates of the Jacobi iteration.
-/

namespace Research.BlockJacobi

open scoped BigOperators

noncomputable section

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Assemble equal-sized blocks using the original coordinate layout. -/
def assembleBlocks {n B T : ℕ} (layout : Fin n ≃ Fin B × Fin T)
    (blocks : Fin B → Mat T) : Mat n :=
  let index := layout.trans (Equiv.prodComm (Fin B) (Fin T))
  (Matrix.blockDiagonal blocks).submatrix index index

theorem assembleBlocks_apply {n B T : ℕ} (layout : Fin n ≃ Fin B × Fin T)
    (blocks : Fin B → Mat T) (i j : Fin n) :
    assembleBlocks layout blocks i j =
      if (layout i).1 = (layout j).1 then blocks (layout i).1 (layout i).2 (layout j).2
      else 0 := rfl

private theorem assembleBlocks_mulVec {n B T : ℕ} (layout : Fin n ≃ Fin B × Fin T)
    (blocks : Fin B → Mat T) (v : Vec n) (i : Fin n) :
    (assembleBlocks layout blocks).mulVec v i =
      (blocks (layout i).1).mulVec (fun j => v (layout.symm ((layout i).1, j))) (layout i).2 := by
  simp only [Matrix.mulVec, dotProduct, assembleBlocks_apply]
  let term : Fin B × Fin T → ℝ := fun p =>
    (if (layout i).1 = p.1 then blocks (layout i).1 (layout i).2 p.2 else 0) * v (layout.symm p)
  convert layout.sum_comp term using 1
  · simp [term]
  · rw [Fintype.sum_prod_type]
    simp [term, ite_mul, eq_comm]

private theorem assembleBlocks_add {n B T : ℕ} (layout : Fin n ≃ Fin B × Fin T)
    (A D : Fin B → Mat T) :
    assembleBlocks layout A + assembleBlocks layout D =
      assembleBlocks layout (fun k => A k + D k) := by
  ext i j
  simp only [Matrix.add_apply, assembleBlocks_apply]
  split_ifs <;> simp

/-- The entrywise absolute product of the assembled factors is itself block diagonal. -/
private theorem assembleBlocks_abs_factor_product {n B T : ℕ}
    (layout : Fin n ≃ Fin B × Fin T) (R : Fin B → Mat T) :
    let Rhat := assembleBlocks layout R
    Rhat.transpose.map abs * Rhat.map abs =
      assembleBlocks layout (fun k => (R k).transpose.map abs * (R k).map abs) := by
  let index := layout.trans (Equiv.prodComm (Fin B) (Fin T))
  change ((Matrix.blockDiagonal R).submatrix index index).transpose.map abs *
    ((Matrix.blockDiagonal R).submatrix index index).map abs = _
  rw [Matrix.transpose_submatrix, Matrix.blockDiagonal_transpose]
  change ((Matrix.blockDiagonal (fun k => (R k).transpose)).map abs).submatrix index index *
    ((Matrix.blockDiagonal R).map abs).submatrix index index = _
  rw [Matrix.blockDiagonal_map _ _ (abs_zero : |(0 : ℝ)| = 0),
    Matrix.blockDiagonal_map _ _ (abs_zero : |(0 : ℝ)| = 0),
    Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  rfl

/-- Local Cholesky solve backward errors can be assembled without enlarging
the per-block error coefficient. Both the correction and its right-hand side
are expressed in the original coordinates. -/
theorem correction_backward_error {n B T : ℕ} (layout : Fin n ≃ Fin B × Fin T)
    (blocks R : Fin B → Mat T) (rhs correction : Vec n) (coeff : ℝ)
    (hsolve : ∀ k, ∃ Δ : Mat T,
      (blocks k + Δ).mulVec (fun j => correction (layout.symm (k, j))) =
        (fun j => rhs (layout.symm (k, j))) ∧
      ∀ i j, |Δ i j| ≤ coeff * ((R k).transpose.map abs * (R k).map abs) i j) :
    let D := assembleBlocks layout blocks
    let Rhat := assembleBlocks layout R
    ∃ Δ : Mat n, (D + Δ).mulVec correction = rhs ∧
      ∀ i j, |Δ i j| ≤ coeff * (Rhat.transpose.map abs * Rhat.map abs) i j := by
  choose Δ hEq hBound using hsolve
  refine ⟨assembleBlocks layout Δ, ?_, ?_⟩
  · funext i
    rw [assembleBlocks_add, assembleBlocks_mulVec, hEq]
    simp
  · intro i j
    rw [assembleBlocks_abs_factor_product, assembleBlocks_apply, assembleBlocks_apply]
    split_ifs
    · exact hBound _ _ _
    · simp

end

end Research.BlockJacobi
