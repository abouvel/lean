import Research.Projects.BlockJacobi.MixedIteration

namespace MixedPrecisionBlockJacobi
namespace CorrectionExample

open Research.CholeskySolve
open Research.BlockJacobi (assembleBlocks)
open scoped Topology
noncomputable section

abbrev ones : Vec 1 := fun _ => 1
abbrev blocks : Fin 1 → Mat 1 := fun _ => 1
def layout : Fin 1 ≃ Fin 1 × Fin 1 where
  toFun _ := (0, 0)
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
private def products : BlockMatrixVector.RoundingTrace 1 where
  mulError := fun _ _ _ => 1/1024
  blockAddError := fun _ _ _ => 0
  outerAddError := fun _ _ => 0

private lemma diagonal_one : assembleBlocks layout blocks = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [Research.BlockJacobi.assembleBlocks_apply, blocks]

private lemma empty_update (v : ℝ) : UpdateTrace (1/256) v 1 [] v := by
  refine ⟨one_ne_zero, v, by simp [ResidualTrace], 0, by norm_num, by simp⟩

/-- The iterate stays at the exact solution, while the erroneous matvec yields
the same nonzero correction at every step. All errors obey the local model. -/
private def step : Step layout 1 (1/512) (1/256) blocks blocks 1 ones ones ones where
  matvec := products
  matvec_valid := by norm_num [BlockMatrixVector.RoundingTrace.Valid, products]
  ds := 0
  dc := 0
  du := fun _ => 1/1023
  sub_valid := by intro i; norm_num
  cast_valid := by intro i; norm_num
  add_valid := by intro i; norm_num
  correction := fun _ => -(1/1024)
  intermediate := fun _ _ => -(1/1024)
  solve := by
    intro k
    have prior (i : Fin 1) : ((List.finRange 1).filter fun j => j < i) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro j _; simp [Subsingleton.elim j i]
    have later (i : Fin 1) : ((List.finRange 1).filter fun j => i < j) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro j _; simp [Subsingleton.elim j i]
    constructor
    · constructor
      · intro i j h; omega
      · intro j
        simp only [blocks, Matrix.one_apply_eq, factorTerms, prior, List.map_nil]
        refine ⟨1, by simp [ResidualTrace], by norm_num, ⟨0, by norm_num, by norm_num⟩, by norm_num⟩
      · intro i j h; omega
    · refine ⟨by intro i j h; omega, ?_⟩
      intro i
      have heq : converted ones (BlockMatrixVector.computed 1 ones 1 products) 0 0
          (layout.symm (k,i)) = -(1/1024) := by
        have hidx : layout.symm (k,i) = 0 := Subsingleton.elim _ _
        norm_num [hidx, converted, BlockMatrixVector.computed, BlockMatrixVector.blockCount,
          BlockMatrixVector.sequentialSum, BlockMatrixVector.blockPartial, BlockMatrixVector.roundedProduct,
          BlockMatrixVector.padded, products, Matrix.one_apply, ones]
      simpa only [heq, forwardTerms, prior, List.map_nil, blocks, Matrix.transpose_apply,
        Matrix.one_apply_eq] using (show UpdateTrace (1/256) (-(1/1024)) 1 [] (-(1/1024)) from empty_update _)
    · refine ⟨by intro i j h; omega, ?_⟩
      intro i
      simpa only [backwardTerms, later, List.map_nil, blocks, Matrix.one_apply_eq] using
        (show UpdateTrace (1/256) (-(1/1024)) 1 [] (-(1/1024)) from empty_update _)
  update := by intro i; norm_num [ones]

/-- The abstract roundoff model and even α < 1 allow persistent nonzero
corrections. The main theorem's conclusion about the forward error still holds. -/
theorem persistent_correction :
    let D := assembleBlocks layout blocks
    D = (1 : Mat 1) ∧ (1 : Mat 1).mulVec ones = ones ∧
      eta 1 (1/256) D D < 1 ∧ alpha 1 1 (1/512) (1/256) D 0 1 D < 1 ∧
      ∃ run : ℕ → Step layout 1 (1/512) (1/256) blocks blocks 1 ones ones ones,
        (∀ k, (run k).correction 0 = -(1/1024)) ∧
        ¬ Filter.Tendsto (fun k => (run k).correction 0) Filter.atTop (𝓝 0) := by
  dsimp only
  refine ⟨diagonal_one, Matrix.one_mulVec _, ?_, ?_, fun _ => step, fun _ => rfl, ?_⟩
  · rw [diagonal_one]
    norm_num [eta, G, matrixInf, matrixAbs, c₂, gamma, Matrix.mul_apply, Matrix.one_apply,
      Matrix.smul_apply]
  · rw [diagonal_one]
    norm_num [alpha, q, p, eta, G, matrixInf, matrixAbs, c₁, c₂, gamma, Matrix.mul_apply,
      Matrix.one_apply, Matrix.smul_apply]
  · intro h
    have hlim : Filter.Tendsto (fun _ : ℕ => (-(1/1024) : ℝ)) Filter.atTop (𝓝 0) := h
    have := tendsto_nhds_unique hlim tendsto_const_nhds
    norm_num at this

end
end CorrectionExample
end MixedPrecisionBlockJacobi
