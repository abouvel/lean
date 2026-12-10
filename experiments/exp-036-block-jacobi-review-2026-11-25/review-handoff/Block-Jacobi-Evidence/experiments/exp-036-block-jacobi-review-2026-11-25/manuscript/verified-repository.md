# Manuscript verification

Manuscript SHA-256 `6e61d2a17d4ffe5ca618a4db312c205ae83bf4902f02aa6b85c880d01bcc4bb1`

Proof sources, target list and Lake configuration SHA-256 `8f3ceea884c1c00171aaed9f9a61958869d54f630c4d100c6f701fdfa908141f`

Repository gate **passed**.

## Named results

| Source or obligation | Lean declaration | Status | Axioms or diagnostic |
| --- | --- | --- | --- |
| theorem:parallel_binary_tree_reduction | [Research.BlockJacobi.BinaryTree.parallel_binary_tree_reduction](../../../lean/Research/Projects/BlockJacobi/BinaryTree.lean) | proved | Classical.choice, Quot.sound, propext |
| theorem:block_dot_product | [BlockDotProduct.block_dot_product_balanced](../../../lean/Research/Projects/BlockJacobi/TreeDot.lean) | proved | Classical.choice, Quot.sound, propext |
| corollary:block_dot_product_sequential | [Research.BlockDotProduct.block_dot_product_sequential](../../../lean/Research/Projects/BlockJacobi/SequentialDot.lean) | proved | Classical.choice, Quot.sound, propext |
| theorem:block_matrix_vector_product | [BlockMatrixVector.block_matrix_vector_product](../../../lean/Research/Projects/BlockJacobi/Matvec.lean) | proved | Classical.choice, Quot.sound, propext |
| lemma:traingular_update | [TriangularUpdate.triangular_update](../../../lean/Research/Projects/BlockJacobi/TriangularUpdate.lean) | proved | Classical.choice, Quot.sound, propext |
| theorem:solution_of_a_traingular_system | [TriangularSolve.solution_of_a_triangular_system](../../../lean/Research/Projects/BlockJacobi/TriangularSolve.lean) | proved | Classical.choice, Quot.sound, propext |
| theorem:cholesky_factorization | [Cholesky.cholesky_factorization](../../../lean/Research/Projects/BlockJacobi/CholeskyFactor.lean) | proved | Classical.choice, Quot.sound, propext |
| theorem:cholesky_solve | [Research.CholeskySolve.cholesky_solve](../../../lean/Research/Projects/BlockJacobi/CholeskySolve.lean) | proved | Classical.choice, Quot.sound, propext |
| theorem:block_jacobi_real | [Research.BlockJacobi.block_jacobi_real](../../../lean/Research/Projects/BlockJacobi/RealIteration.lean) | proved | Classical.choice, Quot.sound, propext |
| theorem:mixed_precision_update_form_block_jacobi_in_floating_point_arithmetic | [MixedPrecisionBlockJacobi.mixed_precision_update_form_block_jacobi_in_floating_point_arithmetic](../../../lean/Research/Projects/BlockJacobi/MixedIteration.lean) | proved | Classical.choice, Quot.sound, propext |

## Supporting lemmas

| Source or obligation | Lean declaration | Status | Axioms or diagnostic |
| --- | --- | --- | --- |
| Signed rounding factors | [MixedPrecisionBlockJacobi.signed_error_product](../../../lean/Research/Projects/BlockJacobi/Precision.lean) | proved | Classical.choice, Quot.sound, propext |
| Strict gamma monotonicity | [MixedPrecisionBlockJacobi.gamma_strict](../../../lean/Research/Projects/BlockJacobi/Precision.lean) | proved | Classical.choice, Quot.sound, propext |
| Block correction assembly | [Research.BlockJacobi.correction_backward_error](../../../lean/Research/Projects/BlockJacobi.lean) | proved | Classical.choice, Quot.sound, propext |
| Residual and conversion | [MixedPrecisionBlockJacobi.converted_residual_bound](../../../lean/Research/Projects/BlockJacobi/Residual.lean) | proved | Classical.choice, Quot.sound, propext |
| Cholesky execution to global solve | [MixedPrecisionBlockJacobi.step_backward_error](../../../lean/Research/Projects/BlockJacobi/MixedIteration.lean) | proved | Classical.choice, Quot.sound, propext |
| Signed cancellation | [MixedPrecisionBlockJacobi.correction_identity](../../../lean/Research/Projects/BlockJacobi/MixedIteration.lean) | proved | Classical.choice, Quot.sound, propext |
| Feedback coefficient | [MixedPrecisionBlockJacobi.feedback_bound](../../../lean/Research/Projects/BlockJacobi/MixedIteration.lean) | proved | Classical.choice, Quot.sound, propext |
| Neumann inverse and row-sum bound | [MixedPrecisionBlockJacobi.resolvent_bounds](../../../lean/Research/Projects/BlockJacobi/Resolvent.lean) | proved | Classical.choice, Quot.sound, propext |
| Componentwise correction and update | [MixedPrecisionBlockJacobi.componentwise_step](../../../lean/Research/Projects/BlockJacobi/Componentwise.lean) | proved | Classical.choice, Quot.sound, propext |
| One-step recurrence | [MixedPrecisionBlockJacobi.mixed_step](../../../lean/Research/Projects/BlockJacobi/MixedIteration.lean) | proved | Classical.choice, Quot.sound, propext |
| Finite-step estimate | [MixedPrecisionBlockJacobi.affine_recurrence_bound](../../../lean/Research/Projects/BlockJacobi/Bounds.lean) | proved | Classical.choice, Quot.sound, propext |
| Asymptotic error floor | [MixedPrecisionBlockJacobi.affine_recurrence_limsup](../../../lean/Research/Projects/BlockJacobi/Bounds.lean) | proved | Classical.choice, Quot.sound, propext |
| Exact-precision coefficients | [MixedPrecisionBlockJacobi.exact_coefficients](../../../lean/Research/Projects/BlockJacobi/Precision.lean) | proved | Classical.choice, Quot.sound, propext |
| Exact solution bound for q < 1 | [MixedPrecisionBlockJacobi.solution_bound](../../../lean/Research/Projects/BlockJacobi/PrecisionLimit.lean) | proved | Classical.choice, Quot.sound, propext |
| Vanishing roundoff with varying factors | [MixedPrecisionBlockJacobi.precision_limit](../../../lean/Research/Projects/BlockJacobi/PrecisionLimit.lean) | proved | Classical.choice, Quot.sound, propext |
| Tree tile size, continuous minimum | [MixedPrecisionBlockJacobi.tree_tile_continuous](../../../lean/Research/Projects/BlockJacobi/TileSize.lean) | proved | Classical.choice, Quot.sound, propext |
| Sequential tile size, continuous minimum | [MixedPrecisionBlockJacobi.sequential_tile_continuous](../../../lean/Research/Projects/BlockJacobi/TileSize.lean) | proved | Classical.choice, Quot.sound, propext |
| Optimal integer tree tile size | [MixedPrecisionBlockJacobi.tree_tile_integer](../../../lean/Research/Projects/BlockJacobi/TileSize.lean) | proved | Classical.choice, Quot.sound, propext |
| Tree tile of size two for n ≥ 2 | [MixedPrecisionBlockJacobi.tree_tile_two](../../../lean/Research/Projects/BlockJacobi/TileSize.lean) | proved | Classical.choice, Quot.sound, propext |
| Counterexample to vanishing corrections | [MixedPrecisionBlockJacobi.CorrectionExample.persistent_correction](../../../lean/Research/Projects/BlockJacobi/CorrectionExample.lean) | proved | Classical.choice, Quot.sound, propext |

