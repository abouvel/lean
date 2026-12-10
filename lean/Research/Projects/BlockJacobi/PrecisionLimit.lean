import Research.Projects.BlockJacobi.MixedIteration
import Research.Projects.BlockJacobi.Resolvent

namespace MixedPrecisionBlockJacobi

open Filter
open scoped Topology Matrix.Norms.Operator
open Research.BlockJacobi (assembleBlocks assembleBlocks_apply)
noncomputable section

theorem solution_bound {n : ℕ} (D N : Mat n) (b x : Vec n)
    (hD : IsUnit D.det) (hsol : (D + N).mulVec x = b) (hq : q D N < 1) :
    vectorInf x ≤ vectorInf (D⁻¹.mulVec b) / (1 - q D N) := by
  have h : D⁻¹.mulVec b - (D⁻¹ * N).mulVec x = x := by
    rw [← hsol, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD, Matrix.one_mulVec]
    abel
  have hb := vectorInf_sub_le (D⁻¹.mulVec b) ((D⁻¹ * N).mulVec x)
  rw [h] at hb
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  have hn : vectorInf ((D⁻¹ * N).mulVec x) ≤ q D N * vectorInf x := vectorInf_mulVec_le _ _
  linarith

private lemma gamma_tendsto {u : ℕ → ℝ} (k : ℕ) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun i => gamma k (u i)) atTop (𝓝 0) := by
  have hm := hu.const_mul (k : ℝ)
  simpa [gamma] using hm.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hm) (by simp)

private lemma entry_bound {n : ℕ} (A : Mat n) (i j : Fin n) : |A i j| ≤ matrixInf A :=
  (Finset.single_le_sum (f := fun l => |A i l|) (fun l _ => abs_nonneg (A i l)) (Finset.mem_univ j)).trans
    (rowSum_le_matrixInf A i)

/-- The diagonal factorization equation controls the entire column. This gives
a uniform bound even when the computed Cholesky factors vary with precision. -/
private lemma factor_entry_bound {T : ℕ} {u : ℝ} (A R : Mat T) (hu : 0 ≤ u)
    (hg : ((T+1 : ℕ) : ℝ)*u < 1) (hhalf : gamma (T+1) u ≤ 1/2)
    (hA : A.PosDef) (trace : Research.CholeskySolve.FactorTrace u A R) (i j : Fin T) :
    |R i j| ≤ 1 + 2 * matrixInf A := by
  have hsym : A.transpose = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have h := Research.CholeskySolve.factor_bound hu hg hsym trace j j
  let m := ∑ l, R l j ^ 2
  have hdiag : |m - A j j| ≤ gamma (T+1) u * m := by
    simpa only [m, Research.CholeskySolve.factorPerturbation, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Research.CholeskySolve.entrywiseAbs,
      ← sq, sq_abs, Research.CholeskySolve.gamma, gamma] using h
  have hsum : R i j ^ 2 ≤ m := Finset.single_le_sum (f := fun l => R l j ^ 2)
    (fun l _ => sq_nonneg _) (Finset.mem_univ i)
  have h0 : 0 ≤ m := (sq_nonneg _).trans hsum
  have hdiag' := (le_abs_self _).trans hdiag
  nlinarith [mul_le_mul_of_nonneg_right hhalf h0, entry_bound A j j, le_abs_self (A j j),
    sq_abs (R i j), sq_nonneg (|R i j| - 1)]

private lemma matrix_bound {n : ℕ} (A : Mat n) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, |A i j| ≤ K) : matrixInf A ≤ n * K := by
  apply matrixInf_le _ (by positivity)
  intro i
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j)

/-- Exact-arithmetic limit for fixed input blocks and varying successful
factorizations. No continuity assumption on the rounding choices is needed. -/
theorem precision_limit {n B T : ℕ} (S : ℕ) (layout : Fin n ≃ Fin B × Fin T)
    (blocks : Fin B → Mat T) (hSPD : ∀ l, (blocks l).PosDef)
    (A N : Mat n) (x b : Vec n) (s t : ℕ → ℝ)
    (hs : Tendsto s atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0)) (ht0 : ∀ k, 0 ≤ t k)
    (hg : ∀ k, ((T+1 : ℕ) : ℝ) * t k < 1)
    (factors : ℕ → Fin B → Mat T)
    (traces : ∀ k l, Research.CholeskySolve.FactorTrace (t k) (blocks l) (factors k l)) :
    let D := assembleBlocks layout blocks
    let R := fun k => assembleBlocks layout (factors k)
    Tendsto (fun k => eta T (t k) D (R k)) atTop (𝓝 0) ∧
      Tendsto (fun k => alpha T S (s k) (t k) D N A (R k)) atTop (𝓝 (q D N)) ∧
      Tendsto (fun k => beta T S (s k) (t k) D A (R k) x b) atTop (𝓝 0) := by
  let D := assembleBlocks layout blocks
  let R := fun k => assembleBlocks layout (factors k)
  let K := 1 + 2 * ∑ l, matrixInf (blocks l)
  have hK : 0 ≤ K := by
    have h : 0 ≤ ∑ l, matrixInf (blocks l) := Finset.sum_nonneg fun l _ => matrixInf_nonneg _
    dsimp [K]; positivity
  have hc₂ : Tendsto (fun k => c₂ T (t k)) atTop (𝓝 0) := by
    simpa [c₂] using ((gamma_tendsto T ht).pow 2).add ((gamma_tendsto (T+1) ht).const_mul 3)
  have hc₁ : Tendsto (fun k => c₁ n S (s k)) atTop (𝓝 0) := by
    have h := gamma_tendsto (S+n/S-1) hs
    simpa [c₁] using (h.add hs).add (hs.mul h)
  have he : Tendsto (fun k => eta T (t k) D (R k)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => matrixInf_nonneg _)
      (g := fun k => |c₂ T (t k)| * (matrixInf (matrixAbs D⁻¹) * (n*K) * (n*K)))
    · filter_upwards [(gamma_tendsto (T+1) ht).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with k hk
      have hr i j : |R k i j| ≤ K := by
        simp only [R, assembleBlocks_apply]
        split_ifs
        · apply (factor_entry_bound _ _ (ht0 k) (hg k) hk (hSPD _) (traces k _) _ _).trans
          have hrow := Finset.single_le_sum (f := fun l => matrixInf (blocks l))
            (fun l _ => matrixInf_nonneg _) (Finset.mem_univ (layout i).1)
          dsimp [K]; linarith
        · simpa using hK
      have hr' := matrix_bound (matrixAbs (R k)) hK (fun i j => by simpa [matrixAbs] using hr i j)
      have hrt := matrix_bound (matrixAbs (R k).transpose) hK (fun i j => by simpa [matrixAbs] using hr j i)
      change matrixInf (c₂ T (t k) • _) ≤ _
      rw [matrixInf_eq_opNorm, norm_smul, Real.norm_eq_abs, ← matrixInf_eq_opNorm]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (matrixInf_mul_le _ _).trans (mul_le_mul
        ((matrixInf_mul_le _ _).trans (mul_le_mul_of_nonneg_left hrt (matrixInf_nonneg _)))
        hr' (matrixInf_nonneg _) (mul_nonneg (matrixInf_nonneg _) (by positivity)))
    · simpa using hc₂.abs.mul_const (matrixInf (matrixAbs D⁻¹) * (n*K) * (n*K))
  have oneS := (tendsto_const_nhds (x := (1:ℝ))).add hs
  have both := oneS.mul ((tendsto_const_nhds (x := (1:ℝ))).add ht)
  have denom := (tendsto_const_nhds (x := (1:ℝ))).sub he
  have perturb := (((both.mul hc₁).mul_const (p D A)).div denom (by norm_num))
  have leading := (((he.add hs).add (oneS.mul
    ((tendsto_const_nhds (x := q D N)).add (ht.mul_const (p D A))))).div denom (by norm_num))
  refine ⟨he, ?_, ?_⟩
  · simpa [alpha, D, R] using (leading.add hs).add perturb
  · simpa [beta, D, R] using ((hs.add perturb).mul_const (vectorInf x)).add
      ((((both.mul hs).div denom (by norm_num)).mul_const (matrixInf D⁻¹)).mul_const (vectorInf b))

end
end MixedPrecisionBlockJacobi
