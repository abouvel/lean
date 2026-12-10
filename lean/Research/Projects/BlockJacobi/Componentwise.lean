import Research.Projects.BlockJacobi.MixedIteration
import Research.Projects.BlockJacobi.Resolvent

namespace MixedPrecisionBlockJacobi

open Research.BlockJacobi (assembleBlocks)
noncomputable section

def absVec {n : ℕ} (v : Vec n) : Vec n := fun i => |v i|

lemma abs_mulVec_majorized {n : ℕ} (M H : Mat n) (v : Vec n)
    (h : ∀ i j, |M i j| ≤ H i j) : absVec (M.mulVec v) ≤ H.mulVec (absVec v) := by
  intro i
  apply (abs_mulVec_le M v i).trans
  simp only [Matrix.mulVec, dotProduct, absVec, matrixAbs]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)

/-- Combined terms from the residual, its conversion and the exact Jacobi
iteration matrix in the manuscript's componentwise error inequality. -/
def forcing {n : ℕ} (S : ℕ) (s t : ℝ) (D N A : Mat n) (b e v : Vec n) : Vec n :=
  (matrixAbs (D⁻¹ * N)).mulVec (absVec e) + (matrixAbs D⁻¹).mulVec
    (t • (matrixAbs A).mulVec (absVec e) +
      (1 + t) • (s • absVec b + c₁ n S s • (matrixAbs A).mulVec (absVec v)))

lemma converted_componentwise {n S : ℕ} {s t : ℝ} (A Δ : Mat n) (b x v z ds dc : Vec n)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hg : ((S + n / S - 1 : ℕ) : ℝ) * s < 1)
    (hx : A.mulVec x = b) (hz : z = (A + Δ).mulVec v)
    (hΔ : ∀ i j, |Δ i j| ≤ gamma (S + n / S - 1) s * |A i j|)
    (hds : ∀ i, |ds i| ≤ s) (hdc : ∀ i, |dc i| ≤ t) :
    absVec (converted b z ds dc + A.mulVec (v - x)) ≤
      t • (matrixAbs A).mulVec (absVec (v - x)) +
      (1 + t) • (s • absVec b + c₁ n S s • (matrixAbs A).mulVec (absVec v)) := by
  obtain ⟨d,M,hd,hM,h⟩ := converted_residual_split A Δ b x v z ds dc hs ht hg hx hz hΔ hds hdc
  rw [h]
  have hm := abs_mulVec_majorized M (((1 + t) * c₁ n S s) • matrixAbs A) v hM
  rw [Matrix.smul_mulVec] at hm
  intro i
  have he := mul_le_mul (hdc i) (abs_mulVec_le A (v - x) i) (abs_nonneg _) ht
  change |dc i| * |A.mulVec (v - x) i| ≤ t * (matrixAbs A).mulVec (absVec (v - x)) i at he
  have hb := mul_le_mul_of_nonneg_right (hd i) (abs_nonneg (b i))
  have hmi := hm i
  simp only [absVec, Pi.smul_apply, smul_eq_mul] at hmi
  simp only [absVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, scaleRows_mulVec]
  apply (abs_sub _ _).trans
  have h1 := abs_sub (d i * b i) (dc i * A.mulVec (v - x) i)
  rw [abs_mul, abs_mul] at h1
  linarith only [h1, he, hb, hmi]

/-- Equation (correction_bound) and the componentwise forward error after
substitution, both for the same correction, residual, and updated iterate. -/
theorem componentwise_step {n B T S : ℕ} (layout : Fin n ≃ Fin B × Fin T)
    (hS : 0 < S) (hdiv : S ∣ n) (blocks factors : Fin B → Mat T)
    (hSPD : ∀ k, (blocks k).PosDef) (A N : Mat n)
    (hA : A = assembleBlocks layout blocks + N) (b x v next : Vec n)
    (hx : A.mulVec x = b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hg : ((S + n / S - 1 : ℕ) : ℝ) * s < 1) (hf : ((T + 1 : ℕ) : ℝ) * t < 1)
    (step : Step layout S s t blocks factors A b v next)
    (heta : eta T t (assembleBlocks layout blocks) (assembleBlocks layout factors) < 1) :
    let D := assembleBlocks layout blocks
    let M := G T t D (assembleBlocks layout factors)
    let e := v - x
    let f := forcing S s t D N A b e v
    let cap := (1 - M)⁻¹.mulVec (absVec e + f)
    absVec step.correction ≤ cap ∧
      absVec (next - x) ≤ f + s • absVec v + (M + s • 1).mulVec cap := by
  let D := assembleBlocks layout blocks
  let M := G T t D (assembleBlocks layout factors)
  let e := v - x
  let f := forcing S s t D N A b e v
  let c := step.correction
  let z := BlockMatrixVector.computed A v S step.matvec
  let rhs := converted b z step.ds step.dc
  have hcount := full_tile_count hS hdiv
  obtain ⟨ΔA, hz, hΔA⟩ := BlockMatrixVector.block_matrix_vector_product A v s step.matvec
    hS hs step.matvec_valid (by simpa only [hcount] using hg)
  rw [hcount] at hΔA
  have hw := converted_componentwise A ΔA b x v z step.ds step.dc hs ht hg hx hz hΔA
    step.sub_valid step.cast_valid
  have hprop := mulVec_mono (M := matrixAbs D⁻¹) (fun i j => abs_nonneg _) hw
  obtain ⟨Δ, heq, hΔ⟩ := step_backward_error step ht hf hSPD
  have hfb := abs_mulVec_majorized (D⁻¹ * Δ) M c (inverse_perturbation_majorant _ _ _ hΔ)
  have hid := correction_identity D N Δ c e rhs (assembled_det_unit layout blocks hSPD) heq
  change A = D + N at hA
  rw [← hA] at hid
  have hbase : absVec (e + c) ≤ f + M.mulVec (absVec c) := by
    rw [hid]
    intro i
    have h1 := abs_add_le (-((D⁻¹ * N).mulVec e i)) (D⁻¹.mulVec (rhs + A.mulVec e) i)
    rw [abs_neg] at h1
    have h2 := (abs_mulVec_le D⁻¹ (rhs + A.mulVec e) i).trans (hprop i)
    apply (abs_sub _ _).trans
    exact add_le_add (h1.trans (add_le_add (abs_mulVec_le (D⁻¹ * N) e i) h2)) (hfb i)
  have hc : absVec c ≤ absVec e + f + M.mulVec (absVec c) := by
    intro i
    have h := abs_sub ((e + c) i) (e i)
    simp only [Pi.add_apply, add_sub_cancel_left] at h
    have hi := hbase i
    change |e i + c i| ≤ f i + M.mulVec (absVec c) i at hi
    change |c i| ≤ |e i| + f i + M.mulVec (absVec c) i
    linarith
  have hpos := G_nonneg D (assembleBlocks layout factors) ht hf
  have cap := absorb_componentwise M hpos heta (absVec c) (absVec e + f) hc
  refine ⟨cap, ?_⟩
  have hpropCap := mulVec_mono hpos cap
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  intro i
  have hu := mul_le_mul (step.add_valid i) (abs_add_le (v i) (c i)) (abs_nonneg _) hs
  have heq' : next i - x i = (e i + c i) + step.du i * (v i + c i) := by
    rw [step.update]; change _ = (v i - x i + step.correction i) + _; ring
  change |next i - x i| ≤ _
  rw [heq']
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hi := hbase i
  change |e i + c i| ≤ f i + M.mulVec (absVec c) i at hi
  have hci := mul_le_mul_of_nonneg_left (cap i) hs
  let bound := (1 - M)⁻¹.mulVec (absVec e + f)
  change s * |c i| ≤ s * bound i at hci
  have hm : M.mulVec (absVec c) i ≤ M.mulVec bound i := hpropCap i
  change _ ≤ f i + s * |v i| + (M.mulVec bound i + s * bound i)
  linarith only [hi, hm, hu, hci]

end
end MixedPrecisionBlockJacobi
