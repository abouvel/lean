import Research.Projects.BlockJacobi.Bounds
import Research.Projects.BlockJacobi.Matvec

namespace MixedPrecisionBlockJacobi

noncomputable section

def scaleRows {n : ℕ} (d : Vec n) (A : Mat n) : Mat n := fun i j => d i * A i j

lemma scaleRows_mulVec {n : ℕ} (d : Vec n) (A : Mat n) (v : Vec n) (i : Fin n) :
    (scaleRows d A).mulVec v i = d i * A.mulVec v i := by
  simp [Matrix.mulVec, dotProduct, scaleRows, Finset.mul_sum, mul_assoc]

/-- A componentwise matrix bound can be propagated through the inverse while
keeping the paper's combined row-sum norm. -/
lemma propagated_matrix_bound {n : ℕ} (L A M : Mat n) (v : Vec n) {a : ℝ}
    (ha : 0 ≤ a) (hM : ∀ i j, |M i j| ≤ a * |A i j|) :
    vectorInf (L.mulVec (M.mulVec v)) ≤ a * matrixInf (matrixAbs L * matrixAbs A) * vectorInf v := by
  have hb (i j : Fin n) : |(L * M) i j| ≤ a * (matrixAbs L * matrixAbs A) i j := by
    calc
      _ ≤ (matrixAbs L * matrixAbs M) i j := matrixAbs_mul_le _ _ _ _
      _ ≤ ∑ k, |L i k| * (a * |A k j|) := by
        simp only [Matrix.mul_apply, matrixAbs]
        exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM k j) (abs_nonneg (L i k))
      _ = _ := by simp only [Matrix.mul_apply, matrixAbs, Finset.mul_sum, mul_left_comm]
  have hn : matrixInf (L * M) ≤ a * matrixInf (matrixAbs L * matrixAbs A) := by
    apply matrixInf_le _ (mul_nonneg ha (matrixInf_nonneg _))
    intro i
    calc
      _ ≤ ∑ j, a * |(matrixAbs L * matrixAbs A) i j| := Finset.sum_le_sum fun j _ =>
        (hb i j).trans (mul_le_mul_of_nonneg_left (le_abs_self _) ha)
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (rowSum_le_matrixInf _ _) ha
  rw [Matrix.mulVec_mulVec]
  exact (vectorInf_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hn (vectorInf_nonneg _))

lemma scaled_vector_bound {n : ℕ} (d b : Vec n) {a : ℝ} (ha : 0 ≤ a)
    (hd : ∀ i, |d i| ≤ a) :
    vectorInf (fun i => d i * b i) ≤ a * vectorInf b := by
  apply vectorInf_le _ (mul_nonneg ha (vectorInf_nonneg _))
  intro i
  rw [abs_mul]
  exact mul_le_mul (hd i) (abs_le_vectorInf _ _) (abs_nonneg _) ha

/-- The right-hand side after high-precision residual subtraction and conversion
to correction precision. Each row has its own two rounding errors. -/
def converted {n : ℕ} (b z ds dc : Vec n) : Vec n :=
  fun i => ((b i - z i) * (1 + ds i)) * (1 + dc i)

private lemma one_add_bound {x u : ℝ} (h : |x| ≤ u) : |1 + x| ≤ 1 + u :=
  (abs_add_le _ _).trans (by simpa using add_le_add_left h (1 : ℝ))

lemma converted_residual_split {n S : ℕ} {s t : ℝ} (A Δ : Mat n)
    (b x v z ds dc : Vec n) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hg : ((S + n / S - 1 : ℕ) : ℝ) * s < 1)
    (hx : A.mulVec x = b) (hz : z = (A + Δ).mulVec v)
    (hΔ : ∀ i j, |Δ i j| ≤ gamma (S + n / S - 1) s * |A i j|)
    (hds : ∀ i, |ds i| ≤ s) (hdc : ∀ i, |dc i| ≤ t) :
    ∃ (d : Vec n) (M : Mat n), (∀ i, |d i| ≤ (1 + t) * s) ∧
      (∀ i j, |M i j| ≤ ((1 + t) * c₁ n S s) * |A i j|) ∧
      converted b z ds dc + A.mulVec (v - x) =
        (fun i => d i * b i) - (scaleRows dc A).mulVec (v - x) - M.mulVec v := by
  let g := gamma (S + n / S - 1) s
  have hg0 : 0 ≤ g := gamma_nonneg hs hg
  let d : Vec n := fun i => (1 + dc i) * ds i
  let M : Mat n := scaleRows d A + scaleRows (fun i => (1 + dc i) * (1 + ds i)) Δ
  have hd i : |d i| ≤ (1 + t) * s := by
    change |(1 + dc i) * ds i| ≤ _
    rw [abs_mul]
    exact mul_le_mul (one_add_bound (hdc i)) (hds i) (abs_nonneg _) (by linarith)
  have hM i j : |M i j| ≤ ((1 + t) * c₁ n S s) * |A i j| := by
    change |d i * A i j + ((1 + dc i) * (1 + ds i)) * Δ i j| ≤ _
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ ((1 + t) * s) * |A i j| + ((1 + t) * (1 + s)) * (g * |A i j|) := by
        simp only [abs_mul]
        gcongr
        · exact hd i
        · exact one_add_bound (hdc i)
        · exact one_add_bound (hds i)
        · exact hΔ i j
      _ = _ := by dsimp [c₁, g]; ring
  refine ⟨d, M, hd, hM, ?_⟩
  funext i
  simp only [hz, M, Matrix.mulVec_sub, Matrix.add_mulVec, scaleRows_mulVec, hx,
    Pi.add_apply, Pi.sub_apply, converted, d]
  ring

lemma converted_residual_bound {n S : ℕ} {s t : ℝ} (L A Δ : Mat n)
    (b x v z ds dc : Vec n) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hg : ((S + n / S - 1 : ℕ) : ℝ) * s < 1)
    (hx : A.mulVec x = b) (hz : z = (A + Δ).mulVec v)
    (hΔ : ∀ i j, |Δ i j| ≤ gamma (S + n / S - 1) s * |A i j|)
    (hds : ∀ i, |ds i| ≤ s) (hdc : ∀ i, |dc i| ≤ t) :
    let w := converted b z ds dc + A.mulVec (v - x)
    let P := matrixInf (matrixAbs L * matrixAbs A)
    vectorInf (L.mulVec w) ≤ t * P * vectorInf (v - x) +
      (1 + t) * (s * (matrixInf L * vectorInf b) + c₁ n S s * P * vectorInf v) := by
  obtain ⟨d, M, hd, hM, split⟩ :=
    converted_residual_split A Δ b x v z ds dc hs ht hg hx hz hΔ hds hdc
  let e := v - x
  let B : Vec n := fun i => d i * b i
  change converted b z ds dc + A.mulVec e = B - (scaleRows dc A).mulVec e - M.mulVec v at split
  have hB := (vectorInf_mulVec_le L B).trans (mul_le_mul_of_nonneg_left
    (scaled_vector_bound d b (by positivity : 0 ≤ (1 + t) * s) hd) (matrixInf_nonneg L))
  have hE := propagated_matrix_bound L A (scaleRows dc A) e ht (fun i j => by
    simpa only [scaleRows, abs_mul] using mul_le_mul_of_nonneg_right (hdc i) (abs_nonneg (A i j)))
  have hZ := propagated_matrix_bound L A M v (mul_nonneg (by linarith) (c₁_nonneg hs hg)) hM
  dsimp only
  change vectorInf (L.mulVec (converted b z ds dc + A.mulVec e)) ≤ _
  rw [split, Matrix.mulVec_sub, Matrix.mulVec_sub]
  exact (vectorInf_sub_le _ _).trans (by
    linarith only [vectorInf_sub_le (L.mulVec B) (L.mulVec ((scaleRows dc A).mulVec e)),
      hB, hE, hZ])

end
end MixedPrecisionBlockJacobi
