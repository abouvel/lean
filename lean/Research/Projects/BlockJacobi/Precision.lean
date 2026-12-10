import Research.Projects.BlockJacobi.TriangularUpdate
import Research.Projects.BlockJacobi.Bounds

namespace MixedPrecisionBlockJacobi

/-- Section 2 allows each factor to appear directly or reciprocally. -/
theorem signed_error_product {n : ℕ} (u : ℝ) (δ : Fin n → ℝ) (ρ : Fin n → ℤ)
    (hu : 0 ≤ u) (hn : (n : ℝ) * u < 1)
    (hδ : ∀ i, |δ i| ≤ u) (hρ : ∀ i, ρ i = 1 ∨ ρ i = -1) :
    |(∏ i, (1 + δ i) ^ (ρ i)) - 1| ≤ gamma n u := by
  apply TriangularUpdate.product_gamma _ _ n u hu hn (by simp)
  intro i _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := i.isLt; omega)
  have hu' : u < 1 := by nlinarith [mul_le_mul_of_nonneg_right hn' hu]
  rcases hρ i with h | h
  · simpa [h] using TriangularUpdate.factor_interval u (δ i) hu hu' (hδ i)
  · simpa [h] using TriangularUpdate.inverse_factor_interval u (δ i) hu hu' (hδ i)

theorem gamma_strict {n : ℕ} {u : ℝ} (hu : 0 < u) (hn : ((n+1 : ℕ) : ℝ) * u < 1) :
    gamma n u < gamma (n+1) u := by
  unfold gamma
  push_cast at *
  apply (div_lt_div_iff₀ (by nlinarith) (by linarith)).2
  nlinarith

/-- The coefficients at exact precision for every choice of computed factor. -/
theorem exact_coefficients {n : ℕ} (T S : ℕ) (D N A R : Mat n) (x b : Vec n) :
    alpha T S 0 0 D N A R = q D N ∧ beta T S 0 0 D A R x b = 0 := by
  have hz : (Finset.univ.sup (fun _ : Fin n => (0 : NNReal))) = 0 := Finset.sup_bot _
  simp [alpha, beta, eta, G, c₂, c₁, gamma, matrixInf, hz]

end MixedPrecisionBlockJacobi
