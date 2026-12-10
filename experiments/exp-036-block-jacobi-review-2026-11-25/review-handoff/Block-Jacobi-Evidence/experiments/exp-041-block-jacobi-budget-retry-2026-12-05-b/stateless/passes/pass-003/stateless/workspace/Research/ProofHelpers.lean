import Research.Constructions
import Research.ErrorRecurrence

/-! Checked infrastructure for the unchanged target. No operation-level
backward-error estimate is assumed by the target or asserted in this file. -/

namespace MixedPrecisionBlockJacobi

open scoped BigOperators NNReal

theorem gamma_nonneg {m : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u < 1) : 0 ≤ gamma m u := by
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg m) hu) (sub_pos.mpr hmu).le

theorem gamma_mono_index {m k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hmk : m ≤ k) (hku : (k : ℝ) * u < 1) : gamma m u ≤ gamma k u := by
  have hmk' : (m : ℝ) * u ≤ (k : ℝ) * u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) hu
  unfold gamma
  apply (div_le_div_iff₀ (by linarith : 0 < 1 - (m : ℝ) * u)
    (sub_pos.mpr hku)).mpr
  nlinarith

theorem c₁_nonneg {n S : ℕ} {us : ℝ} (hus : 0 ≤ us)
    (hγ : ((S + n / S - 1 : ℕ) : ℝ) * us < 1) : 0 ≤ c₁ n S us := by
  have hg := gamma_nonneg hus hγ
  exact add_nonneg (add_nonneg hg hus) (mul_nonneg hus hg)

theorem c₂_nonneg {T : ℕ} {uc : ℝ} (huc : 0 ≤ uc)
    (hγ : ((T + 1 : ℕ) : ℝ) * uc < 1) : 0 ≤ c₂ T uc := by
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (gamma_nonneg huc hγ))

theorem vectorInfNorm_nonneg {n : ℕ} (v : Vec n) : 0 ≤ vectorInfNorm v :=
  NNReal.coe_nonneg _

theorem matrixInfNorm_nonneg {n : ℕ} (A : Mat n) : 0 ≤ matrixInfNorm A :=
  NNReal.coe_nonneg _

theorem vectorInfNorm_eq_norm {n : ℕ} (v : Vec n) : vectorInfNorm v = ‖v‖ := by
  simp only [vectorInfNorm, Pi.norm_def]
  congr 2
  funext i
  apply NNReal.coe_injective
  simp

theorem vectorInfNorm_add_le {n : ℕ} (v w : Vec n) :
    vectorInfNorm (v + w) ≤ vectorInfNorm v + vectorInfNorm w := by
  simpa only [vectorInfNorm_eq_norm] using norm_add_le v w

theorem vectorInfNorm_sub_le {n : ℕ} (v w : Vec n) :
    vectorInfNorm (v - w) ≤ vectorInfNorm v + vectorInfNorm w := by
  simpa only [vectorInfNorm_eq_norm] using norm_sub_le v w

section MatrixNorm

open scoped Matrix.Norms.Operator

theorem matrixInfNorm_eq_norm {n : ℕ} (A : Mat n) : matrixInfNorm A = ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  unfold matrixInfNorm
  congr 2
  funext i
  apply NNReal.coe_injective
  simp [Finset.sum_nonneg (fun j _ => abs_nonneg (A i j))]

theorem matrixInfNorm_add_le {n : ℕ} (A B : Mat n) :
    matrixInfNorm (A + B) ≤ matrixInfNorm A + matrixInfNorm B := by
  simpa only [matrixInfNorm_eq_norm] using norm_add_le A B

theorem matrixInfNorm_mul_le {n : ℕ} (A B : Mat n) :
    matrixInfNorm (A * B) ≤ matrixInfNorm A * matrixInfNorm B := by
  simpa only [matrixInfNorm_eq_norm] using Matrix.linfty_opNorm_mul A B

theorem vectorInfNorm_mulVec_le {n : ℕ} (A : Mat n) (v : Vec n) :
    vectorInfNorm (A.mulVec v) ≤ matrixInfNorm A * vectorInfNorm v := by
  simpa only [matrixInfNorm_eq_norm, vectorInfNorm_eq_norm] using
    Matrix.linfty_opNorm_mulVec A v

end MatrixNorm

theorem round_zero {u : ℝ} (fp : Arithmetic u) (site : List ℕ) :
    fp.round site 0 = 0 := by
  obtain ⟨δ, _, hδ⟩ := fp.relative_error site 0
  simpa using hδ

theorem round_error_le {u : ℝ} (fp : Arithmetic u) (site : List ℕ) (z : ℝ) :
    |fp.round site z - z| ≤ u * |z| := by
  obtain ⟨δ, hδ, hr⟩ := fp.relative_error site z
  calc
    |fp.round site z - z| = |δ| * |z| := by
      rw [hr, show z * (1 + δ) - z = δ * z by ring, abs_mul]
    _ ≤ u * |z| := mul_le_mul_of_nonneg_right hδ (abs_nonneg z)

theorem round_abs_le {u : ℝ} (fp : Arithmetic u) (site : List ℕ) (z : ℝ) :
    |fp.round site z| ≤ (1 + u) * |z| := by
  calc
    |fp.round site z| = |(fp.round site z - z) + z| := by ring_nf
    _ ≤ |fp.round site z - z| + |z| := abs_add_le _ _
    _ ≤ u * |z| + |z| := add_le_add (round_error_le fp site z) le_rfl
    _ = (1 + u) * |z| := by ring

/-- Local residual error from a computed dot product. This accounts for the
same component's subtraction error and preserves the source coefficient. -/
theorem residual_component_error {u γ W a z b : ℝ}
    (fp : Arithmetic u) (site : List ℕ) (hu : 0 ≤ u)
    (ha : |a| ≤ W) (hz : |z - a| ≤ γ * W) :
    |fp.round site (b - z) - (b - a)| ≤
      u * |b| + (γ + u + u * γ) * W := by
  have hab : |b - z| ≤ |b| + |a| + |z - a| := by
    calc
      |b - z| = |(b - a) - (z - a)| := by congr 1; ring
      _ ≤ |b - a| + |z - a| := abs_sub _ _
      _ ≤ |b| + |a| + |z - a| := add_le_add (abs_sub b a) le_rfl
  calc
    |fp.round site (b - z) - (b - a)| =
        |(fp.round site (b - z) - (b - z)) - (z - a)| := by congr 1; ring
    _ ≤ |fp.round site (b - z) - (b - z)| + |z - a| := abs_sub _ _
    _ ≤ u * |b - z| + |z - a| := add_le_add (round_error_le fp site (b - z)) le_rfl
    _ ≤ u * (|b| + |a| + |z - a|) + |z - a| := by gcongr
    _ ≤ u * (|b| + W + γ * W) + γ * W := by gcongr
    _ = u * |b| + (γ + u + u * γ) * W := by ring

theorem alpha_nonneg {us uc c1 η qv pv : ℝ}
    (hus : 0 ≤ us) (huc : 0 ≤ uc) (hc1 : 0 ≤ c1)
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hq : 0 ≤ qv) (hp : 0 ≤ pv) :
    0 ≤ alpha us uc c1 η qv pv := by
  have hd : 0 < 1 - η := sub_pos.mpr hη1
  unfold alpha
  positivity

theorem beta_nonneg {n : ℕ} {us uc c1 η pv : ℝ}
    (hus : 0 ≤ us) (huc : 0 ≤ uc) (hc1 : 0 ≤ c1)
    (hη1 : η < 1) (hp : 0 ≤ pv) (D : Mat n) (x b : Vec n) :
    0 ≤ beta us uc c1 η pv D x b := by
  have hd : 0 < 1 - η := sub_pos.mpr hη1
  have hX := vectorInfNorm_nonneg x
  have hB := vectorInfNorm_nonneg b
  have hD := matrixInfNorm_nonneg D⁻¹
  unfold beta
  positivity

/-- Scalar absorption and collection of the exact source constants. The two
inequalities are intermediate numerical estimates, not extra target premises. -/
theorem scalar_update_bound
    {E E_next X C F η us uc c1 qv pv Xtrue Dnorm Bnorm : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) (hus : 0 ≤ us) (huc : 0 ≤ uc)
    (hc1 : 0 ≤ c1) (hp : 0 ≤ pv)
    (hX : X ≤ Xtrue + E)
    (hF : F = (1 + uc) * (us * Dnorm * Bnorm + c1 * pv * X))
    (hC : C ≤ (1 + qv + uc * pv) * E + F + η * C)
    (hnext : E_next ≤ (qv + uc * pv) * E + F +
      (η + us) * C + us * X) :
    E_next ≤ alpha us uc c1 η qv pv * E +
      (us + (1 + us) * (1 + uc) * c1 * pv / (1 - η)) * Xtrue +
      (1 + us) * (1 + uc) * us / (1 - η) * Dnorm * Bnorm := by
  have hd : 0 < 1 - η := sub_pos.mpr hη1
  have hC' := correction_absorption hη1 hC
  have hfirst : E_next ≤
      (qv + uc * pv) * E + F +
        (η + us) * (((1 + qv + uc * pv) * E + F) / (1 - η)) + us * X := by
    calc
      E_next ≤ (qv + uc * pv) * E + F + (η + us) * C + us * X := hnext
      _ ≤ _ := by gcongr
  have hid :
      (qv + uc * pv) * E + F +
        (η + us) * (((1 + qv + uc * pv) * E + F) / (1 - η)) + us * X =
      (η + us + (1 + us) * (qv + uc * pv)) / (1 - η) * E +
        (us + (1 + us) * (1 + uc) * c1 * pv / (1 - η)) * X +
        (1 + us) * (1 + uc) * us / (1 - η) * Dnorm * Bnorm := by
    rw [hF]
    field_simp
    ring
  rw [hid] at hfirst
  have hcoef : 0 ≤ us + (1 + us) * (1 + uc) * c1 * pv / (1 - η) := by
    positivity
  calc
    E_next ≤ (η + us + (1 + us) * (qv + uc * pv)) / (1 - η) * E +
        (us + (1 + us) * (1 + uc) * c1 * pv / (1 - η)) * X +
        (1 + us) * (1 + uc) * us / (1 - η) * Dnorm * Bnorm := hfirst
    _ ≤ (η + us + (1 + us) * (qv + uc * pv)) / (1 - η) * E +
        (us + (1 + us) * (1 + uc) * c1 * pv / (1 - η)) * (Xtrue + E) +
        (1 + us) * (1 + uc) * us / (1 - η) * Dnorm * Bnorm := by
      gcongr
    _ = _ := by unfold alpha; ring

/-- The finite-k and limsup claims for the actual error sequence follow once
its one-step inequality has been established from the rounded kernels. -/
theorem computed_error_consequences
    {n B T S : ℕ} (index : Fin n ≃ Fin B × Fin T)
    (A D N : Mat n) (x b initial : Vec n)
    (us uc : ℝ) (hus : 0 ≤ us) (hprecision : us < uc)
    (hgamma_s : ((S + n / S - 1 : ℕ) : ℝ) * us < 1)
    (fps : Arithmetic us) (fpc : Arithmetic uc) (R : Fin B → Mat T)
    (hη : eta T uc D (computedFactorMatrix index R) < 1)
    (hstep : ∀ k : ℕ,
      vectorInfNorm (forwardError (iterate fps fpc index S A b initial R) x (k + 1)) ≤
        alpha us uc (c₁ n S us) (eta T uc D (computedFactorMatrix index R)) (q D N) (p D A) *
          vectorInfNorm (forwardError (iterate fps fpc index S A b initial R) x k) +
        beta us uc (c₁ n S us) (eta T uc D (computedFactorMatrix index R)) (p D A) D x b) :
    let η := eta T uc D (computedFactorMatrix index R)
    let α := alpha us uc (c₁ n S us) η (q D N) (p D A)
    let β := beta us uc (c₁ n S us) η (p D A) D x b
    let E := fun k => vectorInfNorm
      (forwardError (iterate fps fpc index S A b initial R) x k)
    α < 1 →
      (∀ k : ℕ, E k ≤ α ^ k * E 0 + (1 - α ^ k) / (1 - α) * β) ∧
      Filter.limsup E Filter.atTop ≤ β / (1 - α) := by
  dsimp only
  intro ha
  apply error_recurrence_consequences _ _ _ (fun k => vectorInfNorm_nonneg _) _ ha hstep
  exact alpha_nonneg hus (hus.trans hprecision.le) (c₁_nonneg hus hgamma_s)
    (matrixInfNorm_nonneg _) hη (matrixInfNorm_nonneg _) (matrixInfNorm_nonneg _)

end MixedPrecisionBlockJacobi
