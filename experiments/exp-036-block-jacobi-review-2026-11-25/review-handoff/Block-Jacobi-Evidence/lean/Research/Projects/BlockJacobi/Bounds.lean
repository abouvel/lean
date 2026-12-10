import Mathlib

/-! Scalar Jacobi coefficients, induced infinity norms and iteration bounds. -/

noncomputable section

namespace MixedPrecisionBlockJacobi

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Maximum absolute entry, also defined for the empty vector. -/
def vectorInf {n : ℕ} (v : Vec n) : ℝ :=
  (Finset.univ.sup (fun i => Real.toNNReal |v i|) : NNReal)

/-- Induced infinity norm: maximum absolute row sum, not the matrix entry norm. -/
def matrixInf {n : ℕ} (A : Mat n) : ℝ :=
  (Finset.univ.sup (fun i => Real.toNNReal (∑ j, |A i j|)) : NNReal)

def matrixAbs {n : ℕ} (A : Mat n) : Mat n := fun i j => |A i j|

def gamma (m : ℕ) (u : ℝ) : ℝ := (m : ℝ) * u / (1 - (m : ℝ) * u)

def c₁ (n S : ℕ) (us : ℝ) : ℝ :=
  gamma (S + n / S - 1) us + us + us * gamma (S + n / S - 1) us

def c₂ (T : ℕ) (uc : ℝ) : ℝ := (gamma T uc) ^ 2 + 3 * gamma (T + 1) uc

/-- Source G, using the genuine inverse of the assembled SPD block matrix. -/
def G {n : ℕ} (T : ℕ) (uc : ℝ) (D Rhat : Mat n) : Mat n :=
  c₂ T uc • (matrixAbs D⁻¹ * matrixAbs Rhat.transpose * matrixAbs Rhat)

def eta {n : ℕ} (T : ℕ) (uc : ℝ) (D Rhat : Mat n) : ℝ :=
  matrixInf (G T uc D Rhat)

def q {n : ℕ} (D N : Mat n) : ℝ := matrixInf (D⁻¹ * N)

def p {n : ℕ} (D A : Mat n) : ℝ := matrixInf (matrixAbs D⁻¹ * matrixAbs A)

def alpha {n : ℕ} (T S : ℕ) (us uc : ℝ) (D N A Rhat : Mat n) : ℝ :=
  (eta T uc D Rhat + us + (1 + us) * (q D N + uc * p D A)) /
      (1 - eta T uc D Rhat) + us +
    (1 + us) * (1 + uc) * c₁ n S us * p D A / (1 - eta T uc D Rhat)

def beta {n : ℕ} (T S : ℕ) (us uc : ℝ) (D A Rhat : Mat n) (x b : Vec n) : ℝ :=
  (us + (1 + us) * (1 + uc) * c₁ n S us * p D A / (1 - eta T uc D Rhat)) *
      vectorInf x +
    (1 + us) * (1 + uc) * us / (1 - eta T uc D Rhat) * matrixInf D⁻¹ * vectorInf b

lemma vectorInf_nonneg {n : ℕ} (v : Vec n) : 0 ≤ vectorInf v := by
  exact NNReal.coe_nonneg _

lemma matrixInf_nonneg {n : ℕ} (A : Mat n) : 0 ≤ matrixInf A := by
  exact NNReal.coe_nonneg _

lemma abs_le_vectorInf {n : ℕ} (v : Vec n) (i : Fin n) : |v i| ≤ vectorInf v := by
  unfold vectorInf
  have h := Finset.le_sup (f := fun j => Real.toNNReal |v j|) (Finset.mem_univ i)
  have h' := (NNReal.coe_le_coe).mpr h
  simpa only [Real.coe_toNNReal _ (abs_nonneg _)] using h' 

lemma rowSum_le_matrixInf {n : ℕ} (A : Mat n) (i : Fin n) :
    (∑ j, |A i j|) ≤ matrixInf A := by
  unfold matrixInf
  have h := Finset.le_sup (f := fun k => Real.toNNReal (∑ j, |A k j|))
    (Finset.mem_univ i)
  have h' := (NNReal.coe_le_coe).mpr h
  simpa only [Real.coe_toNNReal _ (Finset.sum_nonneg (fun j _ => abs_nonneg _))] using h'

lemma vectorInf_le {n : ℕ} (v : Vec n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |v i| ≤ c) : vectorInf v ≤ c := by
  unfold vectorInf
  have h' : Finset.univ.sup (fun i => Real.toNNReal |v i|) ≤ Real.toNNReal c := by
    exact Finset.sup_le (fun i _ => Real.toNNReal_le_toNNReal (h i))
  have h'' : ((Finset.univ.sup (fun i => Real.toNNReal |v i|) : NNReal) : ℝ) ≤
      (Real.toNNReal c : ℝ) := by exact_mod_cast h'
  simpa only [Real.coe_toNNReal c hc] using h''

lemma vectorInf_add_le {n : ℕ} (v w : Vec n) :
    vectorInf (v + w) ≤ vectorInf v + vectorInf w := by
  apply vectorInf_le _ (add_nonneg (vectorInf_nonneg _) (vectorInf_nonneg _))
  intro i
  exact (abs_add_le _ _).trans (add_le_add (abs_le_vectorInf v i) (abs_le_vectorInf w i))

lemma vectorInf_mulVec_le {n : ℕ} (A : Mat n) (v : Vec n) :
    vectorInf (A.mulVec v) ≤ matrixInf A * vectorInf v := by
  apply vectorInf_le _ (mul_nonneg (matrixInf_nonneg _) (vectorInf_nonneg _))
  intro i
  calc
    |A.mulVec v i| ≤ ∑ j, |A i j * v j| := by
      simpa only [Matrix.mulVec, dotProduct] using
        Finset.abs_sum_le_sum_abs (fun j => A i j * v j) Finset.univ
    _ = ∑ j, |A i j| * |v j| := by simp only [abs_mul]
    _ ≤ ∑ j, |A i j| * vectorInf v := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (abs_le_vectorInf v j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * vectorInf v := (Finset.sum_mul ..).symm
    _ ≤ matrixInf A * vectorInf v :=
      mul_le_mul_of_nonneg_right (rowSum_le_matrixInf A i) (vectorInf_nonneg _)

lemma matrixInf_le {n : ℕ} (A : Mat n) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, (∑ j, |A i j|) ≤ c) : matrixInf A ≤ c := by
  unfold matrixInf
  have h' : Finset.univ.sup (fun i => Real.toNNReal (∑ j, |A i j|)) ≤
      Real.toNNReal c := by
    exact Finset.sup_le (fun i _ => Real.toNNReal_le_toNNReal (h i))
  have h'' := (NNReal.coe_le_coe).mpr h'
  simpa only [Real.coe_toNNReal c hc] using h''

lemma matrixInf_mul_le {n : ℕ} (A B : Mat n) :
    matrixInf (A * B) ≤ matrixInf A * matrixInf B := by
  apply matrixInf_le _ (mul_nonneg (matrixInf_nonneg _) (matrixInf_nonneg _))
  intro i
  calc
    ∑ j, |(A * B) i j| ≤ ∑ j, ∑ k, |A i k| * |B k j| := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [Matrix.mul_apply, abs_mul] using
        Finset.abs_sum_le_sum_abs (fun k => A i k * B k j) Finset.univ
    _ = ∑ k, |A i k| * ∑ j, |B k j| := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ k, |A i k| * matrixInf B := by
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (rowSum_le_matrixInf B k) (abs_nonneg _)
    _ = (∑ k, |A i k|) * matrixInf B := (Finset.sum_mul ..).symm
    _ ≤ matrixInf A * matrixInf B :=
      mul_le_mul_of_nonneg_right (rowSum_le_matrixInf A i) (matrixInf_nonneg _)

lemma gamma_nonneg {m : ℕ} {u : ℝ} (hu : 0 ≤ u) (hmu : (m : ℝ) * u < 1) :
    0 ≤ gamma m u := by
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hu) (sub_pos.mpr hmu).le

lemma c₁_nonneg {n S : ℕ} {us : ℝ} (hus : 0 ≤ us)
    (hgamma : ((S + n / S - 1 : ℕ) : ℝ) * us < 1) : 0 ≤ c₁ n S us := by
  unfold c₁
  positivity [gamma_nonneg hus hgamma]

lemma c₂_nonneg {T : ℕ} {uc : ℝ} (huc : 0 ≤ uc)
    (hgamma : ((T + 1 : ℕ) : ℝ) * uc < 1) : 0 ≤ c₂ T uc := by
  unfold c₂
  positivity [gamma_nonneg huc hgamma]

lemma alpha_nonneg {n T S : ℕ} {us uc : ℝ} (D N A Rhat : Mat n)
    (hus : 0 ≤ us) (huc : 0 ≤ uc)
    (hgamma : ((S + n / S - 1 : ℕ) : ℝ) * us < 1)
    (heta : eta T uc D Rhat < 1) : 0 ≤ alpha T S us uc D N A Rhat := by
  have he : 0 ≤ eta T uc D Rhat := matrixInf_nonneg _
  have hq : 0 ≤ q D N := matrixInf_nonneg _
  have hp : 0 ≤ p D A := matrixInf_nonneg _
  have hc := c₁_nonneg hus hgamma
  have hd := sub_pos.mpr heta
  unfold alpha
  positivity

lemma affine_recurrence_bound {a z : ℝ} (f : ℕ → ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hstep : ∀ k, f (k + 1) ≤ a * f k + z) :
    ∀ k, f k ≤ a ^ k * f 0 + (1 - a ^ k) / (1 - a) * z := by
  have hd : 1 - a ≠ 0 := ne_of_gt (sub_pos.mpr ha1)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      f (k + 1) ≤ a * f k + z := hstep k
      _ ≤ a * (a ^ k * f 0 + (1 - a ^ k) / (1 - a) * z) + z := by
        gcongr
      _ = a ^ (k + 1) * f 0 + (1 - a ^ (k + 1)) / (1 - a) * z := by
        rw [pow_succ]
        field_simp
        ring

lemma affine_recurrence_limsup {a z : ℝ} (f : ℕ → ℝ) (ha : 0 ≤ a) (ha1 : a < 1)
    (hf : ∀ k, 0 ≤ f k) (hstep : ∀ k, f (k + 1) ≤ a * f k + z) :
    Filter.limsup f Filter.atTop ≤ z / (1 - a) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1
  have hlim : Filter.Tendsto
      (fun k : ℕ => a ^ k * f 0 + (1 - a ^ k) / (1 - a) * z)
      Filter.atTop (nhds (z / (1 - a))) := by
    convert (hpow.mul_const (f 0)).add
      (((tendsto_const_nhds.sub hpow).div_const (1 - a)).mul_const z) using 1
    all_goals simp [div_eq_mul_inv, mul_comm]
  have hc : Filter.atTop.IsCoboundedUnder (· ≤ ·) f := by
    exact Filter.isCoboundedUnder_le_of_le Filter.atTop hf
  calc
    Filter.limsup f Filter.atTop ≤ Filter.limsup
        (fun k : ℕ => a ^ k * f 0 + (1 - a ^ k) / (1 - a) * z) Filter.atTop :=
      Filter.limsup_le_limsup
        (Filter.Eventually.of_forall (affine_recurrence_bound f ha ha1 hstep))
        hc hlim.isBoundedUnder_le
    _ = z / (1 - a) := hlim.limsup_eq

lemma vectorInf_neg {n : ℕ} (v : Vec n) : vectorInf (-v) = vectorInf v := by
  unfold vectorInf
  simp

lemma vectorInf_sub_le {n : ℕ} (v w : Vec n) :
    vectorInf (v - w) ≤ vectorInf v + vectorInf w := by
  simpa only [sub_eq_add_neg, vectorInf_neg] using vectorInf_add_le v (-w)

/-- Absolute matrix-vector multiplication retains the combined majorant matrix. -/
lemma abs_mulVec_le {n : ℕ} (A : Mat n) (v : Vec n) (i : Fin n) :
    |A.mulVec v i| ≤ (matrixAbs A).mulVec (fun j => |v j|) i := by
  simpa only [Matrix.mulVec, dotProduct, matrixAbs, abs_mul] using
    Finset.abs_sum_le_sum_abs (fun j => A i j * v j) Finset.univ

lemma matrixAbs_mul_le {n : ℕ} (A B : Mat n) (i j : Fin n) :
    |(A * B) i j| ≤ (matrixAbs A * matrixAbs B) i j := by
  simpa only [Matrix.mul_apply, matrixAbs, abs_mul] using
    Finset.abs_sum_le_sum_abs (fun k => A i k * B k j) Finset.univ

/-- Direct absorption of the correction norm uses only eta < 1. -/
lemma correction_norm_absorb {C E F e q₀ uc p₀ : ℝ}
    (he : e < 1)
    (h : C ≤ (1 + q₀ + uc * p₀) * E + F + e * C) :
    C ≤ ((1 + q₀ + uc * p₀) * E + F) / (1 - e) := by
  apply (le_div_iff₀ (sub_pos.mpr he)).mpr
  nlinarith [h]

/-- Combine the correction and update norm estimates, with exactly the source
coefficients. This lemma does not postulate either estimate for an execution. -/
lemma one_step_norm_algebra {E E' C X Xstar B₀ e q₀ p₀ s t c : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c) (hp : 0 ≤ p₀)
    (he0 : 0 ≤ e) (he : e < 1)
    (hX : X ≤ Xstar + E)
    (hC : C ≤ (1 + q₀ + t * p₀) * E +
      (1 + t) * (s * B₀ + c * p₀ * X) + e * C)
    (hupdate : E' ≤ (q₀ + t * p₀) * E +
      (1 + t) * (s * B₀ + c * p₀ * X) + s * X + (e + s) * C) :
    E' ≤ ((e + s + (1 + s) * (q₀ + t * p₀)) / (1 - e) + s +
        (1 + s) * (1 + t) * c * p₀ / (1 - e)) * E +
      (s + (1 + s) * (1 + t) * c * p₀ / (1 - e)) * Xstar +
      (1 + s) * (1 + t) * s / (1 - e) * B₀ := by
  have hd := sub_pos.mpr he
  have hC' := correction_norm_absorb he hC
  have hscale : 0 ≤ e + s := add_nonneg he0 hs
  have hcoef : 0 ≤ s + (1 + s) * (1 + t) * c * p₀ / (1 - e) := by positivity
  calc
    E' ≤ (q₀ + t * p₀) * E + (1 + t) * (s * B₀ + c * p₀ * X) + s * X +
        (e + s) * (((1 + q₀ + t * p₀) * E +
          (1 + t) * (s * B₀ + c * p₀ * X)) / (1 - e)) := by
      exact hupdate.trans (add_le_add_right (mul_le_mul_of_nonneg_left hC' hscale) _)
    _ = ((e + s + (1 + s) * (q₀ + t * p₀)) / (1 - e)) * E +
        (s + (1 + s) * (1 + t) * c * p₀ / (1 - e)) * X +
        (1 + s) * (1 + t) * s / (1 - e) * B₀ := by
      field_simp
      ring
    _ ≤ ((e + s + (1 + s) * (q₀ + t * p₀)) / (1 - e)) * E +
        (s + (1 + s) * (1 + t) * c * p₀ / (1 - e)) * (Xstar + E) +
        (1 + s) * (1 + t) * s / (1 - e) * B₀ := by
      gcongr
    _ = _ := by ring

lemma G_nonneg {n T : ℕ} {uc : ℝ} (D Rhat : Mat n)
    (huc : 0 ≤ uc) (hgamma : ((T + 1 : ℕ) : ℝ) * uc < 1)
    (i j : Fin n) : 0 ≤ G T uc D Rhat i j := by
  unfold G
  change 0 ≤ c₂ T uc * ((matrixAbs D⁻¹ * matrixAbs Rhat.transpose * matrixAbs Rhat) i j)
  apply mul_nonneg (c₂_nonneg huc hgamma)
  simp only [Matrix.mul_apply, matrixAbs]
  apply Finset.sum_nonneg
  intro k _
  apply mul_nonneg _ (abs_nonneg _)
  exact Finset.sum_nonneg (fun l _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The componentwise perturbation majorant is exactly the source matrix G. -/
lemma inverse_perturbation_majorant {n T : ℕ} {uc : ℝ}
    (D Rhat Δ : Mat n)
    (hΔ : ∀ i j, |Δ i j| ≤
      c₂ T uc * (matrixAbs Rhat.transpose * matrixAbs Rhat) i j)
    (i j : Fin n) : |(D⁻¹ * Δ) i j| ≤ G T uc D Rhat i j := by
  calc
    |(D⁻¹ * Δ) i j| ≤ ∑ k, |D⁻¹ i k| * |Δ k j| := by
      simpa only [Matrix.mul_apply, abs_mul] using
        Finset.abs_sum_le_sum_abs (fun k => D⁻¹ i k * Δ k j) Finset.univ
    _ ≤ ∑ k, |D⁻¹ i k| *
        (c₂ T uc * (matrixAbs Rhat.transpose * matrixAbs Rhat) k j) :=
      Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hΔ k j) (abs_nonneg _))
    _ = G T uc D Rhat i j := by
      unfold G
      rw [Matrix.mul_assoc]
      change (∑ k, |D⁻¹ i k| *
          (c₂ T uc * (matrixAbs Rhat.transpose * matrixAbs Rhat) k j)) =
        c₂ T uc * ∑ k, |D⁻¹ i k| * (matrixAbs Rhat.transpose * matrixAbs Rhat) k j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

end MixedPrecisionBlockJacobi
