import Research.Constructions

namespace MixedPrecisionBlockJacobi

/-- Full selected result. The local rounding model and successful factor
executions specify the algorithm, and do not assume any aggregate error bound.
All three conclusions use exactly the source's constants and original inputs. -/
theorem mixed_precision_update_form_block_jacobi_in_floating_point_arithmetic
    {n B T S : ℕ} (hT : 0 < T) (hS : 0 < S)
    (index : Fin n ≃ Fin B × Fin T) (hSn : S ∣ n)
    (A D N : Mat n) (x b initial : Vec n)
    (hdecomp : A = D + N)
    (hdiag : D = blockDiagonal index (diagonalBlock index D))
    (hSPD : ∀ a : Fin B, (diagonalBlock index D a).PosDef)
    (hsolution : A.mulVec x = b)
    (us uc : ℝ) (hus : 0 ≤ us) (hprecision : us < uc)
    (hgamma_s : ((S + n / S - 1 : ℕ) : ℝ) * us < 1)
    (hgamma_c : ((T + 1 : ℕ) : ℝ) * uc < 1)
    (fps : Arithmetic us) (fpc : Arithmetic uc)
    (R : Fin B → Mat T)
    (hcomputed : ∀ a : Fin B,
      computedCholesky fpc [0, a.val] (diagonalBlock index D a) = some (R a)) :
    let Rhat := computedFactorMatrix index R
    let η := eta T uc D Rhat
    let α := alpha us uc (c₁ n S us) η (q D N) (p D A)
    let β := beta us uc (c₁ n S us) η (p D A) D x b
    let xhat := iterate fps fpc index S A b initial R
    let E := fun k => vectorInfNorm (forwardError xhat x k)
    η < 1 →
      (∀ k : ℕ, E (k + 1) ≤ α * E k + β) ∧
      (α < 1 →
        (∀ k : ℕ, E k ≤ α ^ k * E 0 + (1 - α ^ k) / (1 - α) * β) ∧
        Filter.limsup E Filter.atTop ≤ β / (1 - α)) := by
  sorry

end MixedPrecisionBlockJacobi
