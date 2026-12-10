import Mathlib

/-!
Formalization of the active mixed-precision block-Jacobi theorem in
/spec/source.txt and /spec/paper.tex, the active selected theorem (label given in source.txt).

The computation below uses the tiled sequential reduction from the active proof.
A successful computed Cholesky execution is expressed by `computedCholesky = some R`,
not by a backward-error assumption. Square roots use the same relative rounding
contract as the elementary arithmetic operations. See StatementNotes.md for the
source's implicit success and square-root premises. Only the final theorem proof
is scaffolding; all computations and constants have executable mathematical bodies.
-/

namespace MixedPrecisionBlockJacobi

open scoped BigOperators NNReal

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Each operation site has its own rounding error; sites include iteration and
coordinate indices. The contract encodes absence of overflow and underflow. -/
structure Arithmetic (u : ℝ) where
  round : List ℕ → ℝ → ℝ
  relative_error : ∀ site z, ∃ δ : ℝ, |δ| ≤ u ∧ round site z = z * (1 + δ)

noncomputable def roundedSum {u : ℝ} (fp : Arithmetic u)
    (site : List ℕ) (xs : List ℝ) : ℝ :=
  (xs.tail.zipIdx).foldl (fun acc a => fp.round (site ++ [a.2]) (acc + a.1))
    (xs.headD 0)

/-- A tile is accumulated sequentially; its products are rounded separately.
The out-of-range branch is padding, unreachable under the final divisibility premise. -/
noncomputable def tiledProduct {n : ℕ} {u : ℝ} (fp : Arithmetic u)
    (S : ℕ) (site : List ℕ) (A : Mat n) (v : Vec n) : Vec n :=
  fun i => roundedSum fp (site ++ [i.val, 1])
    ((List.range (n / S)).map fun t =>
      roundedSum fp (site ++ [i.val, 0, t, 1])
        ((List.range S).map fun j =>
          if h : t * S + j < n then
            fp.round (site ++ [i.val, 0, t, 0, j])
              (A i ⟨t * S + j, h⟩ * v ⟨t * S + j, h⟩)
          else 0))

/-- Sequential rounded inner product followed by a single rounded subtraction,
as in the paper's triangular-update kernel. With no summands, return the input
without a fictitious subtraction: a one-dimensional solve is one division. -/
noncomputable def subtractProducts {T : ℕ} {u : ℝ} (fp : Arithmetic u)
    (site : List ℕ) (indices : List (Fin T))
    (a b : Fin T → ℝ) (initial : ℝ) : ℝ :=
  if indices.isEmpty then initial
  else fp.round (site ++ [2])
    (initial - roundedSum fp (site ++ [1])
      (indices.map fun k => fp.round (site ++ [0, k.val]) (a k * b k)))

/-- One row of the upper-triangular Cholesky algorithm. A nonpositive
computed pivot is a failed execution, not a real square root of a negative number. -/
noncomputable def choleskyRow {T : ℕ} {u : ℝ} (fp : Arithmetic u)
    (site : List ℕ) (D : Mat T) (state : Option (Mat T))
    (j : Fin T) : Option (Mat T) := by
  classical
  exact do
    let R ← state
    let earlier := (List.finRange T).filter (fun k => k < j)
    let pivot := subtractProducts fp (site ++ [j.val, 0]) earlier
      (fun k => R k j) (fun k => R k j) (D j j)
    if 0 < pivot then
      let diagonal := fp.round (site ++ [j.val, 1]) (Real.sqrt pivot)
      if 0 < diagonal then
        pure (fun a b => if a = j then
          if b = j then diagonal
          else if j < b then
            fp.round (site ++ [j.val, 2, b.val, 1])
              (subtractProducts fp (site ++ [j.val, 2, b.val, 0]) earlier
                (fun k => R k j) (fun k => R k b) (D j b) / diagonal)
          else R a b
          else R a b)
      else none
    else none

/-- The actual computed factor; `none` records breakdown. -/
noncomputable def computedCholesky {T : ℕ} {u : ℝ} (fp : Arithmetic u)
    (site : List ℕ) (D : Mat T) : Option (Mat T) :=
  (List.finRange T).foldl (choleskyRow fp site D) (some 0)

/-- Forward substitution in the transpose of the computed upper factor. -/
noncomputable def forwardSubstitution {T : ℕ} {u : ℝ} (fp : Arithmetic u)
    (site : List ℕ) (R : Mat T) (rhs : Vec T) : Vec T := by
  classical
  exact (List.finRange T).foldl (fun y i =>
    Function.update y i
      (fp.round (site ++ [i.val, 1])
        (subtractProducts fp (site ++ [i.val, 0])
          ((List.finRange T).filter (fun k => k < i))
          (fun k => R k i) y (rhs i) / R i i))) 0

/-- Backward substitution in the computed upper factor. -/
noncomputable def backwardSubstitution {T : ℕ} {u : ℝ} (fp : Arithmetic u)
    (site : List ℕ) (R : Mat T) (rhs : Vec T) : Vec T := by
  classical
  exact (List.finRange T).reverse.foldl (fun c i =>
    Function.update c i
      (fp.round (site ++ [i.val, 1])
        (subtractProducts fp (site ++ [i.val, 0])
          ((List.finRange T).filter (fun k => i < k))
          (fun k => R i k) c (rhs i) / R i i))) 0

noncomputable def choleskySolve {T : ℕ} {u : ℝ} (fp : Arithmetic u)
    (site : List ℕ) (R : Mat T) (rhs : Vec T) : Vec T :=
  backwardSubstitution fp (site ++ [1]) R
    (forwardSubstitution fp (site ++ [0]) R rhs)

/-- An arbitrary coordinate ordering for equal-sized blocks; hence no restriction
that a user's block partition have any particular names or ordering. -/
def diagonalBlock {n B T : ℕ} (index : Fin n ≃ Fin B × Fin T)
    (D : Mat n) (a : Fin B) : Mat T :=
  fun i j => D (index.symm (a, i)) (index.symm (a, j))

noncomputable def blockDiagonal {n B T : ℕ} (index : Fin n ≃ Fin B × Fin T)
    (blocks : Fin B → Mat T) : Mat n := by
  classical
  exact fun i j => if (index i).1 = (index j).1 then
    blocks (index i).1 (index i).2 (index j).2 else 0

/-- Fixed factors are reused, exactly as the single R-hat in the source bound. -/
noncomputable def computedFactorMatrix {n B T : ℕ}
    (index : Fin n ≃ Fin B × Fin T) (R : Fin B → Mat T) : Mat n :=
  blockDiagonal index R

/-- Residual rounding is componentwise at solution precision. -/
noncomputable def computedResidual {n : ℕ} {us : ℝ} (fp : Arithmetic us)
    (S k : ℕ) (A : Mat n) (b v : Vec n) : Vec n :=
  let z := tiledProduct fp S [0, k] A v
  fun i => fp.round [1, k, i.val] (b i - z i)

/-- Convert the residual to correction precision, then solve each block using
its computed factor and two actual rounded triangular substitutions. -/
noncomputable def computedCorrection {n B T : ℕ} {uc : ℝ}
    (fp : Arithmetic uc) (index : Fin n ≃ Fin B × Fin T)
    (R : Fin B → Mat T) (k : ℕ) (residual : Vec n) : Vec n :=
  let rhs : Vec n := fun i => fp.round [2, k, i.val] (residual i)
  let corrections := fun a : Fin B => choleskySolve fp [1, k, a.val]
    (R a) (fun i => rhs (index.symm (a, i)))
  fun i => corrections (index i).1 (index i).2

/-- The update-form mixed-precision iteration, from an arbitrary initial vector. -/
noncomputable def iterate {n B T : ℕ} {us uc : ℝ}
    (fps : Arithmetic us) (fpc : Arithmetic uc)
    (index : Fin n ≃ Fin B × Fin T) (S : ℕ)
    (A : Mat n) (b initial : Vec n) (R : Fin B → Mat T) : ℕ → Vec n
  | 0 => initial
  | k + 1 =>
    let v := iterate fps fpc index S A b initial R k
    let r := computedResidual fps S k A b v
    let c := computedCorrection fpc index R k r
    fun i => fps.round [3, k, i.val] (v i + c i)

def forwardError {n : ℕ} (xhat : ℕ → Vec n) (x : Vec n) (k : ℕ) : Vec n :=
  xhat k - x

/-- Vector infinity norm, including the conventional zero-dimensional value 0. -/
noncomputable def vectorInfNorm {n : ℕ} (v : Vec n) : ℝ :=
  (Finset.univ.sup (fun i => Real.toNNReal |v i|) : ℝ≥0)

/-- Induced infinity norm: maximum absolute row sum, not maximum entry. -/
noncomputable def matrixInfNorm {n : ℕ} (A : Mat n) : ℝ :=
  (Finset.univ.sup (fun i => Real.toNNReal (∑ j, |A i j|)) : ℝ≥0)

def entrywiseAbs {n : ℕ} (A : Mat n) : Mat n := fun i j => |A i j|

noncomputable def gamma (m : ℕ) (u : ℝ) : ℝ := (m : ℝ) * u / (1 - (m : ℝ) * u)

noncomputable def c₁ (n S : ℕ) (us : ℝ) : ℝ :=
  gamma (S + n / S - 1) us + us + us * gamma (S + n / S - 1) us

noncomputable def c₂ (T : ℕ) (uc : ℝ) : ℝ := gamma T uc ^ 2 + 3 * gamma (T + 1) uc

noncomputable def perturbationMatrix {n : ℕ} (T : ℕ) (uc : ℝ)
    (D Rhat : Mat n) : Mat n :=
  c₂ T uc • (entrywiseAbs D⁻¹ * entrywiseAbs Rhat.transpose * entrywiseAbs Rhat)

noncomputable def eta {n : ℕ} (T : ℕ) (uc : ℝ) (D Rhat : Mat n) : ℝ :=
  matrixInfNorm (perturbationMatrix T uc D Rhat)

noncomputable def q {n : ℕ} (D N : Mat n) : ℝ := matrixInfNorm (D⁻¹ * N)
noncomputable def p {n : ℕ} (D A : Mat n) : ℝ :=
  matrixInfNorm (entrywiseAbs D⁻¹ * entrywiseAbs A)

noncomputable def alpha (us uc c1 η qv pv : ℝ) : ℝ :=
  (η + us + (1 + us) * (qv + uc * pv)) / (1 - η) + us +
    (1 + us) * (1 + uc) * c1 * pv / (1 - η)

noncomputable def beta {n : ℕ} (us uc c1 η pv : ℝ)
    (D : Mat n) (x b : Vec n) : ℝ :=
  (us + (1 + us) * (1 + uc) * c1 * pv / (1 - η)) * vectorInfNorm x +
    (1 + us) * (1 + uc) * us / (1 - η) * matrixInfNorm D⁻¹ * vectorInfNorm b

end MixedPrecisionBlockJacobi
