import Research.Projects.BlockJacobi.Matvec

namespace MixedPrecisionBlockJacobi

/-- With ceilings removed, the tree-reduced error index is minimized at 1 / log 2. -/
theorem tree_tile_continuous {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    let a := 1 / Real.log 2
    a + Real.log (n/a) / Real.log 2 ≤ T + Real.log (n/T) / Real.log 2 := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < 1 / Real.log 2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hT ha)
  rw [Real.log_div hT.ne' ha.ne'] at h
  dsimp only
  rw [Real.log_div hn.ne' ha.ne', Real.log_div hn.ne' hT.ne']
  field_simp [hL.ne'] at h ⊢
  linarith

/-- With ceilings removed, the sequentially reduced error index is minimized at √n. -/
theorem sequential_tile_continuous {n T : ℝ} (hn : 0 < n) (hT : 0 < T) :
    Real.sqrt n + n / Real.sqrt n - 1 ≤ T + n/T - 1 := by
  have hr := Real.sq_sqrt hn.le
  have hrat : n / Real.sqrt n = Real.sqrt n :=
    (div_eq_iff (Real.sqrt_pos.mpr hn).ne').mpr (by nlinarith)
  rw [hrat]
  have h := sq_nonneg (T - Real.sqrt n)
  have hh : (2 * Real.sqrt n - T) ≤ n/T := (le_div_iff₀ hT).mpr (by nlinarith)
  linarith

/-- With integer ceilings restored, a tile of size one attains the smallest
tree-reduced index. Other tile sizes may tie. -/
theorem tree_tile_integer (n T : ℕ) (hT : 0 < T) :
    1 + Nat.clog 2 n ≤ T + Nat.clog 2 (BlockMatrixVector.blockCount n T) := by
  have hp : T ≤ 2^(T-1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    simp only [Nat.succ_sub_one]
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  let b := BlockMatrixVector.blockCount n T
  have h := BlockMatrixVector.block_coverage n T hT
  have hn : n ≤ 2^(Nat.clog 2 b + (T-1)) := by
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) b) hp)
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
  change 1 + Nat.clog 2 n ≤ T + Nat.clog 2 b
  omega

theorem tree_tile_two (n : ℕ) (hn : 2 ≤ n) :
    2 + Nat.clog 2 (BlockMatrixVector.blockCount n 2) = 1 + Nat.clog 2 n := by
  unfold BlockMatrixVector.blockCount
  have := Nat.clog_of_two_le (by decide : 1 < 2) hn
  omega

end MixedPrecisionBlockJacobi
