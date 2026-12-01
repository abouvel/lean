import Mathlib

/-! A four-site specialization of the flow problem in §III.5, equation (III.95),
of the second version of Rubinstein's guide to the Alpöge–Claude proof.
At prime 13 the odd step lengths below four are 1 and 3, with costs 13 and 2197.
The four fields follow the cyclic order, starting at site zero. -/
namespace Research.FourSiteFlow

noncomputable section

structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Four.turn (x : Four) : Four := ⟨x.b, x.c, x.d, x.a⟩

def Four.Nonnegative (x : Four) : Prop := 0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d

/-- The two flows start at each site and travel forward by one or three sites. -/
def Fits (cap short long : Four) : Prop :=
  short.Nonnegative ∧ long.Nonnegative ∧
  13 * short.a + 2197 * long.a + short.d + long.b ≤ cap.a ∧
  13 * short.b + 2197 * long.b + short.a + long.c ≤ cap.b ∧
  13 * short.c + 2197 * long.c + short.b + long.d ≤ cap.c ∧
  13 * short.d + 2197 * long.d + short.c + long.a ≤ cap.d

def total (s l : Four) : ℝ := s.a + s.b + s.c + s.d + l.a + l.b + l.c + l.d

def Attains (cap : Four) (v : ℝ) : Prop := ∃ s l, Fits cap s l ∧ total s l = v

def uniform (x : Four) : ℝ := (x.a + x.b + x.c + x.d) / 14
def alternating (x : Four) : ℝ := x.b + x.d
def mixed (x : Four) : ℝ := (x.a + 2367 * x.b + 169 * x.c + 183 * x.d) / 2380

/-- The seven dot products, counting cyclic rotations. -/
noncomputable def price (x : Four) : Fin 7 → ℝ :=
  fun i => match i.val with
    | 0 => uniform x
    | 1 => alternating x
    | 2 => alternating x.turn
    | 3 => mixed x
    | 4 => mixed x.turn
    | 5 => mixed x.turn.turn
    | _ => mixed x.turn.turn.turn

noncomputable def sevenMinimum (x : Four) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (price x)

private theorem undoTurn {x : Four} {v : ℝ} (h : Attains x.turn v) : Attains x v := by
  obtain ⟨s, l, ⟨⟨sa, sb, sc, sd⟩, ⟨la, lb, lc, ld⟩, ha, hb, hc, hd⟩, hv⟩ := h
  refine ⟨⟨s.d, s.a, s.b, s.c⟩, ⟨l.d, l.a, l.b, l.c⟩,
    ⟨⟨sd, sa, sb, sc⟩, ⟨ld, la, lb, lc⟩, hd, ha, hb, hc⟩, ?_⟩
  dsimp [total] at hv ⊢
  linarith only [hv]

-- Use only length-one flows when the uniform price wins. Inverting the
-- four capacity equations gives these four nonnegative amounts.
private theorem attainUniform (x : Four)
    (ha : 0 ≤ 2197 * x.a - 169 * x.d + 13 * x.c - x.b)
    (hb : 0 ≤ 2197 * x.b - 169 * x.a + 13 * x.d - x.c)
    (hc : 0 ≤ 2197 * x.c - 169 * x.b + 13 * x.a - x.d)
    (hd : 0 ≤ 2197 * x.d - 169 * x.c + 13 * x.b - x.a) : Attains x (uniform x) := by
  refine ⟨⟨(2197 * x.a - 169 * x.d + 13 * x.c - x.b) / 28560,
    (2197 * x.b - 169 * x.a + 13 * x.d - x.c) / 28560,
    (2197 * x.c - 169 * x.b + 13 * x.a - x.d) / 28560,
    (2197 * x.d - 169 * x.c + 13 * x.b - x.a) / 28560⟩,
    ⟨0, 0, 0, 0⟩, ?_, ?_⟩
  · dsimp [Fits, Four.Nonnegative]
    (repeat' apply And.intro) <;> linarith
  · dsimp [total, uniform]
    ring

-- At an alternating price, pay out the two odd-site capacities in full.
-- If one even site is short of capacity, redirect the deficit from the other.
private theorem attainAlternating (x : Four) (h : x.Nonnegative)
    (h₁ : 0 ≤ x.a - 13*x.b + 169*x.c - 2197*x.d)
    (h₂ : 0 ≤ x.c - 13*x.d + 169*x.a - 2197*x.b) : Attains x (alternating x) := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  by_cases hab : 13*x.b ≤ x.a
  · by_cases hcd : 13*x.d ≤ x.c
    · refine ⟨⟨x.b, 0, x.d, 0⟩, ⟨0, 0, 0, 0⟩, ?_, ?_⟩
      · dsimp [Fits, Four.Nonnegative]; (repeat' apply And.intro) <;> linarith
      · dsimp [total, alternating]; ring
    · refine ⟨⟨x.b, 0, x.c/13, 0⟩, ⟨x.d-x.c/13, 0, 0, 0⟩, ?_, ?_⟩
      · dsimp [Fits, Four.Nonnegative]; (repeat' apply And.intro) <;> linarith
      · dsimp [total, alternating]; ring
  · refine ⟨⟨x.a/13, 0, x.d, 0⟩, ⟨0, 0, x.b-x.a/13, 0⟩, ?_, ?_⟩
    · dsimp [Fits, Four.Nonnegative]; (repeat' apply And.intro) <;> linarith
    · dsimp [total, alternating]; ring

-- At the mixed price only four edges carry flow. The two hypotheses are
-- precisely the nonnegativity tests for the last two unknown amounts.
private theorem attainMixed (x : Four) (h : x.Nonnegative)
    (hy : 0 ≤ 169*x.a - 2197*x.b + x.c - 13*x.d)
    (hw : 0 ≤ 2197*x.d - 169*x.c - x.a + 13*x.b) : Attains x (mixed x) := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  let y := (169*x.a - 2197*x.b + x.c - 13*x.d) / (13*28560)
  let w := (x.d - x.c/13 - y) / 13
  refine ⟨⟨x.b, 0, x.c/13, w⟩, ⟨y, 0, 0, 0⟩, ?_, ?_⟩
  · dsimp [Fits, Four.Nonnegative, y, w]; (repeat' apply And.intro) <;> linarith
  · dsimp [total, mixed, y, w]; ring

private theorem lowerAttained (x : Four) (hx : x.Nonnegative) : Attains x (sevenMinimum x) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty (price x)
  change sevenMinimum x = price x i at hi
  rw [hi]
  have bound (j : Fin 7) : price x i ≤ price x j := hi ▸ Finset.inf'_le _ (Finset.mem_univ j)
  have h0 := bound 0
  have h1 := bound 1
  have h2 := bound 2
  have h3 := bound 3
  have h4 := bound 4
  have h5 := bound 5
  have h6 := bound 6
  obtain ⟨ha,hb,hc,hd⟩ := hx
  fin_cases i
  case' «0» =>
    apply attainUniform x
  case' «1» =>
    apply attainAlternating x
  case' «2» =>
    apply undoTurn
    apply attainAlternating (x.turn)
  case' «3» =>
    apply attainMixed x
  case' «4» =>
    apply undoTurn
    apply attainMixed (x.turn)
  case' «5» =>
    apply undoTurn
    apply undoTurn
    apply attainMixed (x.turn.turn)
  case' «6» =>
    apply undoTurn
    apply undoTurn
    apply undoTurn
    apply attainMixed (x.turn.turn.turn)
  all_goals
    norm_num [price, uniform, mixed, alternating, Four.turn, Four.Nonnegative] at h0 h1 h2 h3 h4 h5 h6 ⊢
    (repeat' apply And.intro) <;> linarith

/-- For every nonnegative real capacity vector the seven-price rule gives the
actual maximum total flow. In particular, a feasible flow realizes the value. -/
theorem fourSite13_exact (x : Four) (hx : x.Nonnegative) :
    IsGreatest {v : ℝ | Attains x v} (sevenMinimum x) := by
  refine ⟨lowerAttained x hx, ?_⟩
  rintro v ⟨s, l, ⟨⟨sa, sb, sc, sd⟩, ⟨la, lb, lc, ld⟩, ha, hb, hc, hd⟩, rfl⟩
  apply Finset.le_inf'
  intro i _
  fin_cases i <;>
    norm_num [total, price, uniform, mixed, alternating, Four.turn] <;>
    linarith

/-- A regression example for dropping the unrotated mixed price. -/
theorem mixedPriceMatters :
    let x : Four := ⟨2211, 1, 13, 15⟩
    IsGreatest {v : ℝ | Attains x v} 4 ∧
      min (uniform x) (min (alternating x) (min (alternating x.turn)
        (min (mixed x.turn) (min (mixed x.turn.turn) (mixed x.turn.turn.turn))))) = 16 := by
  dsimp only
  let x : Four := ⟨2211, 1, 13, 15⟩
  have hx : x.Nonnegative := by norm_num [x, Four.Nonnegative]
  have hmin : sevenMinimum x = 4 := by
    apply le_antisymm
    · exact (Finset.inf'_le (price x) (Finset.mem_univ (3 : Fin 7))).trans
        (by norm_num [price, mixed, x])
    · apply Finset.le_inf'
      intro i _
      fin_cases i <;> norm_num [price, uniform, alternating, mixed, Four.turn, x]
  constructor
  · exact hmin ▸ fourSite13_exact x hx
  · norm_num [uniform, alternating, mixed, Four.turn]

end

end Research.FourSiteFlow
