module

public import SigmaModel.Statements.Bg.Complex.LaplaceTwo
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Second-order Laplace expansion

`LaplaceTwo.proof` gives the expansion used at L2214–L2236, L2472–L2490,
L2499–L2525, and L2571–L2576.

-/

public section

open MeasureTheory Filter Asymptotics Topology Real

namespace SigmaModel.Bg

/-- Taylor remainder of the exponential with the growth factor `max(1, e^y)`. -/
private theorem exp_remainder (y : ℝ) : |exp y - (1 + y + y ^ 2 / 2)| ≤ |y| ^ 3 * max 1 (exp y) :=
  by
  rcases le_total 0 y with hy | hy
  · have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 3
    have h1 : Complex.exp y - ∑ m ∈ Finset.range 3, (y : ℂ) ^ m / m.factorial = ((exp y - (1 + y +
      y ^ 2 / 2) : ℝ) : ℂ) := by
      simp [Finset.sum_range_succ]
    rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [abs_of_nonneg hy]
    exact le_max_right _ _
  · -- on the negative axis `0 ≥ e^y - 1 - y - y²/2 ≥ y³`
    have hd (x : ℝ) : HasDerivAt (fun x => exp x - (1 + x + x ^ 2 / 2)) (exp x - (1 + x)) x := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 2) (1 + ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) x
        :=
        ((hasDerivAt_id' x).const_add 1).fun_add ((hasDerivAt_pow 2 x).div_const 2)
      have h2 := (Real.hasDerivAt_exp x).fun_sub h1
      have h3 : 1 + ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 = 1 + x := by norm_num
      rwa [h3] at h2
    have hd' (x : ℝ) : HasDerivAt (fun x => exp x - (1 + x + x ^ 2 / 2) - x ^ 3) (exp x - (1 + x) -
      3 * x ^ 2) x := by
      have h2 := (hd x).fun_sub (hasDerivAt_pow 3 x)
      have h3 : ((3 : ℕ) : ℝ) * x ^ (3 - 1) = 3 * x ^ 2 := by norm_num
      rwa [h3] at h2
    have h1 : exp y - (1 + y + y ^ 2 / 2) ≤ 0 := by
      have hm : Monotone fun x : ℝ => exp x - (1 + x + x ^ 2 / 2) :=
        monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by
          rw [(hd x).deriv]; linarith [add_one_le_exp x]
      simpa using hm hy
    have h2 : 0 ≤ exp y - (1 + y + y ^ 2 / 2) - y ^ 3 := by
      have ha : AntitoneOn (fun x : ℝ => exp x - (1 + x + x ^ 2 / 2) - x ^ 3) (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0) (fun x _ => (hd'
          x).continuousAt.continuousWithinAt) (fun x _ => (hd'
          x).differentiableAt.differentiableWithinAt) fun x hx => ?_
        rw [interior_Iic] at hx
        rw [(hd' x).deriv]
        have h3 := abs_exp_sub_one_sub_id_le (x := x)
        rcases le_total (-1) x with h | h
        · have := (abs_le.mp (h3 (abs_le.mpr ⟨h, (le_of_lt hx).trans zero_le_one⟩))).2
          nlinarith [sq_nonneg x]
        · have : exp x ≤ 1 := exp_le_one_iff.mpr (le_of_lt hx)
          nlinarith
      simpa using ha (Set.mem_Iic.mpr hy) (Set.mem_Iic.mpr le_rfl) hy
    have h3 : |y| ^ 3 = -y ^ 3 := by rw [abs_of_nonpos hy]; ring
    rw [abs_of_nonpos h1, h3]
    have h4 : 0 ≤ -y ^ 3 := by rw [← h3]; positivity
    nlinarith [le_max_left 1 (exp y)]

variable {Ω : Type*} {N H X₁ X₂ : Ω → ℝ} {χ Φ ρ : ℝ → Ω → ℝ}
  {c r t₀ C : ℝ} {k : ℕ}

/-- The hypotheses: a leading form `H ≥ c N²`, corrections of polynomial growth, a cutoff equal to
  one for `√t N ≤ r`, and the bound `Φ ≤ -c N²` on its support. -/
private structure LaplaceData (N H X₁ X₂ : Ω → ℝ) (χ Φ ρ : ℝ → Ω → ℝ)
    (c r t₀ C : ℝ) (k : ℕ) : Prop where
  r_pos : 0 < r
  C_nonneg : 0 ≤ C
  N_nonneg : ∀ u, 0 ≤ N u
  H_ge : ∀ u, c * N u ^ 2 ≤ H u
  X₁_le : ∀ u, |X₁ u| ≤ C * (1 + N u) ^ k
  X₂_le : ∀ u, |X₂ u| ≤ C * (1 + N u) ^ k
  χ_mem : ∀ t u, 0 < t → t < t₀ → 0 ≤ χ t u ∧ χ t u ≤ 1
  χ_one : ∀ t u, 0 < t → t < t₀ → t * N u ^ 2 ≤ r ^ 2 → χ t u = 1
  expand : ∀ t u, 0 < t → t < t₀ → χ t u ≠ 0 →
    Φ t u = -H u + t * X₁ u + t ^ 2 * X₂ u + t ^ 3 * ρ t u ∧
      |ρ t u| ≤ C * (1 + N u) ^ k ∧ Φ t u ≤ -(c * N u ^ 2)

/-- On the support of the cutoff, both exponential factors have the Gaussian bound. -/
private theorem LaplaceData.expansion_on_support (h : LaplaceData N H X₁ X₂ χ Φ ρ c r t₀ C k)
    {t : ℝ} {u : Ω} (ht : 0 < t) (ht0 : t < t₀) (ht1 : t ≤ 1) (hχ : χ t u ≠ 0) :
    |exp (Φ t u) - exp (-H u) * (1 + t * X₁ u + t ^ 2 * (X₂ u + X₁ u ^ 2 / 2))| ≤
      t ^ 3 * ((27 * C ^ 3 + C + 4 * C ^ 2) *
        ((1 + N u) ^ (3 * k + 6) * exp (-(c * N u ^ 2)))) := by
  have hC := h.C_nonneg
  set n := 1 + N u with hn
  have hN := h.N_nonneg u
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 ≤ n := by linarith
  set D := exp (-(c * N u ^ 2)) with hD
  have hD0 : 0 < D := exp_pos _
  have hpow {i j : ℕ} (hij : i ≤ j) : n ^ i ≤ n ^ j := pow_le_pow_right₀ hn1 hij
  set P := 1 + t * X₁ u + t ^ 2 * (X₂ u + X₁ u ^ 2 / 2) with hP
  have hHD : exp (-H u) ≤ D := exp_le_exp.mpr (neg_le_neg (h.H_ge u))
  obtain ⟨e1, e2, e3⟩ := h.expand t u ht ht0 hχ
  set M := C * n ^ k with hM
  have hM0 : 0 ≤ M := by positivity
  have b1 : |X₁ u| ≤ M := h.X₁_le u
  have b2 : |X₂ u| ≤ M := h.X₂_le u
  set y := t * X₁ u + t ^ 2 * X₂ u + t ^ 3 * ρ t u with hy
  have e4 : exp (Φ t u) = exp (-H u) * exp y := by rw [← exp_add, e1]; congr 1; ring
  have hz : |t ^ 2 * X₂ u + t ^ 3 * ρ t u| ≤ 2 * t ^ 2 * M := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos ht 2), abs_of_pos (pow_pos ht 3)]
    have : t ^ 3 * |ρ t u| ≤ t ^ 2 * M := mul_le_mul (pow_le_pow_of_le_one ht.le ht1 (by
      norm_num)) e2 (abs_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left b2 (pow_pos ht 2).le]
  have hx : |t * X₁ u| ≤ t * M := by
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left b1 ht.le
  have hy3 : |y| ≤ 3 * t * M := by
    have : |y| ≤ |t * X₁ u| + |t ^ 2 * X₂ u + t ^ 3 * ρ t u| := by
      rw [hy, add_assoc]
      exact abs_add_le _ _
    have h2 : t ^ 2 * M ≤ t * M := mul_le_mul_of_nonneg_right (by nlinarith) hM0
    nlinarith
  have b3 : |exp y - (1 + y + y ^ 2 / 2)| * exp (-H u) ≤ 27 * t ^ 3 * M ^ 3 * D := by
    have g1 : max 1 (exp y) * exp (-H u) ≤ D := by
      rw [max_mul_of_nonneg _ _ (exp_pos _).le, one_mul, mul_comm (exp y), ← e4]
      exact max_le hHD (exp_le_exp.mpr e3)
    calc
      |exp y - (1 + y + y ^ 2 / 2)| * exp (-H u) ≤ |y| ^ 3 * max 1 (exp y) * exp (-H u) :=
        mul_le_mul_of_nonneg_right (exp_remainder y) (exp_pos _).le
      _ = |y| ^ 3 * (max 1 (exp y) * exp (-H u)) := by ring
      _ ≤ (3 * t * M) ^ 3 * D := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy3 3) g1 (by
        positivity) (by positivity)
      _ = 27 * t ^ 3 * M ^ 3 * D := by ring
  have b4 : |1 + y + y ^ 2 / 2 - P| ≤ t ^ 3 * (M + 4 * M ^ 2) := by
    have g1 : 1 + y + y ^ 2 / 2 - P = t ^ 3 * ρ t u + (t ^ 2 * X₂ u + t ^ 3 * ρ t u) * (y + t *
      X₁ u) / 2 := by
      rw [hP, hy]
      ring
    have g2 : |y + t * X₁ u| ≤ 4 * t * M := (abs_add_le _ _).trans (by linarith)
    have g3 : |(t ^ 2 * X₂ u + t ^ 3 * ρ t u) * (y + t * X₁ u) / 2| ≤ 4 * t ^ 3 * M ^ 2 := by
      rw [abs_div, abs_mul, abs_two]
      have := mul_le_mul hz g2 (abs_nonneg _) (by positivity)
      linarith [show 2 * t ^ 2 * M * (4 * t * M) = 8 * t ^ 3 * M ^ 2 by ring]
    have g4 : |t ^ 3 * ρ t u| ≤ t ^ 3 * M := by
      rw [abs_mul, abs_of_pos (pow_pos ht 3)]
      exact mul_le_mul_of_nonneg_left e2 (by positivity)
    rw [g1]
    refine (abs_add_le _ _).trans ?_
    linarith
  have b5 : |exp (Φ t u) - exp (-H u) * P| ≤ t ^ 3 * ((27 * M ^ 3 + M + 4 * M ^ 2) * D) := by
    have g1 : exp (Φ t u) - exp (-H u) * P = (exp y - (1 + y + y ^ 2 / 2)) * exp (-H u) + (1 + y
      + y ^ 2 / 2 - P) * exp (-H u) := by
      rw [e4]
      ring
    rw [g1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have := mul_le_mul b4 hHD (exp_pos _).le (by positivity)
    linarith [show t ^ 3 * (M + 4 * M ^ 2) * D = t ^ 3 * ((M + 4 * M ^ 2) * D) by ring]
  refine b5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hD0.le
  have c1 : M ^ 3 ≤ C ^ 3 * n ^ (3 * k + 6) := by
    rw [hM, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (hpow (by omega)) (by positivity)
  have c2 : M ≤ C * n ^ (3 * k + 6) := mul_le_mul_of_nonneg_left (hpow (by omega)) hC
  have c3 : M ^ 2 ≤ C ^ 2 * n ^ (3 * k + 6) := by
    rw [hM, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (hpow (by omega)) (by positivity)
  linarith

/-- The missing polynomial term lies in the Gaussian tail where the cutoff differs from one. -/
private theorem LaplaceData.cutoff_tail (h : LaplaceData N H X₁ X₂ χ Φ ρ c r t₀ C k)
    {t : ℝ} {u : Ω} (ht : 0 < t) (ht0 : t < t₀) (ht1 : t ≤ 1) (hχ : χ t u ≠ 1) :
    |exp (-H u) * (1 + t * X₁ u + t ^ 2 * (X₂ u + X₁ u ^ 2 / 2))| ≤
      t ^ 3 * ((1 + 2 * C + C ^ 2 / 2) / r ^ 6 *
        ((1 + N u) ^ (3 * k + 6) * exp (-(c * N u ^ 2)))) := by
  have hC := h.C_nonneg
  have hr := h.r_pos
  set n := 1 + N u with hn
  have hN := h.N_nonneg u
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 ≤ n := by linarith
  set D := exp (-(c * N u ^ 2)) with hD
  have hD0 : 0 < D := exp_pos _
  have hpow {i j : ℕ} (hij : i ≤ j) : n ^ i ≤ n ^ j := pow_le_pow_right₀ hn1 hij
  set P := 1 + t * X₁ u + t ^ 2 * (X₂ u + X₁ u ^ 2 / 2) with hP
  have hHD : exp (-H u) ≤ D := exp_le_exp.mpr (neg_le_neg (h.H_ge u))
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  have hfar : r ^ 2 < t * N u ^ 2 := by
    by_contra hle
    exact hχ (h.χ_one t u ht ht0 (not_lt.mp hle))
  have b1 : |P| ≤ (1 + 2 * C + C ^ 2 / 2) * n ^ (2 * k) := by
    have a1 := h.X₁_le u
    have a2 := h.X₂_le u
    have a3 : X₁ u ^ 2 ≤ C ^ 2 * n ^ (2 * k) := by
      rw [← sq_abs, show C ^ 2 * n ^ (2 * k) = (C * n ^ k) ^ 2 by ring]
      exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have a4 : C * n ^ k ≤ C * n ^ (2 * k) := mul_le_mul_of_nonneg_left (hpow (by omega)) hC
    have a5 : 1 ≤ n ^ (2 * k) := one_le_pow₀ hn1
    have a6 : |t * X₁ u| ≤ C * n ^ (2 * k) := by
      rw [abs_mul, abs_of_pos ht]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans (a1.trans a4)
    have a7 : |t ^ 2 * (X₂ u + X₁ u ^ 2 / 2)| ≤ C * n ^ (2 * k) + C ^ 2 / 2 * n ^ (2 * k) := by
      rw [abs_mul, abs_of_pos (pow_pos ht 2)]
      refine (mul_le_of_le_one_left (abs_nonneg _) ht2).trans ((abs_add_le _ _).trans ?_)
      rw [abs_of_nonneg (show 0 ≤ X₁ u ^ 2 / 2 by positivity)]
      linarith
    rw [hP]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_one]
    linarith
  have b2 : r ^ 6 ≤ t ^ 3 * n ^ 6 := by
    have g1 : N u ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hN (by linarith) 2
    have g2 : r ^ 2 ≤ t * n ^ 2 := hfar.le.trans (mul_le_mul_of_nonneg_left g1 ht.le)
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ ≤ (t * n ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) g2 3
      _ = t ^ 3 * n ^ 6 := by ring
  rw [abs_mul, abs_of_pos (exp_pos _)]
  calc
    exp (-H u) * |P| ≤ D * ((1 + 2 * C + C ^ 2 / 2) * n ^ (2 * k)) :=
      mul_le_mul hHD b1 (abs_nonneg _) hD0.le
    _ = r ^ 6 * (D * ((1 + 2 * C + C ^ 2 / 2) / r ^ 6 * n ^ (2 * k))) := by field_simp
    _ ≤ t ^ 3 * n ^ 6 * (D * ((1 + 2 * C + C ^ 2 / 2) / r ^ 6 * n ^ (2 * k))) :=
      mul_le_mul_of_nonneg_right b2 (by positivity)
    _ = t ^ 3 * ((1 + 2 * C + C ^ 2 / 2) / r ^ 6 * (n ^ (2 * k + 6) * D)) := by ring
    _ ≤ _ := by gcongr; omega

/-- Combine the support and tail estimates with the cutoff weights. -/
private theorem LaplaceData.pointwise (h : LaplaceData N H X₁ X₂ χ Φ ρ c r t₀ C k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t u, 0 < t → t < t₀ → t ≤ 1 →
      |χ t u * exp (Φ t u) - exp (-H u) * (1 + t * X₁ u + t ^ 2 * (X₂ u + X₁ u ^ 2 / 2))| ≤
        t ^ 3 * (K * ((1 + N u) ^ (3 * k + 6) * exp (-(c * N u ^ 2)))) := by
  have hC := h.C_nonneg
  have hr := h.r_pos
  refine ⟨(27 * C ^ 3 + C + 4 * C ^ 2) + (1 + 2 * C + C ^ 2 / 2) / r ^ 6, by positivity, fun t u ht
    ht0 ht1 => ?_⟩
  set n := 1 + N u with hn
  have hN := h.N_nonneg u
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 ≤ n := by linarith
  set D := exp (-(c * N u ^ 2)) with hD
  have hD0 : 0 < D := exp_pos _
  set P := 1 + t * X₁ u + t ^ 2 * (X₂ u + X₁ u ^ 2 / 2) with hP
  obtain ⟨c0, c1⟩ := h.χ_mem t u ht ht0
  have h3 : χ t u * exp (Φ t u) - exp (-H u) * P =
      χ t u * (exp (Φ t u) - exp (-H u) * P) - (1 - χ t u) * (exp (-H u) * P) := by ring
  rw [h3]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg c0, abs_of_nonneg (sub_nonneg.mpr c1)]
  have h4 : χ t u * |exp (Φ t u) - exp (-H u) * P| ≤ t ^ 3 * ((27 * C ^ 3 + C + 4 * C ^ 2) * (n ^
    (3 * k + 6) * D)) := by
    by_cases hz : χ t u = 0
    · rw [hz, zero_mul]; positivity
    · exact (mul_le_of_le_one_left (abs_nonneg _) c1).trans (h.expansion_on_support ht ht0 ht1 hz)
  have h5 : (1 - χ t u) * |exp (-H u) * P| ≤ t ^ 3 * ((1 + 2 * C + C ^ 2 / 2) / r ^ 6 * (n ^ (3 * k
    + 6) * D)) := by
    by_cases hz : χ t u = 1
    · rw [hz, sub_self, zero_mul]; positivity
    · exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (h.cutoff_tail ht ht0 ht1 hz)
  calc _ ≤ _ := add_le_add h4 h5
    _ = _ := by ring

theorem LaplaceTwo.proof : LaplaceTwo.Stmt := by
  intro Ω _ μ N H X₁ X₂ χ Φ ρ c r t₀ C k _hc hr ht hC hN hg hH mH m1 m2 hX hm hχ hΦ
  have h : LaplaceData N H X₁ X₂ χ Φ ρ c r t₀ C k :=
    ⟨hr, hC, hN, hH, fun u => (hX u).1, fun u => (hX u).2,
      fun t u a b => ⟨(hχ t u a b).1, (hχ t u a b).2.1⟩, fun t u a b => (hχ t u a b).2.2, hΦ⟩
  obtain ⟨K, hK, hb⟩ := h.pointwise
  have hEm : AEStronglyMeasurable (fun u => exp (-H u)) μ :=
    continuous_exp.comp_aestronglyMeasurable mH.neg
  have hexp (u : Ω) : exp (-H u) ≤ exp (-(c * N u ^ 2)) := exp_le_exp.mpr (neg_le_neg (hH u))
  have hone (u : Ω) : 1 ≤ 1 + N u := by linarith [hN u]
  have ip {X : Ω → ℝ} {C' : ℝ} {j : ℕ} (hj : j ≤ 3 * k + 6) (hC' : 0 ≤ C')
      (hXm : AEStronglyMeasurable X μ)
      (hXb : ∀ u, |X u| ≤ C' * (1 + N u) ^ j) : Integrable (fun u => X u * exp (-H u)) μ := by
    refine (hg.const_mul C').mono' (hXm.mul hEm) (Eventually.of_forall fun u => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← mul_assoc]
    refine mul_le_mul ((hXb u).trans ?_) (hexp u) (exp_pos _).le
      (mul_nonneg hC' (pow_nonneg (zero_le_one.trans (hone u)) _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hone u) hj) hC'
  have i0 : Integrable (fun u => exp (-H u)) μ :=
    (ip (X := fun _ => 1) (C' := 1) (j := 0) (by omega) zero_le_one aestronglyMeasurable_const (by
      simp)).congr
      (Eventually.of_forall fun u => one_mul _)
  have i1 := ip (j := k) (by omega) hC m1 (fun u => (hX u).1)
  have i2 := ip (j := k) (by omega) hC m2 (fun u => (hX u).2)
  have i3' : Integrable (fun u => X₁ u ^ 2 * exp (-H u)) μ := by
    refine ip (C' := C ^ 2) (j := k * 2) (by omega) (by positivity) (m1.aemeasurable.pow_const
      2).aestronglyMeasurable fun u => ?_
    rw [abs_of_nonneg (by positivity), ← sq_abs, pow_mul]
    have := pow_le_pow_left₀ (abs_nonneg _) (hX u).1 2
    rwa [mul_pow] at this
  have i3 : Integrable (fun u => X₁ u ^ 2 / 2 * exp (-H u)) μ :=
    (i3'.div_const 2).congr (Eventually.of_forall fun u => by ring)
  have i23 : Integrable (fun u => (X₂ u + X₁ u ^ 2 / 2) * exp (-H u)) μ := (i2.add i3).congr
    (Eventually.of_forall fun u => by simp only [Pi.add_apply]; ring)
  have iF : ∀ t, 0 < t → t < t₀ → Integrable (fun u => χ t u * exp (Φ t u)) μ := by
    intro t a b
    refine hg.mono' (hm t a b) (Eventually.of_forall fun u => ?_)
    obtain ⟨c0, c1, -⟩ := hχ t u a b
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), abs_of_nonneg c0]
    by_cases hz : χ t u = 0
    · rw [hz, zero_mul]; have := hN u; positivity
    · exact mul_le_mul (c1.trans (one_le_pow₀ (hone u))) (exp_le_exp.mpr (hΦ t u a b hz).2.2)
        (exp_pos _).le (pow_nonneg (zero_le_one.trans (hone u)) _)
  refine ⟨i0, i1, i23, i2, i3', fun hμ => ?_, iF, ?_⟩
  · rw [integral_pos_iff_support_of_nonneg (fun u => (exp_pos _).le) i0]
    have : Function.support (fun u => exp (-H u)) = Set.univ := by ext u; simp [(exp_pos _).ne']
    rw [this]
    exact Measure.measure_univ_pos.mpr hμ
  refine IsBigO.of_bound (K * ∫ u, (1 + N u) ^ (3 * k + 6) * exp (-(c * N u ^ 2)) ∂μ) ?_
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < t₀ ∧ t ≤ 1 := by
    have : Set.Ioo 0 (min t₀ 1) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min ht one_pos)
    filter_upwards [this] with t ht
    exact ⟨ht.1, ht.2.trans_le (min_le_left _ _), (ht.2.trans_le (min_le_right _ _)).le⟩
  filter_upwards [hev] with t ⟨ht, ht0, ht1⟩
  have iP : Integrable (fun u => exp (-H u) * (1 + t * X₁ u + t ^ 2 * (X₂ u + X₁ u ^ 2 / 2))) μ :=
    by
    refine ((i0.add (i1.const_mul t)).add ((i2.add i3).const_mul (t ^ 2))).congr
      (Eventually.of_forall fun u => ?_)
    simp only [Pi.add_apply]
    ring
  have iG : Integrable (fun u => t ^ 3 * (K * ((1 + N u) ^ (3 * k + 6) * exp (-(c * N u ^ 2))))) μ
    := (hg.const_mul K).const_mul _
  have hsum : ∫ u, exp (-H u) ∂μ + t * ∫ u, X₁ u * exp (-H u) ∂μ + t ^ 2 * ∫ u, (X₂ u + X₁ u ^ 2 /
    2) * exp (-H u) ∂μ =
      ∫ u, exp (-H u) * (1 + t * X₁ u + t ^ 2 * (X₂ u + X₁ u ^ 2 / 2)) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i0 (i1.const_mul t), ←
      integral_add (f := fun u => exp (-H u) + t * (X₁ u * exp (-H u))) (i0.add (i1.const_mul t))
      (i23.const_mul (t ^ 2))]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only; ring)
  change ‖(∫ u, χ t u * exp (Φ t u) ∂μ) - _‖ ≤ _
  rw [hsum, ← integral_sub (iF t ht ht0) iP]
  refine (norm_integral_le_of_norm_le iG (Eventually.of_forall fun u => hb t u ht ht0
    ht1)).trans_eq ?_
  rw [integral_const_mul, integral_const_mul, Real.norm_eq_abs, abs_of_pos (pow_pos ht 3)]
  ring

end SigmaModel.Bg

