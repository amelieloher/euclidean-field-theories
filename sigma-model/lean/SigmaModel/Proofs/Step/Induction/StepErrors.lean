module

public import SigmaModel.Statements.Step.Step
public import SigmaModel.Proofs.Loc.Score.Scales
public import SigmaModel.Proofs.Tools.Chain.Setup

/-!
# StepErrors (L2155–L2167)

Uniform estimates in the two consecutive heights. The logarithmic power is chosen
before the side and the estimate constant.
-/

public section

namespace SigmaModel

open Filter

namespace StepInduction

private structure Heights (x y b : ℝ) : Prop where
  log_one : 1 ≤ Real.log x
  one : 1 ≤ x
  mono : x ≤ y
  ratio : y ≤ 2 * x
  lower : y / 2 ≤ b
  upper : b ≤ 2 * y

private theorem Heights.x_pos {x y b : ℝ} (h : Heights x y b) : 0 < x :=
  zero_lt_one.trans_le h.one

private theorem Heights.y_pos {x y b : ℝ} (h : Heights x y b) : 0 < y :=
  h.x_pos.trans_le h.mono

private theorem Heights.log_mono {x y b : ℝ} (h : Heights x y b) :
    Real.log x ≤ Real.log y :=
  Real.log_le_log h.x_pos h.mono

private theorem Heights.log_ratio {x y b : ℝ} (h : Heights x y b) :
    Real.log y ≤ 2 * Real.log x := by
  have ht := Real.log_le_log h.y_pos h.ratio
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h.x_pos.ne'] at ht
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), h.log_one]

private theorem Heights.b_pos {x y b : ℝ} (h : Heights x y b) : 0 < b := by
  linarith [h.y_pos, h.lower]

private theorem small_error {x y b D : ℝ} (h : Heights x y b)
    (hlog : Real.log y ^ D ≤ y / 4) :
    0 ≤ Real.log y ^ D / y ^ 3 ∧ Real.log y ^ D / y ^ 3 ≤ (b ^ 2)⁻¹ := by
  have hy := h.y_pos
  have hbpos := h.b_pos
  have hylog : 0 < Real.log y := by linarith [h.log_one, h.log_mono]
  refine ⟨by positivity, ?_⟩
  have hb := pow_le_pow_left₀ h.b_pos.le h.upper 2
  calc
    _ ≤ (y / 4) / y ^ 3 := div_le_div_of_nonneg_right hlog (by positivity)
    _ = ((2 * y) ^ 2)⁻¹ := by field_simp; ring
    _ ≤ (b ^ 2)⁻¹ := (inv_le_inv₀ (by positivity) (by positivity)).2 hb

private theorem error_ratio {x y b D : ℝ} (h : Heights x y b) (hD : 0 < D)
    (hlog : Real.log y ≤ (2 : ℝ) ^ (1 / D) * Real.log x) :
    Real.log y ^ D / y ^ 3 ≤ 2 * (Real.log x ^ D / x ^ 3) := by
  have hx := h.x_pos
  have hy := h.y_pos
  have hlx : 0 < Real.log x := zero_lt_one.trans_le h.log_one
  have hly := hlx.trans_le h.log_mono
  have hr : ((2 : ℝ) ^ (1 / D)) ^ D = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [div_mul_cancel₀ _ hD.ne', Real.rpow_one]
  have hp := Real.rpow_le_rpow hly.le hlog hD.le
  rw [Real.mul_rpow (by positivity) hlx.le, hr] at hp
  calc
    _ ≤ (2 * Real.log x ^ D) / y ^ 3 := div_le_div_of_nonneg_right hp (by positivity)
    _ ≤ (2 * Real.log x ^ D) / x ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hx.le h.mono 3)
    _ = _ := by ring

private theorem order_error {x y b K P D : ℝ} {m : ℕ} (h : Heights x y b)
    (hK : 1 ≤ K) (hP : 4 ≤ P) (hD : P * m + 1 ≤ D)
    (hc : 16 * K * 4 ^ m * (2 : ℝ) ^ (P * m) ≤ Real.log x) :
    K * (√b)⁻¹ ^ 6 * (1 + (⌈Real.log y ^ 2⌉₊ : ℕ) + Real.log y ^ P) ^ m ≤
      (Real.log x ^ D / x ^ 3) / 2 := by
  have hx := h.x_pos
  have hy := h.y_pos
  have hb := h.b_pos
  have hlx : 0 < Real.log x := zero_lt_one.trans_le h.log_one
  have hly : 1 ≤ Real.log y := h.log_one.trans h.log_mono
  have hp : 1 ≤ Real.log y ^ P := Real.one_le_rpow hly (by linarith)
  have hpow : Real.log y ^ 2 ≤ Real.log y ^ P := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hly (by simpa using (show (2 : ℝ) ≤ P by linarith))
  have hM := Nat.ceil_lt_add_one (sq_nonneg (Real.log y))
  have hbig : 1 + (⌈Real.log y ^ 2⌉₊ : ℕ) + Real.log y ^ P ≤ 4 * Real.log y ^ P := by
    linarith
  have hbig0 : 0 ≤ 1 + (⌈Real.log y ^ 2⌉₊ : ℕ) + Real.log y ^ P := by positivity
  have hpowm := pow_le_pow_left₀ hbig0 hbig m
  rw [mul_pow, ← Real.rpow_natCast (Real.log y ^ P), ← Real.rpow_mul (by positivity)] at hpowm
  have hlogm := Real.rpow_le_rpow (by linarith : 0 ≤ Real.log y) h.log_ratio
    (show 0 ≤ P * (m : ℝ) by positivity)
  rw [Real.mul_rpow (by norm_num) hlx.le] at hlogm
  have hbnd : 1 / b ^ 3 ≤ 8 / x ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hbx : x ≤ 2 * b := by linarith [h.mono, h.lower]
    have ht := pow_le_pow_left₀ hx.le hbx 3
    nlinarith
  have heps : (√b)⁻¹ ^ 6 = 1 / b ^ 3 := by
    rw [inv_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt hb.le, one_div]
  rw [heps]
  have hD' : Real.log x ^ (P * m + 1) ≤ Real.log x ^ D :=
    Real.rpow_le_rpow_of_exponent_le h.log_one hD
  rw [Real.rpow_add hlx, Real.rpow_one] at hD'
  calc
    _ ≤ K * (8 / x ^ 3) * (4 ^ m * Real.log y ^ (P * m)) := by gcongr
    _ ≤ K * (8 / x ^ 3) *
        (4 ^ m * ((2 : ℝ) ^ (P * m) * Real.log x ^ (P * m))) := by gcongr
    _ = (16 * K * 4 ^ m * (2 : ℝ) ^ (P * m) * Real.log x ^ (P * m)) /
        (2 * x ^ 3) := by ring
    _ ≤ (Real.log x * Real.log x ^ (P * m)) / (2 * x ^ 3) := by gcongr
    _ ≤ _ := by
      rw [div_div, mul_comm (x ^ 3) 2]
      exact div_le_div_of_nonneg_right (by simpa [mul_comm] using hD') (by positivity)

private theorem cover_error {x y b K P : ℝ} (h : Heights x y b)
    (hK : 1 ≤ K) (hP : 4 ≤ P) (hx2 : 2 ≤ x) (hl : K + 2 ≤ Real.log x) :
    K * (√b)⁻¹ ^ (1 / 4 : ℝ) * Real.exp (-√(Real.log y ^ P)) ≤
      Real.exp (-(Real.log x ^ P) ^ (1 / 4 : ℝ)) := by
  have hx := h.x_pos
  have hb := h.b_pos
  have hly : 1 ≤ Real.log y := h.log_one.trans h.log_mono
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hly) P
  let q := (Real.log y ^ P) ^ (1 / 4 : ℝ)
  let q' := (Real.log x ^ P) ^ (1 / 4 : ℝ)
  have hlx : 0 < Real.log x := zero_lt_one.trans_le h.log_one
  have hq' : q' ≤ q := by
    dsimp [q, q']
    exact Real.rpow_le_rpow (by positivity)
      (Real.rpow_le_rpow (by linarith [h.log_one]) h.log_mono (by linarith)) (by norm_num)
  have hq : K + 2 ≤ q := by
    dsimp [q]
    rw [← Real.rpow_mul (by linarith)]
    calc
      _ ≤ Real.log y := hl.trans h.log_mono
      _ = Real.log y ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hly (by linarith)
  have hq2 : q ^ 2 = √(Real.log y ^ P) := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, Real.sqrt_eq_rpow]
    norm_num
  have hsq : K + q' ≤ q ^ 2 := by
    nlinarith [sq_nonneg (q - 1)]
  have hb1 : 1 ≤ b := by linarith [h.lower, h.mono]
  have hs : 1 ≤ √b := by
    have := Real.sq_sqrt hb.le
    nlinarith [Real.sqrt_nonneg b]
  have hinv : (√b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hnoise := Real.rpow_le_one (by positivity) hinv
    (show 0 ≤ (1 / 4 : ℝ) by norm_num)
  rw [← hq2]
  calc
    _ ≤ K * Real.exp (-(q ^ 2)) := by
      have hk0 : 0 ≤ K := by linarith
      gcongr
      simpa using mul_le_mul_of_nonneg_left hnoise hk0
    _ ≤ Real.exp K * Real.exp (-(q ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp K]) (by positivity)
    _ = Real.exp (K - q ^ 2) := by rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ Real.exp (-q') := Real.exp_le_exp.2 (by linarith)

private theorem shift_error {x y b P D : ℝ} (h : Heights x y b)
    (hP : 4 ≤ P) (hD : 0 ≤ D) (hl : 2 ≤ Real.log x) :
    0 < Real.log x ^ P / √x ∧
      Real.log x ^ D / x ^ 3 ≤
        4 * (y * (Real.log y ^ D / y ^ 3)) * (Real.log x ^ P / √x) ^ 2 := by
  have hx := h.x_pos
  have hy := h.y_pos
  have hlx : 0 < Real.log x := by linarith
  have hly := hlx.trans_le h.log_mono
  have hp : 2 ≤ Real.log x ^ P := by
    calc
      _ ≤ Real.log x := hl
      _ = Real.log x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.log_one (by linarith)
  refine ⟨by positivity, ?_⟩
  rw [div_pow, Real.sq_sqrt hx.le]
  have hd := Real.rpow_le_rpow hlx.le h.log_mono hD
  have hratio : y ^ 2 ≤ 4 * x ^ 2 := by
    nlinarith [pow_le_pow_left₀ hy.le h.ratio 2]
  have hp2 : 1 ≤ (Real.log x ^ P) ^ 2 := by nlinarith
  calc
    _ ≤ Real.log y ^ D / x ^ 3 := div_le_div_of_nonneg_right hd (by positivity)
    _ = 4 * (Real.log y ^ D / (4 * x ^ 2)) / x := by field_simp
    _ ≤ 4 * (Real.log y ^ D / y ^ 2) / x := by
      gcongr
    _ ≤ 4 * (Real.log y ^ D / y ^ 2) * ((Real.log x ^ P) ^ 2 / x) := by
      calc
        _ = 4 * (Real.log y ^ D / y ^ 2) * (1 / x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp2 hx.le)
          (by positivity)
    _ = _ := by field_simp

private theorem comparable_error {x y b K D γ : ℝ} (h : Heights x y b)
    (hyx : y = x + γ) (hγ : 0 ≤ γ) (hK : 1 ≤ K)
    (hlarge : 12 * (γ + K + 4) ≤ x) (hlog : Real.log y ^ D ≤ y / 4) :
    0 < x ∧ ∀ b' : ℝ, |b' - b| ≤ K + 4 * (y * (Real.log y ^ D / y ^ 3)) →
      x / 3 ≤ b' ∧ b' ≤ 3 * x := by
  have hx := h.x_pos
  have hy := h.y_pos
  have hy1 := h.one.trans h.mono
  have hδ : y * (Real.log y ^ D / y ^ 3) ≤ 1 := by
    calc
      _ ≤ y * ((y / 4) / y ^ 3) := by gcongr
      _ = 1 / (4 * y) := by field_simp
      _ ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  refine ⟨hx, fun b' hb' => ?_⟩
  have hdiff := abs_le.mp hb'
  constructor <;> linarith [h.lower, h.upper, h.mono, hdiff.1, hdiff.2]

private theorem log_factor {x y b D : ℝ} (h : Heights x y b) (hD : 0 < D)
    (hl : ((2 : ℝ) ^ (1 / D) - 1)⁻¹ ≤ Real.log x) :
    Real.log y ≤ (2 : ℝ) ^ (1 / D) * Real.log x := by
  have hr : 1 < (2 : ℝ) ^ (1 / D) := by
    simpa using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) < 2) (show 0 < 1 / D by positivity)
  rw [← one_div] at hl
  have hprod := (div_le_iff₀ (by linarith : 0 < (2 : ℝ) ^ (1 / D) - 1)).1 hl
  have ht := Real.log_le_log h.y_pos h.ratio
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h.x_pos.ne'] at ht
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

end StepInduction

open StepInduction in
/-- The scale inequalities for each step of the density induction. -/
theorem StepErrors.proof : StepErrors.Stmt := by
  intro n m hn
  refine ⟨4, (m : ℝ) + 1, by positivity, ?_⟩
  intro L K P D hL hK hP hD
  have hDm : P * m + 1 ≤ D := by nlinarith
  have hDpos : 0 < D := by
    nlinarith [mul_nonneg (show 0 ≤ P by linarith) (Nat.cast_nonneg (α := ℝ) m)]
  let γ := stiffGamma n L
  have hγ : 0 ≤ γ := Tools.stiffGamma_nonneg hn (by omega)
  let A := max (K + 2) (max (16 * K * 4 ^ m * (2 : ℝ) ^ (P * m))
    (((2 : ℝ) ^ (1 / D) - 1)⁻¹))
  obtain ⟨Ha, ha⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop A)
  obtain ⟨Hb, hb⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le D (a := 1) (ε := 1 / 4) (by norm_num) (by norm_num))
  refine ⟨max 2 (max Ha (max Hb (12 * (γ + K + 4)))), by
    linarith [le_max_left (2 : ℝ) (max Ha (max Hb (12 * (γ + K + 4))))], ?_⟩
  intro H hH k b hk hlo hhi
  simp only [max_le_iff] at hH
  let x := stepH n L H (k - 1)
  let y := stepH n L H k
  have hxH : H ≤ x := by
    change H ≤ H + γ * ((k - 1 : ℕ) : ℝ)
    exact le_add_of_nonneg_right (by positivity)
  have hyx : y = x + γ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [x, y, stepH, γ, Nat.cast_succ]
    ring
  have hx2 : 2 ≤ x := hH.1.trans hxH
  have hlarge := hH.2.2.2.trans hxH
  have hla := ha x (hH.2.1.trans hxH)
  have hxl : K + 2 ≤ Real.log x := (le_max_left _ _).trans hla
  have heights : Heights x y b :=
    ⟨by linarith, by linarith, by linarith, by linarith, hlo, hhi⟩
  have hsmall := hb y (hH.2.2.1.trans (hxH.trans heights.mono))
  rw [Real.rpow_one, show (1 / 4 : ℝ) * y = y / 4 by ring] at hsmall
  have horder := (le_max_left _ _).trans ((le_max_right _ _).trans hla)
  have hfactor := (le_max_right _ _).trans ((le_max_right _ _).trans hla)
  refine ⟨small_error heights hsmall, error_ratio heights hDpos
    (log_factor heights hDpos hfactor), order_error heights hK hP hDm horder,
    cover_error heights hK hP hx2 hxl, shift_error heights hP hDpos.le (by linarith),
    comparable_error heights hyx hγ hK hlarge hsmall⟩

end SigmaModel
