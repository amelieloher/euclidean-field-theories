module

public import YMFlow.M2.Proofs.ThirdGauge.Good
public import YMFlow.Lib.Graphs.Graphs04
import YMFlow.Lib.Misc.Misc14

/-!
# x.thirdgauge: the probabilities and the arithmetic of (e.reset) (10:296-306)

The expectation is split on a bad event (`toMeasurable`); the event that `Z̃` is large somewhere on
`Y_{m'}(f)` has a probability of every order; the size of `ΠJ_{m',j}B` is `C(log β)^{D-84}`; the
orders are converted from the level `m' = m - j` to the level `m`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- `E[F] ≤ S + Bnd · P(bad)` if `F ≤ Bnd` everywhere and `F ≤ S` almost surely off `bad`. -/
theorem lint_split {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {F : Ω₀ → ℝ≥0∞} (bad : Set Ω₀) {S Bnd : ℝ≥0∞} (hF : ∀ ω, F ω ≤ Bnd)
    (hgood : ∀ᵐ ω ∂P, ω ∉ bad → F ω ≤ S) : ∫⁻ ω, F ω ∂P ≤ S + Bnd * P bad := by
  have h : ∀ᵐ ω ∂P, F ω ≤ (fun _ => S) ω + (toMeasurable P bad).indicator (fun _ => Bnd) ω := by
    filter_upwards [hgood] with ω hω
    by_cases hT : ω ∈ toMeasurable P bad
    · rw [Set.indicator_of_mem hT]; exact (hF ω).trans le_add_self
    · rw [Set.indicator_of_notMem hT, add_zero]
      exact hω fun hb => hT (subset_toMeasurable P bad hb)
  refine (lintegral_mono_ae h).trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const (measurableSet_toMeasurable P bad), measure_toMeasurable]

/-- The event that `|Z̃_g| > (log β')²` for some `g ∈ Y_{m'}(f)` has probability `≤ 648 dim K β'^{-w}`. -/
theorem e1_bound {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Zt : Ω₀ → Field ℤ (Lie N)}
    {Γ : Link ℤ × LieIdx N → Link ℤ × LieIdx N → ℝ} (hZ : IsCentredGaussianField P Zt Γ)
    {Ccov w Ke : ℝ} (hΓ : ∀ g a, Γ (g, a) (g, a) ≤ Ccov)
    (hKe : ∀ L : ℝ, 1 ≤ L → L ^ 16 * Real.exp (-(1 / (((Fintype.card (LieIdx N) : ℝ) + 1) ^ 2 *
      (2 * max Ccov 1)) * L ^ 4)) ≤ Ke * Real.exp (-(w * L)))
    {β' : ℝ} (hβ' : 0 < β') (hL : 1 ≤ Real.log β') (f : Link ℤ) :
    P {ω | ∃ g ∈ Lib.Graphs.nearFin ⌊Real.log β' ^ 4⌋₊ f, Real.log β' ^ 2 < ‖Zt ω g‖} ≤
      ENNReal.ofReal (648 * (Fintype.card (LieIdx N) : ℝ) * Ke * β' ^ (-w)) := by
  set L := Real.log β'
  set dL : ℝ := (Fintype.card (LieIdx N) : ℝ)
  have hV : 0 < max Ccov 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h := event_le hZ hV (fun g a => (hΓ g a).trans (le_max_left _ _))
    (Lib.Graphs.nearFin ⌊L ^ 4⌋₊ f) (t := L ^ 2) (sq_nonneg _)
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard := Lib.Graphs.card_nearFin_le (x := L ^ 4) (one_le_pow₀ hL) f
  have hE : Real.exp (-((L ^ 2 / (dL + 1)) ^ 2 / (2 * max Ccov 1))) =
      Real.exp (-(1 / ((dL + 1) ^ 2 * (2 * max Ccov 1)) * L ^ 4)) := by
    congr 2; field_simp
  have hK := hKe L hL
  have hrw : Real.exp (-(w * L)) = β' ^ (-w) := by
    rw [Real.rpow_def_of_pos hβ']; congr 1; ring
  have hd : 0 ≤ dL := Nat.cast_nonneg _
  have hex : 0 ≤ Real.exp (-(1 / ((dL + 1) ^ 2 * (2 * max Ccov 1)) * L ^ 4)) := (Real.exp_pos _).le
  rw [hE]
  calc ((Lib.Graphs.nearFin ⌊L ^ 4⌋₊ f).card : ℝ) * (dL * (2 * Real.exp (-(1 / ((dL + 1) ^ 2 *
        (2 * max Ccov 1)) * L ^ 4)))) ≤ 324 * (L ^ 4) ^ 4 * (dL * (2 * Real.exp (-(1 / ((dL + 1) ^ 2 *
        (2 * max Ccov 1)) * L ^ 4)))) := by gcongr
    _ = 648 * dL * (L ^ 16 * Real.exp (-(1 / ((dL + 1) ^ 2 * (2 * max Ccov 1)) * L ^ 4))) := by ring
    _ ≤ 648 * dL * (Ke * Real.exp (-(w * L))) := by gcongr
    _ = _ := by rw [hrw]; ring

/-- `|ΠJ_{m',j}B| ≤ (log β')^D / 2` for large `β`: the lift gains `b^{-j} ≤ (log β)^{-100}`, the support
of `B` has at most `324(log β)^{16}` links. -/
theorem a_bound {β β' D dL CL card a : ℝ} {b j : ℕ} (hj : IsHalvingDepth b β j)
    (hβ : 0 < β) (hββ' : β ≤ β') (hD : 0 ≤ D) (hL1 : 1 ≤ Real.log β)
    (hLA : 2 * dL * CL * 324 ≤ Real.log β) (hdL : 0 ≤ dL) (hCL : 0 ≤ CL) (hc0 : 0 ≤ card)
    (hcard : card ≤ 324 * (Real.log β ^ 4) ^ 4)
    (ha : a ≤ dL * (CL * ((b : ℝ)⁻¹) ^ j * (card * Real.log β ^ D))) :
    a ≤ Real.log β' ^ D / 2 := by
  set L := Real.log β
  have hL0 : 0 < L := by linarith
  have hLD : 0 ≤ L ^ D := Real.rpow_nonneg hL0.le _
  have h1 : ((b : ℝ)⁻¹) ^ j ≤ (L ^ 100)⁻¹ := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hj.1
  have h2 : a ≤ dL * (CL * (L ^ 100)⁻¹ * (324 * (L ^ 4) ^ 4 * L ^ D)) := by
    refine ha.trans ?_
    gcongr
  have h3 : dL * (CL * (L ^ 100)⁻¹ * (324 * (L ^ 4) ^ 4 * L ^ D)) =
      (dL * CL * 324) * L ^ D / L ^ 84 := by
    field_simp
  have h4 : L ≤ L ^ 84 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 84 := pow_le_pow_right₀ hL1 (by norm_num)
  have h5 : (dL * CL * 324) * L ^ D / L ^ 84 ≤ L ^ D / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h6 : L ^ D ≤ Real.log β' ^ D :=
    Real.rpow_le_rpow hL0.le (Real.log_le_log hβ hββ') hD
  linarith

/-- `K β^a ≤ K e^{Λ|a-x|} β^x` if `log β < Λ`. -/
theorem small_arith {β Λ a x KB : ℝ} (hβ : 1 ≤ β) (hs : Real.log β < Λ) (hKB : 0 ≤ KB) :
    KB * β ^ a ≤ KB * Real.exp (Λ * |a - x|) * β ^ x := by
  have hβ0 : 0 < β := by linarith
  have h1 : β ^ a = β ^ (a - x) * β ^ x := by rw [← Real.rpow_add hβ0]; ring_nf
  have h2 : β ^ (a - x) ≤ β ^ |a - x| := Real.rpow_le_rpow_of_exponent_le hβ (le_abs_self _)
  have h3 : β ^ |a - x| ≤ Real.exp (Λ * |a - x|) := by
    rw [Real.rpow_def_of_pos hβ0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs.le (abs_nonneg _))
  rw [h1]
  calc KB * (β ^ (a - x) * β ^ x) ≤ KB * (Real.exp (Λ * |a - x|) * β ^ x) := by
        gcongr; exact h2.trans h3
    _ = _ := by ring

theorem ofReal_max_le (c t : ℝ) (ht : 0 ≤ t) :
    ENNReal.ofReal (c * t) ≤ ENNReal.ofReal (max c 0 * t) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)

/-- The orders at the level `m' = m - j` converted to the level `m`, and the bad events. -/
theorem large_arith {β β' Cb CB1 u ε₁ w x Clc Cg KB p1 p2 p3 : ℝ} (hβ : 1 ≤ β) (h1 : β ≤ β')
    (h2 : β' ≤ Cb * β) (hCb : 1 ≤ Cb) (hCB1 : 1 ≤ CB1) (hε : 0 < ε₁) (hw : w = CB1 + |u| + 1)
    (hx : x = -(u + 1 / 2) + ε₁) (hKB : 0 ≤ KB) (hp1 : 0 ≤ p1) :
    ENNReal.ofReal (Clc * β' ^ (-w)) + ENNReal.ofReal (Cg * β' ^ x) +
        ENNReal.ofReal (KB * β ^ CB1) * (ENNReal.ofReal (p1 * β' ^ (-w)) +
          ENNReal.ofReal (p2 * β ^ (-w)) + ENNReal.ofReal (p3 * β' ^ (-w))) ≤
      ENNReal.ofReal (((max Clc 0 + max Cg 0) * Cb ^ |x| +
        KB * (p1 + max p2 0 + max p3 0)) * β ^ x) := by
  have hβ0 : 0 < β := by linarith
  have hb' : 1 ≤ β' := hβ.trans h1
  have hwx : -w ≤ x := by
    rw [hw, hx]; have := le_abs_self u; linarith
  have r1 : β' ^ (-w) ≤ β ^ (-w) := Real.rpow_le_rpow_of_nonpos hβ0 h1 (by
    rw [hw]; have := abs_nonneg u; linarith)
  have r3 : β' ^ x ≤ Cb ^ |x| * β ^ x := Lib.Misc.rpow_between hβ h1 h2 hCb
  have r2 : β' ^ (-w) ≤ Cb ^ |x| * β ^ x := (Real.rpow_le_rpow_of_exponent_le hb' hwx).trans r3
  have r4 : β ^ CB1 * β ^ (-w) ≤ β ^ x := by
    rw [← Real.rpow_add hβ0]
    exact Real.rpow_le_rpow_of_exponent_le hβ (by rw [hw, hx]; have := le_abs_self u; linarith)
  have n1 : 0 ≤ β' ^ (-w) := Real.rpow_nonneg (by linarith) _
  have n2 : 0 ≤ β ^ (-w) := Real.rpow_nonneg hβ0.le _
  have n3 : 0 ≤ β' ^ x := Real.rpow_nonneg (by linarith) _
  have n4 : 0 ≤ β ^ CB1 := Real.rpow_nonneg hβ0.le _
  have m1 := le_max_right Clc 0
  have m2 := le_max_right Cg 0
  have m3 := le_max_right p2 0
  have m4 := le_max_right p3 0
  refine (add_le_add (add_le_add (ofReal_max_le Clc _ n1) (ofReal_max_le Cg _ n3))
    (mul_le_mul_right (add_le_add (add_le_add le_rfl (ofReal_max_le p2 _ n2))
      (ofReal_max_le p3 _ n1)) _)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have s1 : max Clc 0 * β' ^ (-w) ≤ max Clc 0 * (Cb ^ |x| * β ^ x) := by gcongr
  have s2 : max Cg 0 * β' ^ x ≤ max Cg 0 * (Cb ^ |x| * β ^ x) := by gcongr
  have s3 : p1 * β' ^ (-w) + max p2 0 * β ^ (-w) + max p3 0 * β' ^ (-w) ≤
      (p1 + max p2 0 + max p3 0) * β ^ (-w) := by
    have := mul_le_mul_of_nonneg_left r1 hp1
    have := mul_le_mul_of_nonneg_left r1 m4
    linarith
  have s4 : KB * β ^ CB1 * ((p1 + max p2 0 + max p3 0) * β ^ (-w)) ≤
      KB * (p1 + max p2 0 + max p3 0) * β ^ x := by
    calc KB * β ^ CB1 * ((p1 + max p2 0 + max p3 0) * β ^ (-w)) =
        KB * (p1 + max p2 0 + max p3 0) * (β ^ CB1 * β ^ (-w)) := by ring
      _ ≤ _ := by gcongr
  have s5 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ KB * β ^ CB1)
  nlinarith

end YMFlow.M2.Proofs.ThirdGauge
