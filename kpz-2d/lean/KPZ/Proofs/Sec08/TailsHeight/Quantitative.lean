module

import KPZ.Proofs.Foundations.Flow.Weak.TimeLimit
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Variance
import KPZ.Proofs.Sec08.TailsHeight.Deviation
import KPZ.Proofs.Sec08.TailsHeight.ExpMoment
import KPZ.Proofs.Sec08.TailsHeight.ExponentialLaw
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quantitative estimates for the height from the smoothed law

The median decay rate controls (1+mathrm{sd}(F)) from both sides,
as in Step 4 of the proof of Lemma 8.2. The two estimates involving only the
height follow by comparing the independent product coordinates.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

private theorem abs_dev_le_sd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) :
    (∫ ω, |X ω - (∫ ω', X ω' ∂P)| ∂P) ≤ Real.sqrt (variance X P) := by
  rw [variance_eq_integral hX.aemeasurable]
  exact KPZ.Foundations.flowWeak_integral_abs_le_sqrt (hX.sub (memLp_const _))

private theorem exp_add_bound (x y : ℝ) :
    Real.exp (x + y) ≤ (Real.exp (2 * x) + Real.exp (2 * y)) / 2 := by
  simp only [two_mul, Real.exp_add]
  nlinarith only [sq_nonneg (Real.exp x - Real.exp y)]

/-- Choices of absolute constants for the quantitative estimates. -/
@[expose] public noncomputable def heightTailConstant : ℝ := 1024 + 2 * Real.exp 1

/-- A positive exponent below the decay rates that occur in the proof. -/
@[expose] public noncomputable def heightTailExponent : ℝ := 1 / 32768

private theorem smoothed_scale_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F) (hFp : MemLp F 2 P)
    (m k : ℝ) (hk : 0 < k) (hk2 : k ≤ 2)
    (ht : ∀ u : ℝ, 0 ≤ u → ((P.prod (expMeasure 1)).map (fun p => F p.1 + p.2))
      {x | u < |x - m|} ≤ ENNReal.ofReal (Real.exp (-k * u)))
    (hI : ∀ a b : ℝ, a ≤ b →
      ((P.prod (expMeasure 1)).map (fun p => F p.1 + p.2)).real (Icc a b) ≤ k * (b - a)) :
    let A := 1 + Real.sqrt (variance F P)
    let f := ∫ ω, F ω ∂P
    k * A ≤ 6 ∧ 1 ≤ 32 * (k * A) ∧ |m - f| ≤ 4 / k + 4 ∧
      A ≤ heightTailConstant * (1 + ∫ ω, |F ω - f| ∂P) := by
  let L := expMeasure 1
  let : IsProbabilityMeasure L := isProbabilityMeasure_expMeasure one_pos
  let R := P.prod L
  let X := fun p : Ω × ℝ => F p.1 + p.2
  let Q := R.map X
  let s := Real.sqrt (variance F P)
  let A := 1 + s
  let Y := fun p : Ω × ℝ => |X p - m|
  let e := ∫ x : ℝ, x ∂L
  let f := ∫ ω, F ω ∂P
  let x := ∫ p, X p ∂R
  let MD := ∫ ω, |F ω - f| ∂P
  let MDX := ∫ p, |X p - x| ∂R
  have hX : Measurable X := (hF.comp measurable_fst).add measurable_snd
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hY : Measurable Y := continuous_abs.measurable.comp (hX.sub_const m)
  have hEp : MemLp (id : ℝ → ℝ) 2 L := expMeasure_one_second_moment.1
  have hLp : MemLp X 2 R := (hFp.comp_fst L).add (hEp.comp_snd P)
  have htail (u : ℝ) (hu : 0 ≤ u) : R {p | u < Y p} ≤ ENNReal.ofReal (Real.exp (-k * u)) := by
    have hh := ht u hu
    change Q {y | u < |y - m|} ≤ _ at hh
    have hs : MeasurableSet {y : ℝ | u < |y - m|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const m))
    rw [show Q = R.map X from rfl, Measure.map_apply hX hs] at hh
    exact hh
  have hV : variance X R = variance F P + variance (id : ℝ → ℝ) L :=
    variance_add_prod (μ := P) (ν := L) (X := F) (Y := (id : ℝ → ℝ)) hFp hEp
  have hVE : variance (id : ℝ → ℝ) L ≤ 16 :=
    (variance_le_expectation_sq measurable_id.aestronglyMeasurable).trans expMeasure_one_second_moment.2
  have hVE₀ : 0 ≤ variance (id : ℝ → ℝ) L := variance_nonneg _ _
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = variance F P := Real.sq_sqrt (variance_nonneg _ _)
  have hsd₀ : s ≤ Real.sqrt (variance X R) := by
    apply Real.sqrt_le_sqrt
    rw [hV]
    linarith only [hVE₀]
  have hsd₁ : Real.sqrt (variance X R) ≤ s + 4 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith only [hs₀], ?_⟩
    rw [hV, ← hs2]
    nlinarith only [hVE, hs₀]
  have ⟨_, hYsq⟩ := second_moment_of_exponential_tail hY (fun _ => abs_nonneg _) hk htail
  have hsd₂ : Real.sqrt (variance X R) ≤ 4 / k := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have h := variance_le_expectation_sq (μ := R) (X := fun p => X p - m)
      (hX.sub_const m).aestronglyMeasurable
    rw [variance_sub_const hX.aestronglyMeasurable] at h
    change variance X R ≤ ∫ p, (X p - m) ^ 2 ∂R at h
    have heq : (∫ p, (X p - m) ^ 2 ∂R) = ∫ p, Y p ^ 2 ∂R :=
      integral_congr_ae (ae_of_all _ fun p => (sq_abs (X p - m)).symm)
    rw [heq] at h
    rw [show (4 / k) ^ 2 = 16 / k ^ 2 by rw [div_pow]; norm_num]
    exact h.trans hYsq
  have hAk : k * A ≤ 6 := by
    have hh := (le_div_iff₀ hk).mp (hsd₀.trans hsd₂)
    change k * (1 + s) ≤ 6
    nlinarith only [hh, hk2]
  have hiX : Integrable (fun p => |X p - x|) R :=
    ((hLp.integrable one_le_two).sub (integrable_const _)).norm
  have hMDX : 1 / (8 * k) ≤ MDX := by
    let D := fun z : ℝ => |z - x|
    have hm : AEStronglyMeasurable D Q := ((continuous_id.sub continuous_const).abs).measurable.aestronglyMeasurable
    have hD : Integrable D Q :=
      (integrable_map_measure hm hX.aemeasurable).mpr hiX
    have h := abs_deviation_lower Q hk hI x hD
    rw [integral_map hX.aemeasurable hm] at h
    exact h
  have hmdσ : MDX ≤ Real.sqrt (variance X R) := abs_dev_le_sd hLp
  have hAk₀ : 1 ≤ 32 * (k * A) := by
    have hh : MDX ≤ 4 * A := by
      have hz := hmdσ.trans hsd₁
      change MDX ≤ 4 * (1 + s)
      linarith only [hz, hs₀]
    have hu := (div_le_iff₀ (by positivity : 0 < 8 * k)).mp (hMDX.trans hh)
    nlinarith only [hu]
  have hXmean : x = f + e := by
    change (∫ p : Ω × ℝ, F p.1 + p.2 ∂R) = _
    have hp : Integrable (fun p : Ω × ℝ => F p.1) R := (hFp.integrable one_le_two).comp_fst L
    have hl : Integrable (fun p : Ω × ℝ => p.2) R := (hEp.integrable one_le_two).comp_snd P
    rw [integral_add hp hl]
    change (∫ p : Ω × ℝ, F p.1 ∂P.prod L) + (∫ p : Ω × ℝ, (id : ℝ → ℝ) p.2 ∂P.prod L) = _
    rw [integral_fun_fst F, integral_fun_snd (id : ℝ → ℝ), probReal_univ, probReal_univ, one_smul, one_smul]
    rfl
  have hEabs : (∫ u : ℝ, |u| ∂L) ≤ 4 := by
    exact (KPZ.Foundations.flowWeak_integral_abs_le_sqrt hEp).trans
      ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num; exact expMeasure_one_second_moment.2⟩)
  have heabs : |e| ≤ 4 := abs_integral_le_integral_abs.trans hEabs
  have hYmean : (∫ p, Y p ∂R) ≤ 4 / k := by
    have hp : MemLp (fun p => X p - m) 2 R := hLp.sub (memLp_const _)
    apply (KPZ.Foundations.flowWeak_integral_abs_le_sqrt hp).trans
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    simp_rw [← sq_abs (X _ - m)]
    rw [show (4 / k) ^ 2 = 16 / k ^ 2 by rw [div_pow]; norm_num]
    exact hYsq
  have hXm : |x - m| ≤ 4 / k := by
    have heq : x - m = ∫ p, X p - m ∂R := by
      rw [integral_sub (hLp.integrable one_le_two) (integrable_const _), integral_const,
        probReal_univ, one_smul]
    exact heq ▸ abs_integral_le_integral_abs.trans hYmean
  have hfm : |m - f| ≤ 4 / k + 4 := by
    rw [abs_sub_comm, show f - m = (x - m) - e by rw [hXmean]; ring]
    exact (abs_sub _ _).trans (add_le_add hXm heabs)
  have hmd : MDX ≤ MD + 8 := by
    have hfInt : Integrable (fun ω => |F ω - f|) P :=
      ((hFp.integrable one_le_two).sub (integrable_const _)).norm
    have heInt : Integrable (fun u : ℝ => |u - e|) L :=
      ((hEp.integrable one_le_two).sub (integrable_const _)).norm
    have heB : ∫ u : ℝ, |u - e| ∂L ≤ 8 := by
      calc
        _ ≤ ∫ u : ℝ, |u| + |e| ∂L := integral_mono heInt
          ((hEp.integrable one_le_two).norm.add (integrable_const _)) (fun _ => abs_sub _ _)
        _ ≤ _ := by
          have ha : Integrable (fun u : ℝ => |u|) L := (hEp.integrable one_le_two).norm
          rw [integral_add ha (integrable_const _),
            integral_const, probReal_univ, one_smul]
          linarith only [hEabs, heabs]
    calc
      _ ≤ ∫ p : Ω × ℝ, |F p.1 - f| + |p.2 - e| ∂R :=
        integral_mono hiX ((hfInt.comp_fst L).add (heInt.comp_snd P)) fun p => by
          rw [show X p - x = (F p.1 - f) + (p.2 - e) by rw [hXmean]; unfold X; ring]
          exact abs_add_le _ _
      _ ≤ _ := by
        rw [integral_add (hfInt.comp_fst L) (heInt.comp_snd P),
          integral_fun_fst (fun u => |F u - f|), integral_fun_snd (fun u : ℝ => |u - e|),
          probReal_univ, probReal_univ, one_smul, one_smul]
        exact add_le_add le_rfl heB
  have hC : 1024 ≤ heightTailConstant :=
    le_add_of_nonneg_right (by positivity)
  have hMAD : A ≤ heightTailConstant * (1 + MD) := by
    have h₀ := (div_le_iff₀ (show 0 < 8 * k by positivity)).mp hMDX
    have h₁ : A ≤ 48 * MDX := by
      apply (le_of_mul_le_mul_left ?_ hk)
      nlinarith only [hAk, h₀]
    have hD₀ : 0 ≤ MD := integral_nonneg fun _ => abs_nonneg _
    have h₂ := mul_le_mul_of_nonneg_right hC (show 0 ≤ 1 + MD by linarith only [hD₀])
    linarith only [h₁, hmd, h₂, hD₀]
  exact ⟨hAk, hAk₀, hfm, hMAD⟩

private theorem height_exp_of_scale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F)
    (m k : ℝ) (hk : 0 < k)
    (ht : ∀ u : ℝ, 0 ≤ u → ((P.prod (expMeasure 1)).map (fun p => F p.1 + p.2))
      {x | u < |x - m|} ≤ ENNReal.ofReal (Real.exp (-k * u)))
    (hAk₀ : 1 ≤ 32 * (k * (1 + Real.sqrt (variance F P))))
    (hfm : |m - (∫ ω, F ω ∂P)| ≤ 4 / k + 4) :
    let A := 1 + Real.sqrt (variance F P)
    (∫⁻ ω, ENNReal.ofReal (Real.exp (heightTailExponent * |F ω - (∫ ω', F ω' ∂P)| / A)) ∂P) ≤
      ENNReal.ofReal heightTailConstant := by
  let L := expMeasure 1
  let : IsProbabilityMeasure L := isProbabilityMeasure_expMeasure one_pos
  let R := P.prod L
  let X := fun p : Ω × ℝ => F p.1 + p.2
  let Q := R.map X
  let s := Real.sqrt (variance F P)
  let A := 1 + s
  let Y := fun p : Ω × ℝ => |X p - m|
  let f := ∫ ω, F ω ∂P
  have hA₁ : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hX : Measurable X := (hF.comp measurable_fst).add measurable_snd
  have hY : Measurable Y := continuous_abs.measurable.comp (hX.sub_const m)
  have htail (u : ℝ) (hu : 0 ≤ u) : R {p | u < Y p} ≤ ENNReal.ofReal (Real.exp (-k * u)) := by
    have hh := ht u hu
    change Q {y | u < |y - m|} ≤ _ at hh
    have hs : MeasurableSet {y : ℝ | u < |y - m|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const m))
    rw [show Q = R.map X from rfl, Measure.map_apply hX hs] at hh
    exact hh
  have hYhalf : (∫⁻ p, ENNReal.ofReal (Real.exp (k / 2 * Y p)) ∂R) ≤ 2 := by
    have h := lintegral_exp_le_of_tail hY (fun p => abs_nonneg (X p - m))
      zero_le_one (k := k) (r := k / 2) (by linarith) (by linarith)
      (fun u hu => by simpa only [one_mul] using htail u hu)
    have hh : 1 + 1 * (k / 2) / (k - k / 2) = 2 := by
      field_simp [hk.ne']
      ring
    rw [hh] at h
    simpa only [ENNReal.ofReal_ofNat] using h
  have hEhalf : (∫⁻ p : Ω × ℝ, ENNReal.ofReal (Real.exp (1 / 2 * |p.2|)) ∂R) ≤ 2 := by
    have hm : MeasurePreserving (Prod.snd : Ω × ℝ → ℝ) R L := measurePreserving_snd
    have he : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (1 / 2 * |u|))) :=
      (continuous_abs.measurable.const_mul (1 / 2)).exp.ennreal_ofReal
    rw [hm.lintegral_comp he]
    exact expMeasure_one_exp_half

  let c := heightTailExponent
  have hc : 0 ≤ c := by unfold c heightTailExponent; norm_num
  have hd₀ : 2 * (c / A) ≤ k / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hA).mpr
    unfold c heightTailExponent
    nlinarith only [hAk₀]
  have hd₁ : 2 * (c / A) ≤ 1 / 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hA).mpr
    unfold c heightTailExponent
    linarith only [hA₁]
  have hd₂ : c / A * |m - f| ≤ 1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hA).mpr
    have h := mul_le_mul_of_nonneg_left hfm hc
    have hkA : 4 / k ≤ 128 * A := (div_le_iff₀ hk).mpr (by nlinarith only [hAk₀])
    have hh := mul_le_mul_of_nonneg_left hkA hc
    unfold c heightTailExponent at *
    linarith only [h, hh, hA₁]
  have hpt (p : Ω × ℝ) :
      Real.exp (c * |F p.1 - f| / A) ≤
        Real.exp 1 * ((Real.exp (k / 2 * Y p) + Real.exp (1 / 2 * |p.2|)) / 2) := by
    have h0 : |F p.1 - f| ≤ Y p + |p.2| + |m - f| := by
      have h := abs_add_le (X p - m - p.2) (m - f)
      have h' := abs_sub (X p - m) p.2
      rw [show X p - m - p.2 + (m - f) = F p.1 - f by unfold X; ring] at h
      linarith only [h, h']
    calc
      _ ≤ Real.exp (1 + (c / A * Y p + c / A * |p.2|)) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left h0 (div_nonneg hc hA.le)
        rw [show c * |F p.1 - f| / A = (c / A) * |F p.1 - f| by ring]
        linarith only [h, hd₂]
      _ ≤ _ := by
        rw [Real.exp_add]
        apply mul_le_mul_of_nonneg_left ((exp_add_bound _ _).trans ?_) (Real.exp_pos _).le
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply add_le_add <;> apply Real.exp_le_exp.mpr
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hd₀ (abs_nonneg _)
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hd₁ (abs_nonneg _)
  have hG : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (k / 2 * Y p))) :=
    (hY.const_mul (k / 2)).exp.ennreal_ofReal
  have hG' : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (1 / 2 * |p.2|))) :=
    ((continuous_abs.measurable.comp measurable_snd).const_mul (1 / 2)).exp.ennreal_ofReal
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |F ω - f| / A)) ∂P) ≤ _
  have hG₀ : Measurable (fun ω => ENNReal.ofReal (Real.exp (c * |F ω - f| / A))) :=
    ((((continuous_abs.measurable.comp (hF.sub_const f)).const_mul c).div_const A).exp).ennreal_ofReal
  have hm : MeasurePreserving (Prod.fst : Ω × ℝ → Ω) R P := measurePreserving_fst
  rw [← hm.lintegral_comp hG₀]
  refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hpt p)).trans ?_
  have he (p : Ω × ℝ) :
      ENNReal.ofReal (Real.exp 1 * ((Real.exp (k / 2 * Y p) + Real.exp (1 / 2 * |p.2|)) / 2)) =
        ENNReal.ofReal (Real.exp 1 / 2) *
          (ENNReal.ofReal (Real.exp (k / 2 * Y p)) + ENNReal.ofReal (Real.exp (1 / 2 * |p.2|))) := by
    rw [show Real.exp 1 * ((Real.exp (k / 2 * Y p) + Real.exp (1 / 2 * |p.2|)) / 2) =
      (Real.exp 1 / 2) * (Real.exp (k / 2 * Y p) + Real.exp (1 / 2 * |p.2|)) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  simp_rw [he]
  have hsum : Measurable (fun p : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (k / 2 * Y p)) + ENNReal.ofReal (Real.exp (1 / 2 * |p.2|))) :=
    hG.add hG'
  rw [lintegral_const_mul _ hsum, lintegral_add_left hG]
  refine (mul_le_mul_of_nonneg_left (add_le_add hYhalf hEhalf) bot_le).trans ?_
  rw [show (2 : ℝ≥0∞) + 2 = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold heightTailConstant
  linarith

private theorem height_interval_of_scale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F) (k : ℝ)
    (hk : 0 < k) (hAk : k * (1 + Real.sqrt (variance F P)) ≤ 6)
    (hI : ∀ a b : ℝ, a ≤ b →
      ((P.prod (expMeasure 1)).map (fun p => F p.1 + p.2)).real (Icc a b) ≤ k * (b - a)) :
    let A := 1 + Real.sqrt (variance F P)
    ∀ a b : ℝ, P {ω | F ω ∈ Icc a b} ≤ ENNReal.ofReal (heightTailConstant * (1 + (b - a)) / A) := by
  let L := expMeasure 1
  let : IsProbabilityMeasure L := isProbabilityMeasure_expMeasure one_pos
  let R := P.prod L
  let X := fun p : Ω × ℝ => F p.1 + p.2
  let Q := R.map X
  let s := Real.sqrt (variance F P)
  let A := 1 + s
  have hX : Measurable X := (hF.comp measurable_fst).add measurable_snd
  have hA : 0 < A := by unfold A s; positivity
  have hC : 1024 ≤ heightTailConstant := le_add_of_nonneg_right (by positivity)
  change ∀ a b : ℝ, P {ω | F ω ∈ Icc a b} ≤ ENNReal.ofReal (heightTailConstant * (1 + (b - a)) / A)
  intro a b
  rcases le_or_gt a b with hab | hab
  · have hp : {ω | F ω ∈ Icc a b} ×ˢ Icc (0 : ℝ) 1 ⊆ X ⁻¹' Icc a (b + 1) := by
      intro p hp
      change (a ≤ F p.1 ∧ F p.1 ≤ b) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) at hp
      change a ≤ F p.1 + p.2 ∧ F p.1 + p.2 ≤ b + 1
      exact ⟨by linarith only [hp.1.1, hp.2.1], by linarith only [hp.1.2, hp.2.2]⟩
    have ht' := measure_mono (μ := R) hp
    rw [show R = P.prod L from rfl, Measure.prod_prod, ← Measure.map_apply hX measurableSet_Icc] at ht'
    have hi := hI a (b + 1) (by linarith only [hab])
    change Q.real (Icc a (b + 1)) ≤ _ at hi
    have hh := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (mul_nonneg hk.le (by linarith only [hab]))).mpr hi
    have hs : P {ω | F ω ∈ Icc a b} * (1 / 2 : ℝ≥0∞) ≤
        ENNReal.ofReal (k * (b + 1 - a)) :=
      (mul_le_mul_of_nonneg_left expMeasure_one_Icc bot_le).trans (ht'.trans hh)
    have h2 := (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr hs
    refine h2.trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hA).mpr
    have hj : 0 ≤ 1 + (b - a) := by linarith only [hab]
    have h := mul_le_mul_of_nonneg_right hAk hj
    have h' := mul_le_mul_of_nonneg_right hC hj
    nlinarith only [h, h', hj]
  · have he : {ω | F ω ∈ Icc a b} = ∅ := by rw [Icc_eq_empty hab.not_ge]; rfl
    rw [he, measure_empty]
    exact bot_le

/-- Transfer the median tail and interval estimates for the smoothed law back to the height. -/
public theorem height_quantitative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F) (hFp : MemLp F 2 P)
    (m k : ℝ) (hk : 0 < k) (hk2 : k ≤ 2)
    (ht : ∀ u : ℝ, 0 ≤ u → ((P.prod (expMeasure 1)).map (fun p => F p.1 + p.2))
      {x | u < |x - m|} ≤ ENNReal.ofReal (Real.exp (-k * u)))
    (hI : ∀ a b : ℝ, a ≤ b →
      ((P.prod (expMeasure 1)).map (fun p => F p.1 + p.2)).real (Icc a b) ≤ k * (b - a)) :
    let A := 1 + Real.sqrt (variance F P)
    (∫⁻ ω, ENNReal.ofReal (Real.exp (heightTailExponent * |F ω - (∫ ω', F ω' ∂P)| / A)) ∂P) ≤
      ENNReal.ofReal heightTailConstant ∧
    A ≤ heightTailConstant * (1 + ∫ ω, |F ω - (∫ ω', F ω' ∂P)| ∂P) ∧
    ∀ a b : ℝ, P {ω | F ω ∈ Icc a b} ≤ ENNReal.ofReal (heightTailConstant * (1 + (b - a)) / A) := by
  obtain ⟨hAk, hAk₀, hfm, hMAD⟩ := smoothed_scale_bounds P hF hFp m k hk hk2 ht hI
  exact ⟨height_exp_of_scale P hF m k hk ht hAk₀ hfm, hMAD,
    height_interval_of_scale P hF k hk hAk hI⟩

end KPZ.TailsHeight
