module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Clipping the logarithm of the confined mass gives a bounded approximation. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Spread

@[expose] public noncomputable def cappedDist (a b : ℝ) : ℝ := min 1 |a - b|

public theorem cappedDist_nonneg (a b : ℝ) : 0 ≤ cappedDist a b :=
  le_min zero_le_one (abs_nonneg _)

public theorem cappedDist_le_one (a b : ℝ) : cappedDist a b ≤ 1 := min_le_left _ _

public theorem cappedDist_comm (a b : ℝ) : cappedDist a b = cappedDist b a := by
  rw [cappedDist, cappedDist, abs_sub_comm]

public theorem cappedDist_triangle (a b c : ℝ) :
    cappedDist a c ≤ cappedDist a b + cappedDist b c := by
  by_cases hab : |a - b| ≤ 1
  · by_cases hbc : |b - c| ≤ 1
    · simp only [cappedDist, min_eq_right hab, min_eq_right hbc]
      exact (min_le_right _ _).trans (abs_sub_le a b c)
    · have h : cappedDist b c = 1 := min_eq_left (le_of_not_ge hbc)
      rw [h]
      linarith [cappedDist_le_one a c, cappedDist_nonneg a b]
  · have h : cappedDist a b = 1 := min_eq_left (le_of_not_ge hab)
    rw [h]
    linarith [cappedDist_le_one a c, cappedDist_nonneg b c]

public theorem measurable_cappedDist {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => cappedDist (f ω) (g ω)) :=
  measurable_const.min (continuous_abs.measurable.comp (hf.sub hg))

public theorem integrable_cappedDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Integrable (fun ω => cappedDist (f ω) (g ω)) P :=
  (integrable_const 1).mono' (measurable_cappedDist hf hg).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cappedDist_nonneg _ _)]
      exact cappedDist_le_one (f ω) (g ω))

@[expose] public noncomputable def clip (L x : ℝ) : ℝ := max (-L) (min L x)

private theorem abs_clip_sub_le {L x y : ℝ} (hx : |x| ≤ L) :
    |x - clip L y| ≤ |x - y| := by
  have ⟨hl, hh⟩ := abs_le.mp hx
  rcases le_or_gt y (-L) with h | h
  · rw [clip, max_eq_left ((min_le_right _ _).trans h), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rcases le_or_gt L y with h' | h'
    · rw [clip, min_eq_left h', max_eq_right (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [clip, min_eq_right h'.le, max_eq_right h.le]

private theorem neg_log_one_sub_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) :
    -Real.log (1 - r) ≤ 2 * r := by
  have hp : 0 < 1 - r := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  apply h.trans
  rw [inv_eq_one_div, div_sub_one hp.ne', sub_sub_cancel]
  exact (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg hr (show 0 ≤ 1 - 2 * r by linarith)])

public theorem clipping_error {A L : ℝ} (hA : 1 ≤ A) (hL : 0 < L)
    {m m' : ℝ≥0∞} (hm : m ≠ 0) (hmt : m ≠ ⊤) (hle : m' ≤ m) (shift : ℝ) :
    let x := (Real.log m.toReal - shift) / A
    let x' := clip L ((Real.log m'.toReal - shift) / A)
    cappedDist x x' ≤ |x| / L + 2 * (1 - m⁻¹ * m').toReal := by
  dsimp only
  set x := (Real.log m.toReal - shift) / A
  set q := m⁻¹ * m'
  have hq : q ≤ 1 := by
    calc
      q ≤ m⁻¹ * m := mul_le_mul_of_nonneg_left hle zero_le
      _ = 1 := ENNReal.inv_mul_cancel hm hmt
  set r := (1 - q).toReal
  have hr : r = 1 - q.toReal := by
    unfold r
    rw [ENNReal.toReal_sub_of_le hq ENNReal.one_ne_top, ENNReal.toReal_one]
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  rcases le_or_gt |x| L with hx | hx
  · rcases le_or_gt r (1 / 2) with ht | ht
    · have hqr : 0 < q.toReal := by linarith
      have hmq : m * q = m' := by
        dsimp only [q]
        rw [← mul_assoc, ENNReal.mul_inv_cancel hm hmt, one_mul]
      have hmp : 0 < m.toReal := ENNReal.toReal_pos hm hmt
      have he : Real.log m'.toReal = Real.log m.toReal + Real.log q.toReal := by
        rw [← hmq, ENNReal.toReal_mul, Real.log_mul hmp.ne' hqr.ne']
      have hlog : Real.log q.toReal ≤ 0 := Real.log_nonpos hqr.le
        (by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top hq)
      have hd : x - (Real.log m'.toReal - shift) / A = -Real.log q.toReal / A := by
        unfold x
        rw [he, ← sub_div]
        congr 1
        ring
      have hA' : 0 < A := zero_lt_one.trans_le hA
      calc
        _ ≤ |x - clip L ((Real.log m'.toReal - shift) / A)| := min_le_right _ _
        _ ≤ |x - (Real.log m'.toReal - shift) / A| := abs_clip_sub_le hx
        _ = -Real.log q.toReal / A := by rw [hd, abs_of_nonneg (div_nonneg (neg_nonneg.mpr hlog) hA'.le)]
        _ ≤ 2 * r := (div_le_self (neg_nonneg.mpr hlog) hA).trans (by
          rw [show q.toReal = 1 - r by linarith]
          exact neg_log_one_sub_le hr0 ht)
        _ ≤ _ := le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hL.le)
    · exact (cappedDist_le_one _ _).trans (by linarith [div_nonneg (abs_nonneg x) hL.le])
  · have h := (le_div_iff₀ hL).2 (by linarith : 1 * L ≤ |x|)
    exact (cappedDist_le_one _ _).trans (le_add_of_le_of_nonneg h (by positivity))

private theorem independent_pair_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g P) :
    (∫ p : Ω × Ω, cappedDist (f p.1) (g p.2) ∂P.prod P) =
      ∫ ω, cappedDist (f ω) (g ω) ∂P := by
  let D (p : ℝ × ℝ) := cappedDist p.1 p.2
  have hm : Measurable D := measurable_cappedDist measurable_fst measurable_snd
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 hi
  rw [Measure.map_prod_map P P hf hg] at hmap
  change Measure.map (fun ω => (f ω, g ω)) P =
    Measure.map (fun p : Ω × Ω => (f p.1, g p.2)) (P.prod P) at hmap
  have hl : Measurable (fun p : Ω × Ω => (f p.1, g p.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  calc
    _ = ∫ p, D p ∂Measure.map (fun p : Ω × Ω => (f p.1, g p.2)) (P.prod P) :=
      (integral_map hl.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := by
      rw [← hmap]
      exact integral_map (hf.prodMk hg).aemeasurable hm.aestronglyMeasurable

/-- At fixed initial height, the spread between independent copies of one endpoint
is bounded by twice the spread between the two independent local endpoints. -/
public theorem independent_comparison {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun f g P) :
    (∫ p : Ω × Ω, cappedDist (f p.1) (f p.2) ∂P.prod P) ≤
      2 * ∫ ω, cappedDist (f ω) (g ω) ∂P := by
  let F (a b : Ω) := cappedDist (f a) (f b)
  let G (a c : Ω) := cappedDist (f a) (g c)
  have hg' := integrable_cappedDist (hf.comp measurable_fst) (hg.comp measurable_snd)
    (P := P.prod P)
  have hf' := integrable_cappedDist (hf.comp measurable_fst) (hf.comp measurable_snd)
    (P := P.prod P)
  have hfg (a b : Ω) : F a b ≤ (∫ c, G a c ∂P) + ∫ c, G b c ∂P := by
    have ha := integrable_cappedDist (measurable_const (a := f a)) hg (P := P)
    have hb := integrable_cappedDist (measurable_const (a := f b)) hg (P := P)
    rw [← integral_add ha hb, ← show (∫ _ : Ω, F a b ∂P) = F a b by simp]
    apply integral_mono (integrable_const _) (ha.add hb)
    intro c
    exact (cappedDist_triangle (f a) (g c) (f b)).trans_eq (by
      rw [cappedDist_comm (g c) (f b), Pi.add_apply])
  have hGa : Integrable (fun a => ∫ c, G a c ∂P) P := hg'.integral_prod_left
  calc
    _ ≤ ∫ p : Ω × Ω, ((∫ c, G p.1 c ∂P) + ∫ c, G p.2 c ∂P) ∂P.prod P :=
      integral_mono hf' ((measurePreserving_fst.integrable_comp_of_integrable hGa).add
        (measurePreserving_snd.integrable_comp_of_integrable hGa)) (fun p => hfg p.1 p.2)
    _ = _ := by
      have hproj {j : Ω × Ω → Ω} (hj : MeasurePreserving j (P.prod P) P) :
          (∫ p, ∫ c, G (j p) c ∂P ∂P.prod P) = ∫ a, ∫ c, G a c ∂P ∂P := by
        have hm : AEStronglyMeasurable (fun a => ∫ c, G a c ∂P)
            ((P.prod P).map j) := hj.map_eq.symm ▸ hGa.aestronglyMeasurable
        exact (integral_map hj.measurable.aemeasurable hm).symm.trans
          (congrArg (integral · (fun a => ∫ c, G a c ∂P)) hj.map_eq)
      have hsum := integral_add (measurePreserving_fst.integrable_comp_of_integrable hGa)
        (measurePreserving_snd.integrable_comp_of_integrable hGa)
      change (∫ p : Ω × Ω, (∫ c, G p.1 c ∂P) + (∫ c, G p.2 c ∂P) ∂P.prod P) = _ at hsum
      rw [hsum]
      simp only [Function.comp_apply]
      rw [hproj measurePreserving_fst, hproj measurePreserving_snd]
      have he := (integral_prod (fun p : Ω × Ω => G p.1 p.2) hg').symm
      rw [he, independent_pair_integral hf hg hi, two_mul]

end KPZ.Spread
