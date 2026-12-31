module

public import KPZ.Proofs.Foundations.LinearField.ModeExtraction
import KPZ.Proofs.Foundations.LinearField.TimeLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import KPZ.Proofs.Foundations.LinearField.Convolution
import KPZ.Proofs.Sec07.Skew.Wick
import Mathlib.MeasureTheory.Integral.Prod

/-! Mode identities for the first and second terms of the skew entry,
using the stationary heat process at unit rate. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Skew

open Foundations Foundations.LinearField

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

@[expose] public noncomputable def modeCovariance (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (m n : Fin 2 → ℤ) (t r : ℝ) : ℂ :=
  if m ≠ 0 ∧ n = -m then
    ((cosineTransform η (d • angularFrequency l m) ^ 2 /
      (l.toReal ^ 2 * ‖angularFrequency l m‖ ^ 2) *
      Real.exp (-‖angularFrequency l m‖ ^ 2 * |t-r| / 2) : ℝ) : ℂ)
  else 0

public theorem heightCoefficient_measurable (η : Mollifier) {d : ℝ}
    (hd : d ∈ Set.Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (m : Fin 2 → ℤ) :
    Measurable (Function.uncurry (heightCoefficient η d ξ 1 m)) := by
  obtain ⟨_, _, h⟩ := stationaryHeatConvolution η d l hd.1 hd.2 hl hlt 1 one_pos 0 1 le_rfl
  have hm := (h Ω P ξ hξ).1
  have hL : Measurable (fun z : (ℝ × Ω) × Plane => stationaryHeatHeight η d 1 ξ z.1.1 z.1.2 z.2) :=
    continuous_eval.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hc : Measurable (fun z : (ℝ × Ω) × Plane => character (-angularFrequency l m) z.2) :=
    (continuous_character _).measurable.comp measurable_snd
  have hG := (Complex.continuous_ofReal.measurable.comp hL).mul hc
  change Measurable (fun z : ℝ × Ω => (((l.toReal ^ 2)⁻¹ : ℝ) : ℂ) * ∫ x in cell l,
    (stationaryHeatHeight η d 1 ξ z.1 z.2 x : ℂ) * character (-angularFrequency l m) x)
  exact measurable_const.mul hG.stronglyMeasurable.integral_prod_right'.measurable

public theorem heightCoefficient_series_ae (η : Mollifier) {d : ℝ}
    (hd : d ∈ Set.Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) :
    let X := fun m => heightCoefficient η d ξ 1 m t
    ∀ᵐ ω ∂P, (∀ j : ℕ, Summable (fun m => (1 + ‖angularFrequency l m‖) ^ j * ‖X m ω‖)) ∧
      ∀ x, HasSum (fun m => X m ω * character (angularFrequency l m) x)
        (stationaryHeatHeight η d 1 ξ t ω x : ℂ) := by
  filter_upwards [complex_height_series_ae hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt one_pos t,
    ae_all_iff.2 (fun m => heightCoefficient_ae hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt one_pos t m)]
    with ω h he
  simpa only [he] using h

private theorem coefficient_gaussian (η : Mollifier) {d : ℝ} (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) :
    IsGaussianProcess (fun (u : ((Fin 2 → ℤ) × ℝ) × Bool) ω =>
      if u.2 then (heightCoefficient η d ξ 1 u.1.1 u.1.2 ω).re
      else (heightCoefficient η d ξ 1 u.1.1 u.1.2 ω).im) P := by
  let hl₀ : 0 < l := zero_lt_one.trans_le hl
  apply (hξ.isGaussianProcess.comp_right (fun u : ((Fin 2 → ℤ) × ℝ) × Bool =>
    modeTest η d hl₀ hlt one_pos u.1.1 u.1.2 u.2)).congr
  rintro ⟨⟨m, t⟩, b⟩
  filter_upwards [heightCoefficient_ae hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt one_pos t m]
    with ω hω
  cases b <;> simp only [Function.comp_apply, hω, Bool.false_eq_true, ite_false, ite_true] <;> rfl

private theorem coefficient_mean (η : Mollifier) {d : ℝ} (hd : d ∈ Set.Ioc (0 : ℝ) 1)
    (hl : 1 ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (m : Fin 2 → ℤ) (t : ℝ) :
    (∫ ω, heightCoefficient η d ξ 1 m t ω ∂P) = 0 :=
  (integral_congr_ae (heightCoefficient_ae hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt one_pos t m)).trans
    (modeNoise_mean hξ.toIsWhiteNoise η d (zero_lt_one.trans_le hl) hlt one_pos m t)

private theorem heightCoefficient_covariance (η : Mollifier) {d : ℝ}
    (hd : d ∈ Set.Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (m n : Fin 2 → ℤ) (t r : ℝ) :
    (∫ ω, heightCoefficient η d ξ 1 m t ω * heightCoefficient η d ξ 1 n r ω ∂P) =
      modeCovariance η d l m n t r := by
  have hm := heightCoefficient_ae hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt one_pos t m
  have hn := heightCoefficient_ae hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt one_pos r n
  let Z := modeNoise η d (zero_lt_one.trans_le hl) hlt one_pos ξ
  calc
    _ = ∫ ω, Z m t ω * Z n r ω ∂P := integral_congr_ae (hm.mul hn)
    _ = _ := by
      simpa only [one_mul, neg_one_mul, modeCovariance] using
        modeNoise_covariance hξ.toIsWhiteNoise η d (zero_lt_one.trans_le hl) hlt one_pos m n t r

/-- Wick's two pairings between the two inside and two outside modes.
A nonzero sum of the inside modes precludes the third pairing. -/
public theorem heightCoefficient_four (η : Mollifier) {d : ℝ}
    (hd : d ∈ Set.Ioc (0 : ℝ) 1) (hl : 1 ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (m n p q : Fin 2 → ℤ) (s t r : ℝ) (hmn : m + n ≠ 0) :
    let X := heightCoefficient η d ξ 1
    (∫ ω, (X m s ω * X n s ω) * (X p t ω * X q r ω) ∂P) =
      modeCovariance η d l m p s t * modeCovariance η d l n q s r +
      modeCovariance η d l m q s r * modeCovariance η d l n p s t := by
  let X := heightCoefficient η d ξ 1
  have he (m n : Fin 2 → ℤ) (t r : ℝ) :
      (∫ ω, X m t ω * X n r ω ∂P) = modeCovariance η d l m n t r :=
    heightCoefficient_covariance η hd hl hlt hξ m n t r
  have hW := integral_four_complex_process (Z := fun u : (Fin 2 → ℤ) × ℝ => X u.1 u.2)
    (coefficient_gaussian η hd hl hlt hξ) (fun u => coefficient_mean η hd hl hlt hξ u.1 u.2)
    (m,s) (n,s) (p,t) (q,r)
  change (∫ ω, (X m s ω * X n s ω) * (X p t ω * X q r ω) ∂P) = _
  dsimp only at hW
  simp only [he] at hW
  have hne : ¬ (m ≠ 0 ∧ n = -m) := fun h => hmn (by rw [h.2, add_neg_cancel])
  have hzero : modeCovariance η d l m n s s = 0 := ite_eq_right hne
  simpa only [hzero, zero_mul, zero_add] using hW

end KPZ.Skew
