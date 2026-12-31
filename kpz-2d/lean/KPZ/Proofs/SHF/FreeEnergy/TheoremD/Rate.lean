module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Theorem D of the SHF paper: from `L^p` bounds of order `T^{1/2-δ}` to limits in `L^p`

Elementary tools for the proofs of Theorem D(a) and (d) (`paper-shf/sections/06-fluctuations.tex:
185-195`): "`‖X_T - γT‖_p ≤ C + C T^{1/2-δ}`, so `X_T/T → γ` in every `L^p`".

* `tendsto_rate`: `(K + K'(λT)^a)/T → 0` for `a < 1`;
* `tendsto_eLpNorm_div`: if `‖X_T - cT‖_p ≤ g(T)` eventually and `g(T)/T → 0`, then
  `‖X_T/T - c‖_p → 0`;
* `eLpNorm_add_le_ofReal`: the triangle inequality for bounds `ENNReal.ofReal a`;
* `eLpNorm_le_of_abs_le`: a bounded measurable function has `‖f‖_p ≤ K` under a probability.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF.TheoremDProof

/-- `(K + K'(λT)^a)/T → 0` as `T → ∞`, for `λ ≥ 0` and `a < 1`. -/
theorem tendsto_rate (K K' l a : ℝ) (hl : 0 ≤ l) (ha : a < 1) :
    Tendsto (fun T : ℝ => (K + K' * (l * T) ^ a) / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => K / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun T : ℝ => K' * l ^ a * T ^ (-(1 - a))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - a)).const_mul (K' * l ^ a)
  refine (by simpa using h1.add h2 : Tendsto (fun T : ℝ =>
    K / T + K' * l ^ a * T ^ (-(1 - a))) atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [Real.mul_rpow hl hT.le, add_div, show -(1 - a) = a - 1 by ring,
    Real.rpow_sub_one hT.ne']
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `‖X_T - cT‖_p ≤ g(T)` eventually and `g(T)/T → 0`, then `‖X_T/T - c‖_p → 0`. -/
theorem tendsto_eLpNorm_div {X : ℝ → Ω → ℝ} {c : ℝ} {g : ℝ → ℝ} {p : ℝ≥0∞}
    (hg : Tendsto (fun T => g T / T) atTop (𝓝 0))
    (h : ∀ᶠ T in atTop, eLpNorm (fun ω => X T ω - c * T) p P ≤ ENNReal.ofReal (g T)) :
    Tendsto (fun T => eLpNorm (fun ω => X T ω / T - c) p P) atTop (𝓝 0) := by
  have hup : Tendsto (fun T => ENNReal.ofReal (g T / T)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h, eventually_gt_atTop 0] with T hT hT0
  have he : (fun ω => X T ω / T - c) = T⁻¹ • (fun ω => X T ω - c * T) := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.2 hT0.le)]
  calc ENNReal.ofReal T⁻¹ * eLpNorm (fun ω => X T ω - c * T) p P
      ≤ ENNReal.ofReal T⁻¹ * ENNReal.ofReal (g T) := by gcongr
    _ ≤ ENNReal.ofReal (g T / T) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hT0.le), inv_mul_eq_div]

/-- The triangle inequality for bounds of the form `ENNReal.ofReal a`. -/
theorem eLpNorm_add_le_ofReal {f g : Ω → ℝ} {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal a)
    (hg : eLpNorm g (ENNReal.ofReal p) P ≤ ENNReal.ofReal b) :
    eLpNorm (fun ω => f ω + g ω) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (a + b) := by
  refine (eLpNorm_add_le (f := f) (g := g) (ENNReal.one_le_ofReal.2 hp)).trans ?_
  rw [ENNReal.ofReal_add ha hb]
  gcongr

/-- A bounded measurable function has `‖f‖_p ≤ K` under a probability measure. -/
theorem eLpNorm_le_of_abs_le [IsProbabilityMeasure P] {f : Ω → ℝ} {K : ℝ} {p : ℝ≥0∞}
    (hf : Measurable f) (hK : ∀ ω, |f ω| ≤ K) :
    eLpNorm f p P ≤ ENNReal.ofReal K := by
  refine (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable
    (Eventually.of_forall fun ω => (Real.norm_eq_abs (f ω)).le.trans (hK ω))).trans ?_
  simp

end KPZ.SHF.TheoremDProof
