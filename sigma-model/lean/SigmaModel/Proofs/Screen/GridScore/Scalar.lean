module

public import SigmaModel.Proofs.Screen.Fixing.Closed.ScreenFix
public import SigmaModel.Proofs.Screen.Fixing.Scalar
public import SigmaModel.Proofs.Bg.Laws.Kernel.Continuous
public import SigmaModel.Proofs.Tools.SphereBasics.Fibres
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith

/-!
Scalar conditional means for ScreenGridProjectedScore, L6096–L6101 and L6109–L6113.
The constant test in the scalar graph gives a lower bound by the squared mean.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace SigmaModel.ScreenGridScore

open Bg FormCalc

variable {n t w : ℕ}

private noncomputable def constantForm (ι : Type) [Fintype ι] (n : ℕ)
    (c : ℝ) : Smooth ℝ ι n 0 :=
  ⟨fun _ => ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (ι → Amb n) ℝ (Fin 0) c,
    contDiff_const⟩

theorem mean_sq_le_minCost {ι : Type} [Fintype ι] (ν : Measure (Config ι n))
    [IsProbabilityMeasure ν] (s : ι → ℝ) {F : Config ι n → ℝ} (hF : Continuous F) :
    (∫ q, F q ∂ν) ^ 2 ≤ minCost s (funCls ν F) := by
  let m := ∫ q, F q ∂ν
  let a := constantForm ι n m
  have hv (q : Config ι n) (I : Idx ι n 0) : a.val q I = m := rfl
  have he (q : Config ι n) (I : Idx ι n 1) : a.ext s q I = 0 := by
    simp [a, constantForm, Smooth.ext]
  have h := ScreenFixing.fibreDual_le_minCost ν s F a
  rw [ScreenFixing.fibreDual_integral ν s hF, show (fun q : Config ι n =>
      2 * F q * a.val q default - a.val q default ^ 2 - ∑ I, a.ext s q I ^ 2) =
      fun q => (2 * m) * F q - m ^ 2 from by
        funext q
        simp only [hv, he, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, sub_zero]
        ring] at h
  rw [integral_sub ((Tools.integrable_continuous_config hF).const_mul _) (integrable_const _),
    integral_const_mul, integral_const] at h
  change m ^ 2 ≤ _
  change 2 * m * m - (ν Set.univ).toReal • m ^ 2 ≤ _ at h
  simp only [measure_univ, ENNReal.toReal_one, one_smul] at h
  linarith

/-- The unweighted conditional expectation of a continuous test is continuous. -/
theorem conditional_mean_continuous (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    {F : Config (Site t w) n → ℝ} (hF : Continuous F) :
    Continuous (fun η => ∫ q, F (glue X q η) ∂condLaw β X η) := by
  have h := CondUpdateContinuous.proof n t w hn β X ⟨F, hF⟩
  convert h using 1
  funext η
  change _ = ∫ q, F q ∂condUpdate β X η
  rw [condUpdate, integral_map (continuous_glue X η).measurable.aemeasurable
    hF.aestronglyMeasurable]

private theorem weighted_one (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) :
    screenWeightedLaw β X η (fun _ => 1) = condLaw β X η := by
  simp [screenWeightedLaw]

/-- At zero speed on the observed sites the inverse bounds the squared projected mean. -/
theorem projected_mean_le_liminf (hn : 3 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 1 ≤ h)
    (X E : Finset (Site t w)) (hE : E ⊆ X) (η : Config (Site t w) n)
    {F : Config (Site t w) n → ℝ} (hF : Continuous F) :
    (∫ q, (∫ u, F (glue (X \ E) u (glue X q η))
          ∂condLaw β (X \ E) (glue X q η)) ^ 2 ∂condLaw β X η) ≤
      liminf (fun ε => screenScalarInverse β X η (fun _ => 1) F
        (screenSpeed h ε (1 / 100) E)) (𝓝[>] 0) := by
  let I := X \ E
  have hi (q : Config X n) :
      (∫ u, F (glue I u (glue X q η)) ∂condLaw β I (glue X q η)) ^ 2 ≤
        screenScalarInverse β I (glue X q η) (fun _ => 1) F (fun _ => h) := by
    let := isProbabilityMeasure_condLaw (by omega : 0 < n) β I (glue X q η)
    unfold screenScalarInverse
    rw [congrArg (fun ν : Measure (Config I n) =>
      minCost (fun _ : I => h / √β) (funCls ν (fun u => F (glue I u (glue X q η)))))
      (weighted_one β I (glue X q η))]
    exact mean_sq_le_minCost (condLaw β I (glue X q η)) (fun _ => h / √β)
      (hF.comp (continuous_glue I (glue X q η)))
  have hfix := ScreenFix.proof n t w β h (1 / 100) X E hn hβ hh
    (by norm_num) (by norm_num) hE η (fun _ => 1) F continuous_const
    (fun _ => zero_le_one) hF (fun _ _ _ => rfl)
  have hint := (ScreenFixDual.proof n t w β h (1 / 100) X E hn hβ hh
    (by norm_num) (by norm_num) hE η (fun _ => 1) F continuous_const
    (fun _ => zero_le_one) hF (fun _ _ _ => rfl)).1
  simp only [one_mul] at hfix hint
  let := isProbabilityMeasure_condLaw (by omega : 0 < n) β X η
  refine (integral_mono (Tools.integrable_continuous_config ?_) hint hi).trans hfix
  exact ((conditional_mean_continuous (by omega) β I hF).comp
    (continuous_glue X η)).pow 2

/-- Fatou's inequality in the form needed for the limit of positive speeds. -/
theorem integral_le_of_liminf {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : Ω → ℝ} {F : ℝ → Ω → ℝ} (hV : Integrable V μ) (hV₀ : ∀ η, 0 ≤ V η)
    (hF : ∀ ε, Measurable (F ε)) (hF₀ : ∀ ε η, 0 ≤ F ε η)
    (hlim : ∀ η, V η ≤ liminf (fun ε => F ε η) (𝓝[>] 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable (F ε) μ ∧ ∫ η, F ε η ∂μ ≤ C) :
    (∫ η, V η ∂μ) ≤ C := by
  have hpoint (η : Ω) : ENNReal.ofReal (V η) ≤
      liminf (fun ε => ENNReal.ofReal (F ε η)) (𝓝[>] 0) := by
    apply (le_liminf_iff).2
    intro y hy
    have hy' : y ≠ ⊤ := ne_top_of_lt hy
    have hv : y.toReal < V η := by
      by_contra! hc
      exact hy.not_ge ((ENNReal.ofReal_le_iff_le_toReal hy').2 hc)
    have hb : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) (fun ε => F ε η) :=
      ⟨0, eventually_map.mpr (.of_forall fun ε => hF₀ ε η)⟩
    filter_upwards [eventually_lt_of_lt_liminf (hv.trans_le (hlim η)) hb] with ε he
    rw [← ENNReal.ofReal_toReal hy']
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg he)).2 he
  have hf := (lintegral_mono (μ := μ) hpoint).trans
    (lintegral_liminf_le (fun ε => (hF ε).ennreal_ofReal))
  have hb : liminf (fun ε => ∫⁻ η, ENNReal.ofReal (F ε η) ∂μ) (𝓝[>] 0) ≤
      ENNReal.ofReal C := by
    apply liminf_le_of_frequently_le'
    apply hbound.frequently.mono
    intro ε hε
    rw [← ofReal_integral_eq_lintegral_ofReal hε.1 (.of_forall (hF₀ ε))]
    exact ENNReal.ofReal_le_ofReal hε.2
  have he := hf.trans hb
  rw [← ofReal_integral_eq_lintegral_ofReal hV (.of_forall hV₀)] at he
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 he

/-- The scalar minimum on each fibre is measurable in the exterior. -/
theorem scalar_inverse_measurable (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    {F : Config (Site t w) n → ℝ} (hF : Continuous F) (s : Site t w → ℝ) :
    Measurable (fun η => screenScalarInverse β X η (fun _ => 1) F s) := by
  obtain ⟨κ, hκ, he⟩ := Tools.screenWeightedLaw_kernel hn β X (fun _ => 1)
    measurable_const
  have hfin (η : Config (Site t w) n) : IsFiniteMeasure (κ η) := by
    rw [he, weighted_one]
    let := isProbabilityMeasure_condLaw hn β X η
    infer_instance
  let W : Config (Site t w) n × Config X n → Idx X n 0 → ℝ :=
    fun z => funArr (F (glue X z.2 z.1))
  have hW : Measurable W := by
    apply Measurable.of_eval
    intro I
    exact hF.measurable.comp (LawKernel.continuous_glue_joint X).measurable
  have h := (FibreMeasurable.proof ℝ X n 0 _ κ hfin (fun x => s x / √β) W hW).1.pow_const 2
  convert h using 1
  funext η
  exact congrArg (fun ν : Measure (Config X n) =>
    minCost (fun x : X => s x / √β) (funCls ν (fun q => F (glue X q η)))) (he η).symm

end SigmaModel.ScreenGridScore

