module

public import SigmaModel.Proofs.Screen.GridScore.Scalar
public import SigmaModel.Proofs.Bg.Forms.Links.LinkFields
public import SigmaModel.Proofs.Screen.HoleLabel.Pieces
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrability and the limit of positive speeds, e.scr.hole, L5869 and L5886–L5891. -/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

namespace SigmaModel.ScreenHole

open Bg FormCalc

variable {n t w : ℕ}

/-- The scalar graph minimum for a continuous nonnegative weight is measurable in the exterior. -/
theorem scalar_inverse_measurable (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    {W G : Config (Site t w) n → ℝ} (hW : Continuous W) (hG : Continuous G)
    (s : Site t w → ℝ) :
    Measurable (fun η => screenScalarInverse β X η W G s) := by
  obtain ⟨κ, hκ, he⟩ := Tools.screenWeightedLaw_kernel hn β X W hW.measurable
  obtain ⟨C,hC⟩ := (isCompact_range hW).bddAbove
  have hf (η : Config (Site t w) n) : IsFiniteMeasure (κ η) := by
    rw [he]
    exact Tools.screenWeightedLaw_finite hn X η W fun q => hC ⟨q,rfl⟩
  let F : Config (Site t w) n × Config X n → Idx X n 0 → ℝ :=
    fun z => funArr (G (glue X z.2 z.1))
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro I
    exact hG.measurable.comp (LawKernel.continuous_glue_joint X).measurable
  have h := (FibreMeasurable.proof ℝ X n 0 _ κ hf (fun x => s x / √β) F hF).1.pow_const 2
  convert h using 1
  funext η
  exact congrArg (fun ν : Measure (Config X n) =>
    minCost (fun x : X => s x / √β) (funCls ν fun q => G (glue X q η))) (he η).symm

private theorem funCls_norm_sq {ι : Type} [Fintype ι] {ν : Measure (Config ι n)}
    {G : Config ι n → ℝ} (hG : MemLp G 2 ν) :
    ‖funCls ν G‖ ^ 2 = ∫ q, G q ^ 2 ∂ν := by
  have h := FormLinks.fun_isClass hG
  have he := ((FieldClass.proof ℝ ι n 0 ν).2.1 _ _ _ _ h h).2
  rw [real_inner_self_eq_norm_sq] at he
  simpa [funArr, pow_two] using he

/-- A scalar inverse is bounded by the square of the scalar test integrated on its fibre. -/
theorem scalar_inverse_le_integral (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) {W G : Config (Site t w) n → ℝ}
    (hW : Continuous W) (hG : Continuous G) (s : Site t w → ℝ) :
    screenScalarInverse β X η W G s ≤
      ∫ q, G (glue X q η) ^ 2 ∂screenWeightedLaw β X η W := by
  obtain ⟨C,hC⟩ := (isCompact_range hW).bddAbove
  let ν := screenWeightedLaw β X η W
  let : IsFiniteMeasure ν := Tools.screenWeightedLaw_finite hn X η W (fun q => hC ⟨q,rfl⟩)
  let F := fun q : Config X n => G (glue X q η)
  have hF : MemLp F 2 ν := (hG.comp (continuous_glue X η)).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  exact (ScreenFixing.minCost_bounds (fun x : X => s x / √β) (funCls ν F)).2.trans_eq
    (funCls_norm_sq hF)

/-- Uniform in the speeds, for fixed continuous tests and a bounded nonnegative weight. -/
theorem scalar_inverse_bound (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    {W G : Config (Site t w) n → ℝ} (hW : Continuous W) (hG : Continuous G)
    (hW₀ : ∀ q, 0 ≤ W q) (s : Site t w → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η, 0 ≤ screenScalarInverse β X η W G s ∧
      screenScalarInverse β X η W G s ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_range (hW.mul (hG.pow 2))).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun η => ⟨sq_nonneg _, ?_⟩⟩
  refine (scalar_inverse_le_integral hn β X η hW hG s).trans ?_
  rw [Tools.integral_weighted_fibre X η W hW.measurable hW₀]
  let := isProbabilityMeasure_condLaw hn β X η
  have hcont : Continuous (fun q : Config X n => W (glue X q η) • G (glue X q η)^2) :=
    (hW.comp (continuous_glue X η)).smul ((hG.comp (continuous_glue X η)).pow 2)
  calc
    _ ≤ ∫ _ : Config X n, max 0 C ∂condLaw β X η :=
      integral_mono (Tools.integrable_continuous_config hcont) (integrable_const _) fun q =>
        (hC ⟨glue X q η,rfl⟩).trans (le_max_right _ _)
    _ = _ := by simp

/-- The averaged fixing inequality including measurability and finite integrals. -/
theorem averaged_fix (hn : 3 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 1 ≤ h)
    (X E : Finset (Site t w)) (hEX : E ⊆ X)
    (W G : Config (Site t w) n → ℝ) (hW : Continuous W) (hW₀ : ∀ q, 0 ≤ W q)
    (hG : Continuous G) (hWE : ∀ q q', Set.EqOn q q' E → W q = W q')
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ ε : ℝ, 0 < ε → ε < 1/100 →
      (∫ η, screenScalarInverse β X η W G (screenSpeed h ε (1/100) E) ∂μ) ≤ C) :
    let F := fun η => W η * screenScalarInverse β (X \ E) η (fun _ => 1) G (fun _ => h)
    Integrable F μ ∧ (∫ η, F η ∂μ) ≤ C := by
  intro F
  let I := X \ E
  let V := fun η => screenScalarInverse β I η (fun _ => 1) G (fun _ => h)
  have hV : Measurable V :=
    scalar_inverse_measurable (by omega : 0 < n) β I (W := fun _ => 1) continuous_const hG _
  obtain ⟨D,hD,hDb⟩ := scalar_inverse_bound (by omega : 0 < n) β I (W := fun _ => 1)
    continuous_const
    hG (fun _ => zero_le_one) (fun _ => h)
  obtain ⟨M,hM⟩ := (isCompact_range hW).bddAbove
  have hF₀ (η) : 0 ≤ F η := mul_nonneg (hW₀ η) (hDb η).1
  have hF : Integrable F μ := by
    apply Integrable.of_bound (hW.measurable.mul hV).aestronglyMeasurable (max 0 M * D)
    apply Eventually.of_forall
    intro η
    change ‖F η‖ ≤ max 0 M * D
    rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ η)]
    exact mul_le_mul ((hM ⟨η,rfl⟩).trans (le_max_right _ _)) (hDb η).2 (hDb η).1
      (le_max_left _ _)
  refine ⟨hF, ?_⟩
  let P := fun η => ∫ q, F (glue X q η) ∂condLaw β X η
  obtain ⟨_,hPi,hPe⟩ := CondLawFubini.proof n t w (by omega) β μ X hμ ℝ F hF
  have hP₀ (η) : 0 ≤ P η := integral_nonneg fun q => hF₀ _
  let U (ε : ℝ) (η : Config (Site t w) n) :=
    screenScalarInverse β X η W G (screenSpeed h ε (1/100) E)
  have hU (ε : ℝ) : Measurable (U ε) :=
    scalar_inverse_measurable (by omega) β X hW hG _
  have hU₀ (ε : ℝ) (η : Config (Site t w) n) : 0 ≤ U ε η := sq_nonneg _
  have hlim (η) : P η ≤ liminf (fun ε => U ε η) (𝓝[>] 0) :=
    ScreenFix.proof n t w β h (1/100) X E hn hβ hh (by norm_num) (by norm_num)
      hEX η W G hW hW₀ hG hWE
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1/100 :=
    (show ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi (0 : ℝ) from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/100)).filter_mono nhdsWithin_le_nhds)
  rw [← hPe]
  apply ScreenGridScore.integral_le_of_liminf hPi hP₀ hU hU₀ hlim hC
  filter_upwards [hev] with ε hε
  obtain ⟨D,hD,hDb⟩ := scalar_inverse_bound (by omega : 0 < n) β X hW hG hW₀
    (screenSpeed h ε (1/100) E)
  refine ⟨Integrable.of_bound (hU ε).aestronglyMeasurable D (.of_forall fun η => ?_),
    hbound ε hε.1 hε.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (hU₀ ε η)]
  exact (hDb η).2

end SigmaModel.ScreenHole
