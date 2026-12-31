module

public import SigmaModel.Proofs.Grad.ProjectionOmissions.Derivative
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Bounds
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The derivative of the projected test in one coarse direction (P2:L3581–3583)

Cauchy–Schwarz first at a point of the coupling, with a weight on the sites, and then in the law.
-/

public section

open MeasureTheory Set SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad
open SigmaModel.HistoryRegularIntegral SigmaModel.CompactMinimumTools

namespace SigmaModel.GradProjectionOmissions

/-- Cauchy–Schwarz for an integral which is dominated by a geometric mean. -/
theorem norm_integral_sq_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {X : α → E} {P Q : α → ℝ}
    (hP : Integrable P μ) (hQ : Integrable Q μ) (hP0 : ∀ᵐ z ∂μ, 0 ≤ P z)
    (hQ0 : ∀ z, 0 ≤ Q z) (h : ∀ᵐ z ∂μ, ‖X z‖ ^ 2 ≤ P z * Q z) :
    ‖∫ z, X z ∂μ‖ ^ 2 ≤ (∫ z, P z ∂μ) * ∫ z, Q z ∂μ := by
  have hmem {R : α → ℝ} (hR : Integrable R μ) (hR0 : ∀ᵐ z ∂μ, 0 ≤ R z) :
      MemLp (fun z => Real.sqrt (R z)) (ENNReal.ofReal 2) μ ∧
        ∫ z, Real.sqrt (R z) ^ (2 : ℝ) ∂μ = ∫ z, R z ∂μ := by
    have hae : (fun z => Real.sqrt (R z) ^ 2) =ᵐ[μ] R :=
      hR0.mono fun z hz => Real.sq_sqrt hz
    constructor
    · rw [ENNReal.ofReal_ofNat]
      exact (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable hR.aestronglyMeasurable)).mpr
        (hR.congr hae.symm)
    · refine integral_congr_ae (hae.mono fun z hz => ?_)
      simpa only [Real.rpow_two] using hz
  obtain ⟨hPm, hPi⟩ := hmem hP hP0
  obtain ⟨hQm, hQi⟩ := hmem hQ (Filter.Eventually.of_forall hQ0)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun z => Real.sqrt_nonneg (P z))
    (Filter.Eventually.of_forall fun z => Real.sqrt_nonneg (Q z)) hPm hQm
  rw [hPi, hQi, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  have hle : ‖∫ z, X z ∂μ‖ ≤ Real.sqrt (∫ z, P z ∂μ) * Real.sqrt (∫ z, Q z ∂μ) := by
    refine le_trans ?_ hH
    rw [ENNReal.ofReal_ofNat] at hPm hQm
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun z => norm_nonneg _) (hPm.integrable_mul hQm) ?_)
    filter_upwards [h, hP0] with z hz hz0
    rw [← Real.sqrt_mul hz0]
    exact Real.le_sqrt_of_sq_le hz
  have hPI : 0 ≤ ∫ z, P z ∂μ := integral_nonneg_of_ae hP0
  have hQI : 0 ≤ ∫ z, Q z ∂μ := integral_nonneg hQ0
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hPI, Real.sq_sqrt hQI]

variable {g : Grid} {n : ℕ} {A : RegularData g n} {G : State g.X g.Y n → ℂ}

private theorem ambient_join (r : State g.X g.Y n) :
    Bg.ambientConfig (joinState r) =
      Sum.elim (Bg.ambientConfig r.1) (Bg.ambientConfig r.2) := by
  funext z
  cases z <;> rfl

private theorem differentiableAt_pair
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A))
    {q : Config g.X n} (hq : q ∈ chart A.t.τ) (V : Config g.Y n) :
    DifferentiableAt ℝ (normalizedExtension (G ∘ splitState))
      (Bg.ambientConfig (joinState (q, V))) := by
  rw [ambient_join]
  exact (hG.contDiffAt (isOpen_pairChart.mem_nhds (elim_mem_pairChart
    (chart_ambient_coe _ hq) fun y => CompactLocalCentres.spin_ne_zero (V y)))).differentiableAt
    (by simp)

/-- The squared site derivatives of the smooth test are continuous on the fine chart. -/
theorem continuousOn_siteSq
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A))
    (V : Config g.Y n) (z : g.X ⊕ g.Y) :
    ContinuousOn (fun q : Config g.X n =>
      complexSiteSq (G ∘ splitState) (joinState (q, V)) z) (chart A.t.τ) := by
  have hjoin : Continuous (fun q : Config g.X n => joinState (q, V)) := by
    refine continuous_pi fun a => ?_
    cases a with
    | inl x => exact continuous_apply x
    | inr y => exact continuous_const
  have hamb : Continuous (fun q : Config g.X n => Bg.ambientConfig (joinState (q, V))) :=
    (continuous_pi fun a => continuous_subtype_val.comp (continuous_apply a)).comp hjoin
  have hmaps : MapsTo (fun q : Config g.X n => Bg.ambientConfig (joinState (q, V)))
      (chart A.t.τ) (pairChart A) := fun q hq => by
    change Bg.ambientConfig (joinState (q, V)) ∈ pairChart A
    rw [ambient_join]
    exact elim_mem_pairChart (chart_ambient_coe _ hq)
      fun y => CompactLocalCentres.spin_ne_zero (V y)
  have hD : ContinuousOn (fun q : Config g.X n =>
      fderiv ℝ (normalizedExtension (G ∘ splitState)) (Bg.ambientConfig (joinState (q, V))))
      (chart A.t.τ) :=
    (hG.continuousOn_fderiv_of_isOpen isOpen_pairChart (by simp)).comp hamb.continuousOn hmaps
  have hdir (j : Fin n) : Continuous (fun q : Config g.X n =>
      siteDir (joinState (q, V)) z j) := by
    have hq : Continuous (fun q : Config g.X n => (joinState (q, V) z : Amb n)) :=
      continuous_subtype_val.comp ((continuous_apply z).comp hjoin)
    have hs : Continuous (fun q : Config g.X n =>
        Bg.spinProj (joinState (q, V) z : Amb n) (EuclideanSpace.single j 1)) := by
      have hi : Continuous (fun q : Config g.X n =>
          inner ℝ (joinState (q, V) z : Amb n) (EuclideanSpace.single j (1 : ℝ))) :=
        Continuous.inner (𝕜 := ℝ) hq continuous_const
      unfold Bg.spinProj
      exact continuous_const.sub (hi.smul hq)
    exact (continuous_single z).comp hs
  refine (continuousOn_finsetSum Finset.univ fun j _ =>
    ((hD.clm_apply (hdir j).continuousOn).norm.pow 2)).congr fun q hq => ?_
  exact complexSiteSq_eq _ _ _ (differentiableAt_pair hG hq V)

/-- **The derivative of the projected test in one direction** (P2:L3581–3583).
`κ` is a positive weight on the coarse sites and `blk` the block of a variable of the pair. -/
theorem norm_fderiv_average_sq_le (hA : Guards A)
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (G ∘ splitState)) (pairChart A))
    {V : Config g.Y n} (hV : V ∈ chart A.ρ) (w : g.Y → Amb n) (hw : Tangent V w)
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure (Ω × Config g.X n × (g.X → Amb n))) [IsProbabilityMeasure ν]
    (hmarg : ν.map (fun z => z.2.1) = g.conditionalFine A.φ A.t A.b A.U A.S A.Z V)
    (htan : ∀ᵐ z ∂ν, Tangent z.2.1 z.2.2)
    (hder : ∀ F : Config g.X n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart A.t.τ)) →
      Integrable (fun z => derivative F z.2.1 z.2.2) ν ∧
      derivative (fun V' => ∫ q, F q ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V') V w =
        ∫ z, derivative F z.2.1 z.2.2 ∂ν)
    (blk : g.X ⊕ g.Y → g.Y) (κ : g.Y → ℝ) (hκ : ∀ y, 0 < κ y) (M : ℝ)
    (hu : ∀ a, Integrable (fun z => ‖(Sum.elim z.2.2 w : g.X ⊕ g.Y → Amb n) a‖ ^ 2) ν ∧
      ∫ z, ‖(Sum.elim z.2.2 w : g.X ⊕ g.Y → Amb n) a‖ ^ 2 ∂ν ≤ M * κ (blk a) ^ 2) :
    ‖fderiv ℝ (normalizedExtension (average A G)) (Bg.ambientConfig V) w‖ ^ 2 ≤
      (∫ q, ∑ a, κ (blk a) * complexSiteSq (G ∘ splitState) (joinState (q, V)) a
        ∂g.conditionalFine A.φ A.t A.b A.U A.S A.Z V) * ∑ a, M * κ (blk a) := by
  set π := g.conditionalFine A.φ A.t A.b A.U A.S A.Z V with hπ
  have hX : Measurable (fun z : Ω × Config g.X n × (g.X → Amb n) => z.2.1) :=
    measurable_fst.comp measurable_snd
  have haeq : ∀ᵐ z ∂ν, z.2.1 ∈ chart A.t.τ := by
    refine ae_of_ae_map hX.aemeasurable ?_
    rw [hmarg]
    exact (ae_residual A V).mono fun q hq => hq.1
  set P : Config g.X n → ℝ := fun q =>
    ∑ a, κ (blk a) * complexSiteSq (G ∘ splitState) (joinState (q, V)) a with hPdef
  have hPm : Measurable P := by
    refine Finset.measurable_sum _ fun a _ => Measurable.const_mul ?_ _
    refine (measurable_complexSiteSq (G ∘ splitState) a).comp ?_
    refine Measurable.of_eval fun b => ?_
    cases b with
    | inl x => exact measurable_pi_apply x
    | inr y => exact measurable_const
  have hP0 : ∀ q, 0 ≤ P q := fun q =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hκ _).le (gradSiteSq_nonneg ..)
  obtain ⟨K, -, hK⟩ := ae_norm_le A hV (f := P)
    (continuousOn_finsetSum _ fun a _ => continuousOn_const.mul (continuousOn_siteSq hG V a))
  have hPi : Integrable (fun z => P z.2.1) ν := by
    refine Integrable.of_bound (hPm.comp hX).aestronglyMeasurable K ?_
    refine ae_of_ae_map (p := fun q => ‖P q‖ ≤ K) hX.aemeasurable ?_
    rw [hmarg]
    exact hK.mono fun q hq => hq.2
  set Q : Ω × Config g.X n × (g.X → Amb n) → ℝ := fun z =>
    ∑ a, ‖(Sum.elim z.2.2 w : g.X ⊕ g.Y → Amb n) a‖ ^ 2 / κ (blk a) with hQdef
  have hQi : Integrable Q ν :=
    integrable_finsetSum _ fun a _ => (hu a).1.div_const _
  have hQle : ∫ z, Q z ∂ν ≤ ∑ a, M * κ (blk a) := by
    rw [hQdef, integral_finsetSum _ fun a _ => (hu a).1.div_const _]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [integral_div, div_le_iff₀ (hκ _)]
    exact (hu a).2.trans_eq (by ring)
  obtain ⟨-, hd⟩ := fderiv_average hA hG hV w ν hmarg hder
  rw [hd]
  have hcs := norm_integral_sq_le (μ := ν)
    (X := fun z => fderiv ℝ (normalizedExtension (G ∘ splitState))
      (Sum.elim (Bg.ambientConfig z.2.1) (Bg.ambientConfig V)) (Sum.elim z.2.2 w))
    hPi hQi (Filter.Eventually.of_forall fun z => hP0 _)
    (fun z => Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hκ _).le) (by
      filter_upwards [haeq, htan] with z hz hzt
      have ht : Tangent (joinState (z.2.1, V)) (Sum.elim z.2.2 w) := by
        intro a
        cases a with
        | inl x => exact hzt x
        | inr y => exact hw y
      have h := norm_fderiv_sq_le (G ∘ splitState) (joinState (z.2.1, V))
        (differentiableAt_pair hG hz V) _ ht (fun a => κ (blk a)) fun a => hκ _
      rwa [ambient_join] at h)
  have hmap : ∫ z, P z.2.1 ∂ν = ∫ q, P q ∂π := by
    rw [← hmarg, integral_map hX.aemeasurable hPm.aestronglyMeasurable]
  rw [hmap] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hQle (integral_nonneg hP0))

end SigmaModel.GradProjectionOmissions
