module

public import SigmaModel.Proofs.Grad.ProjectionVariance.Gradient
public import SigmaModel.Proofs.Grad.ProjectionVariance.Observation
public import SigmaModel.Proofs.Grad.ProjectionVariance.Split
public import Mathlib.Probability.Kernel.Composition.Prod

/-!
# One output field (t.grad.project/variance, P2:L3592–3602)

At an output field where the reverse law is the residual law followed by the history law: the
integrability of the removal costs, and the bound on the variance of the test.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist SigmaModel.Stiff

namespace SigmaModel.GradProjectionVariance

variable {g : Grid} {d : ℕ} [LinearOrder g.TestLabel]
  (D : ConditionalData g d) (h : StepData g.X g.Y g.Y g.TestLabel (d+1))

/-- The data of one output field `V`: its reverse law `ρ` is obtained from the residual law
through the history law `J`, at endpoints of the chart where the test is bounded by `M`. -/
structure GoodOutput (J : Kernel (State g.X g.Y (d+1)) (State g.X g.Y (d+1) × h.Collection))
    (f : Config g.X (d+1) → ℂ) (M : ℝ) (V : Config g.Y (d+1))
    (ρ : Measure (State g.X g.Y (d+1) × h.Collection)) : Prop where
  residual : IsProbabilityMeasure (compactResidual D V)
  law : ρ = (J.comap (fun q => (q, V)) measurable_prodMk_right) ∘ₘ compactResidual D V
  fibre : ∀ᵐ q ∂compactResidual D V, (q, V) ∈ h.chart ∧ FieldBounds h f M (q, V)

variable {D h} {J : Kernel (State g.X g.Y (d+1)) (State g.X g.Y (d+1) × h.Collection)}
  [IsSFiniteKernel J] {f : Config g.X (d+1) → ℂ} {M : ℝ} {V : Config g.Y (d+1)}
  {ρ : Measure (State g.X g.Y (d+1) × h.Collection)}
  {C c₀ cPath u₀ : ℝ} {P : ℕ}

omit [IsSFiniteKernel J] in
/-- A property of endpoints with collections holds almost surely under the reverse law when it
holds for the active collections at the good endpoints. -/
theorem GoodOutput.ae (G : GoodOutput D h J f M V ρ)
    (hJ : ∀ r, J r = (h.π ∅ r).map (Prod.mk r)) (hn : 3 ≤ d+1) (hR : 3 ≤ g.coarse)
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P)
    {p : State g.X g.Y (d+1) × h.Collection → Prop} (hpm : MeasurableSet {z | p z})
    (hgood : ∀ q, (q, V) ∈ h.chart → FieldBounds h f M (q, V) →
      ∀ γ : h.Collection, h.active ∅ (q, V) γ → p ((q, V), γ)) :
    ∀ᵐ z ∂ρ, p z := by
  rw [G.law]
  refine Measure.ae_comp_of_ae_ae hpm (G.fibre.mono fun q hq => ?_)
  rw [Kernel.comap_apply, hJ, ae_map_iff measurable_prodMk_left.aemeasurable hpm]
  exact (law_facts h hn hR hp hs hq.1).2.mono fun γ hγ => hgood q hq.1 hq.2 γ hγ

omit [IsSFiniteKernel J] in
theorem GoodOutput.ae_norm_removalTerm (G : GoodOutput D h J f M V ρ)
    (hJ : ∀ r, J r = (h.π ∅ r).map (Prod.mk r)) (hn : 3 ≤ d+1) (hR : 3 ≤ g.coarse)
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P) (hf : Measurable f)
    (hu₀ : 0 ≤ u₀) (o : Option g.Y) :
    ∀ᵐ z ∂ρ, ‖removalTerm h u₀ o f z‖ ≤ ∑ _j : g.TestLabel, (M + M) ^ 2 := by
  refine G.ae hJ hn hR hp hs (measurableSet_le
    (measurable_removalTerm h hp.normalized hf u₀ o).norm measurable_const)
    fun q _ hM γ hγ => ?_
  rw [Real.norm_of_nonneg (removalTerm_nonneg h hu₀ o f _)]
  exact removalTerm_le h hu₀ o (hM γ hγ).1 (hM γ hγ).2.1

/-- The residual removal cost is the mean of the removal term under the reverse law. -/
theorem GoodOutput.residualRemoval_eq (G : GoodOutput D h J f M V ρ)
    [IsProbabilityMeasure ρ]
    (hJ : ∀ r, J r = (h.π ∅ r).map (Prod.mk r)) (hn : 3 ≤ d+1) (hR : 3 ≤ g.coarse)
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P) (hf : Measurable f)
    (hu₀ : 0 ≤ u₀) (o : Option g.Y) :
    residualRemoval D h u₀ o f V = ∫ z, removalTerm h u₀ o f z ∂ρ := by
  have hm := measurable_removalTerm h hp.normalized hf u₀ o
  have hi : Integrable (removalTerm h u₀ o f) ρ :=
    Integrable.of_bound hm.aestronglyMeasurable _
      (G.ae_norm_removalTerm hJ hn hR hp hs hf hu₀ o)
  have := G.residual
  rw [G.law] at hi ⊢
  rw [integral_comp_eq _ _ hi]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  rw [historyRemoval_eq, Kernel.comap_apply, hJ,
    integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable]

/-- The removal costs are integrable over the output field. -/
theorem integrable_residualRemoval (μ : Measure (Config g.Y (d+1))) [IsFiniteMeasure μ]
    (K : Kernel (Config g.Y (d+1)) (State g.X g.Y (d+1) × h.Collection)) [IsSFiniteKernel K]
    (hK : ∀ᵐ V ∂μ, IsProbabilityMeasure (K V) ∧ GoodOutput D h J f M V (K V))
    (hJ : ∀ r, J r = (h.π ∅ r).map (Prod.mk r)) (hn : 3 ≤ d+1) (hR : 3 ≤ g.coarse)
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P) (hf : Measurable f)
    (hu₀ : 0 ≤ u₀) (o : Option g.Y) :
    Integrable (residualRemoval D h u₀ o f) μ ∧
      0 ≤ ∫ V, residualRemoval D h u₀ o f V ∂μ := by
  refine ⟨?_, integral_nonneg fun V => integral_nonneg fun q =>
    historyRemoval_nonneg h hu₀ o f _⟩
  have hm : Measurable fun V => ∫ z, removalTerm h u₀ o f z ∂K V :=
    ((measurable_removalTerm h hp.normalized hf u₀ o).stronglyMeasurable.integral_kernel
      (κ := K)).measurable
  have heq : (fun V => ∫ z, removalTerm h u₀ o f z ∂K V) =ᵐ[μ] residualRemoval D h u₀ o f :=
    hK.mono fun V hV => by
      have := hV.1
      exact (hV.2.residualRemoval_eq hJ hn hR hp hs hf hu₀ o).symm
  refine Integrable.of_bound (hm.aestronglyMeasurable.congr heq)
    (∑ _j : g.TestLabel, (M + M) ^ 2) (hK.mono fun V hV => ?_)
  have := hV.1
  rw [hV.2.residualRemoval_eq hJ hn hR hp hs hf hu₀ o]
  refine (norm_integral_le_of_norm_le_const
    (hV.2.ae_norm_removalTerm hJ hn hR hp hs hf hu₀ o)).trans_eq ?_
  rw [probReal_univ, mul_one]

/-- The variance of the test at one output field: the history variance, averaged over the
residual spins, and the variance of the history average, bounded by the Poincaré inequality.
P2:L3597–3601. -/
theorem GoodOutput.variance_le (G : GoodOutput D h J f M V ρ)
    (hJ : ∀ r, J r = (h.π ∅ r).map (Prod.mk r)) (hn : 3 ≤ d+1) (hR : 3 ≤ g.coarse)
    (hp : RuleProperties h C P c₀ cPath) (hs : RuleSmooth h C P) (hf : Measurable f)
    (hu₀ : 0 ≤ u₀) {Bk e A : ℝ} (hA : 0 ≤ A)
    (hsm : ∀ r ∈ h.chart, ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (historyMean h f ∘ splitState))
      (ambientChart (splitState ⁻¹' h.chart)))
    (hchart : h.chart = {r | r.1 ∈ chart D.tests.τ})
    (hvar : ∀ r ∈ h.chart, ∫ γ, ‖historyTest h f r γ - historyMean h f r‖ ^ 2 ∂h.π ∅ r ≤
      2 * historyRemoval h u₀ none f r)
    (hblock : ∀ r ∈ h.chart, ∀ o, gradBlockSq h (historyMean h f) r o ≤
      Bk * (∫ γ, ∑ x, (if h.block x = o then
          complexSiteSq f (Collection.undo γ r).1 x else 0) ∂h.π ∅ r) +
        Bk * e * historyRemoval h u₀ (some o) f r)
    (poin : ∀ F : Config g.X (d+1) → ℂ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart D.tests.τ)) →
      varL2 (compactResidual D V) F ≤
        A * ∫ q, ∑ x, complexSiteSq F q x ∂compactResidual D V) :
    ∫ z, ‖f (inputField h z) - ∫ y, f (inputField h y) ∂ρ‖ ^ 2 ∂ρ ≤
      2 * residualRemoval D h u₀ none f V +
        A * (Bk * (∫ z, ∑ x, complexSiteSq f (inputField h z) x ∂ρ) +
          Bk * e * ∑ o, residualRemoval D h u₀ (some o) f V) := by
  have := G.residual
  set π := compactResidual D V with hπ
  set G' : Config g.X (d+1) → ℂ := fun q => historyMean h f (q, V) with hG'
  have hXm : Measurable (inputField h) :=
    (HistorySiteOmission.measurable_collection_undo hp.normalized).fst
  set φ : State g.X g.Y (d+1) × h.Collection → ℂ := fun z => f (inputField h z) with hφ
  have hφm : Measurable φ := hf.comp hXm
  set Φ : State g.X g.Y (d+1) × h.Collection → ℝ :=
    fun z => ∑ x, complexSiteSq f (inputField h z) x with hΦ
  have hΦm : Measurable Φ := (Finset.measurable_fun_sum _ fun x _ =>
    measurable_siteSq f x).comp hXm
  -- the split over the residual spins
  have hMq : ∀ᵐ q ∂π, ∀ᵐ z ∂(J.comap (fun q => (q, V)) measurable_prodMk_right) q,
      ‖φ z‖ ≤ M := by
    refine G.fibre.mono fun q hq => ?_
    rw [Kernel.comap_apply, hJ, ae_map_iff measurable_prodMk_left.aemeasurable
      (measurableSet_le hφm.norm measurable_const)]
    exact (law_facts h hn hR hp hs hq.1).2.mono fun γ hγ => (hq.2 γ hγ).1
  have hκq : ∀ᵐ q ∂π, IsProbabilityMeasure
      ((J.comap (fun q => (q, V)) measurable_prodMk_right) q) := by
    refine G.fibre.mono fun q hq => ?_
    have := (law_facts h hn hR hp hs hq.1).1
    rw [Kernel.comap_apply, hJ]
    infer_instance
  obtain ⟨-, -, hsplit⟩ := variance_comp π _ hκq hφm M hMq
  rw [← G.law] at hsplit
  have hGq (q : Config g.X (d+1)) :
      (∫ z, φ z ∂(J.comap (fun q => (q, V)) measurable_prodMk_right) q) = G' q := by
    rw [Kernel.comap_apply, hJ,
      integral_map measurable_prodMk_left.aemeasurable hφm.aestronglyMeasurable]
    rfl
  simp only [hGq] at hsplit
  change ∫ z, ‖φ z - ∫ y, φ y ∂ρ‖ ^ 2 ∂ρ ≤ _
  rw [hsplit]
  -- the removal forms as functions of the residual spins
  have hRi (o : Option g.Y) : Integrable (fun q => historyRemoval h u₀ o f (q, V)) π := by
    obtain ⟨κ, hκs, hκ⟩ := exists_lawKernel h hn hR hp hs
    have hm : Measurable fun r => historyRemoval h u₀ o f r := by
      have he : (fun r => historyRemoval h u₀ o f r) =
          fun r => ∫ γ, removalTerm h u₀ o f (r, γ) ∂κ r := by
        funext r
        rw [historyRemoval_eq, hκ]
      rw [he]
      exact ((measurable_removalTerm h hp.normalized hf u₀ o).stronglyMeasurable
        |>.integral_kernel_prod_right' (κ := κ)).measurable
    refine Integrable.of_bound (hm.comp measurable_prodMk_right).aestronglyMeasurable
      (∑ _j : g.TestLabel, (M + M) ^ 2) (G.fibre.mono fun q hq => ?_)
    have := (law_facts h hn hR hp hs hq.1).1
    rw [historyRemoval_eq]
    refine (norm_integral_le_of_norm_le_const (C := ∑ _j : g.TestLabel, (M + M) ^ 2)
      ((law_facts h hn hR hp hs hq.1).2.mono fun γ hγ => ?_)).trans_eq ?_
    · rw [Real.norm_of_nonneg (removalTerm_nonneg h hu₀ o f _)]
      exact removalTerm_le h hu₀ o (hq.2 γ hγ).1 (hq.2 γ hγ).2.1
    · rw [probReal_univ, mul_one]
  -- the mean history variance
  have h1 : (∫ q, ∫ z, ‖φ z - G' q‖ ^ 2
        ∂(J.comap (fun q => (q, V)) measurable_prodMk_right) q ∂π) ≤
      2 * residualRemoval D h u₀ none f V := by
    unfold residualRemoval
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun q => integral_nonneg fun z => sq_nonneg _)
      ((hRi none).const_mul 2) (G.fibre.mono fun q hq => ?_)
    have hmz : Measurable fun z => ‖φ z - G' q‖ ^ 2 := (hφm.sub_const _).norm.pow_const 2
    dsimp only
    rw [Kernel.comap_apply, hJ,
      integral_map measurable_prodMk_left.aemeasurable hmz.aestronglyMeasurable]
    exact hvar (q, V) hq.1
  -- the Poincaré inequality for the history average
  obtain ⟨q₀, hq₀⟩ := G.fibre.exists
  have hGc : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G')
      (ambientChart (chart D.tests.τ)) := by
    refine contDiffOn_restrict V (hsm _ hq₀.1) fun q hq => ?_
    change splitState (joinState (q, V)) ∈ h.chart
    rw [hchart]
    exact hq
  have h2 : (∫ q, ∑ x, complexSiteSq G' q x ∂π) ≤
      Bk * (∫ z, Φ z ∂ρ) + Bk * e * ∑ o, residualRemoval D h u₀ (some o) f V := by
    have hΦb : ∀ᵐ z ∂ρ, ‖Φ z‖ ≤ ∑ _x : g.X, M := by
      refine G.ae hJ hn hR hp hs (measurableSet_le hΦm.norm measurable_const)
        fun q _ hM γ hγ => ?_
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => siteSq_nonneg f _ x)]
      exact Finset.sum_le_sum fun x _ => (hM γ hγ).2.2 x
    have : IsProbabilityMeasure ρ := by
      rw [G.law]
      exact isProbabilityMeasure_comp _ _ hκq
    have hΦρ : Integrable Φ ρ := Integrable.of_bound hΦm.aestronglyMeasurable _ hΦb
    rw [G.law] at hΦρ
    have hΦq := integrable_integral_comp _ _ hΦρ
    have hsumR : Integrable (fun q => ∑ o, historyRemoval h u₀ (some o) f (q, V)) π :=
      integrable_finsetSum _ fun o _ => hRi (some o)
    have hrhs : Integrable (fun q => Bk * (∫ z, Φ z
          ∂(J.comap (fun q => (q, V)) measurable_prodMk_right) q) +
        Bk * e * ∑ o, historyRemoval h u₀ (some o) f (q, V)) π :=
      (hΦq.const_mul Bk).add (hsumR.const_mul _)
    refine le_trans (integral_mono_of_nonneg
      (.of_forall fun q => Finset.sum_nonneg fun x _ => siteSq_nonneg G' q x) hrhs
      (G.fibre.mono fun q hq => ?_)) (le_of_eq ?_)
    swap
    · rw [integral_add (hΦq.const_mul Bk) (hsumR.const_mul _), integral_const_mul,
        integral_const_mul, integral_finsetSum _ fun o _ => hRi (some o),
        ← integral_comp_eq _ _ hΦρ, ← G.law]
      rfl
    dsimp only
    rw [Kernel.comap_apply, hJ,
      integral_map measurable_prodMk_left.aemeasurable hΦm.aestronglyMeasurable]
    exact sum_siteSq_mean_le h hn hR hp hs hq.1 hq.2 (hsm _ hq.1) (hblock _ hq.1)
  exact add_le_add h1 ((poin G' hGc).trans (mul_le_mul_of_nonneg_left h2 hA))

end SigmaModel.GradProjectionVariance

end
