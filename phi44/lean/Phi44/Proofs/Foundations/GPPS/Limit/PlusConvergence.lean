module

public import Phi44.Statements.S9.ExtremalMeasures
public import Phi44.Proofs.Foundations.GPPS.Limit.Plus
public import Phi44.Proofs.Foundations.GPPS.Limit.BoundaryOrder
import Phi44.Proofs.Foundations.GPPS.Limit.Kernel
import Phi44.Proofs.Foundations.GPPS.Limit.Tempered

/-! # The constant-exterior plus state limit of Lemma 9.2 -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private theorem expected_test_bound {μ : Measure Field} [IsProbabilityMeasure μ]
    {f : Field → ℝ} {C : ℝ} (hC : ∀ φ, |f φ| ≤ C) :
    |∫ φ, f φ ∂μ| ≤ C := by
  have hn : ∀ᵐ φ ∂μ, ‖f φ‖ ≤ C :=
    ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact hC φ
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul, mul_one] using
    norm_integral_le_of_norm_le_const hn

private theorem local_boundary_order
    (he : GPPSCurrentExpansion.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {U V : Finset Site} (hVU : V ⊆ U)
    (η ξ : Field) (hηξ : ∀ z, IsExteriorNeighbour U z → η z ≤ ξ z)
    (F : (V → ℝ) → ℝ) (hF : Continuous F) (hm : Monotone F) (hb : ∃ C, ∀ z, |F z| ≤ C) :
    (∫ φ, F (restrictTo V φ) ∂specification g lam 0 U η) ≤
      ∫ φ, F (restrictTo V φ) ∂specification g lam 0 U ξ := by
  let G (z : U → ℝ) := F (fun x : V => z ⟨x, hVU x.property⟩)
  have hc : Continuous G := hF.comp (continuous_pi fun x => continuous_apply _)
  have hG : Monotone G := fun _ _ h => hm fun x => h ⟨x, hVU x.property⟩
  obtain ⟨C, hC⟩ := hb
  exact specification_boundary_order he hfkg hg lam U η ξ hηξ G hc hG ⟨C, fun _ => hC _⟩

private theorem upper_sandwich_eventually
    (he : GPPSCurrentExpansion.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {μ : Measure Field} (hμ : IsGibbs g lam 0 μ)
    (V : Finset Site) (F : (V → ℝ) → ℝ) (hF : Continuous F) (hm : Monotone F)
    {C : ℝ} (hb : ∀ z, |F z| ≤ C) :
    ∀ᶠ r in atTop,
      (∫ φ, F (restrictTo V φ) ∂μ) ≤
        (∫ φ, F (restrictTo V φ) ∂specification g lam 0 (box r) (plusBoundary r)) +
          (2 * C) * μ.real (badBoundary r) := by
  have hV : ∀ᶠ r in atTop, V ⊆ box r :=
    (Filter.eventually_all_finset V).mpr (fun x _ => eventually_mem_box x)
  let : IsProbabilityMeasure μ := hμ.1
  let f (φ : Field) := F (restrictTo V φ)
  have hf : Measurable f := hF.measurable.comp
    (Measurable.of_eval fun x => measurable_pi_apply x.val)
  have hfint : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable C <|
      ae_of_all _ fun φ => by rw [Real.norm_eq_abs]; exact hb (restrictTo V φ)
  filter_upwards [hV] with r hVr
  let K := gibbsKernel g lam 0 (box r)
  have hp (η : Field) : IsProbabilityMeasure (specification g lam 0 (box r) η) :=
    ((he g hg lam).2.2.2.2.2 (box r) η 0).1
  let : IsMarkovKernel K := ⟨hp⟩
  let L (η : Field) := ∫ φ, f φ ∂K η
  let a := L (plusBoundary r)
  let S := badBoundary r
  have hS : MeasurableSet S := measurable_badBoundary r
  have hL : Measurable L := hf.stronglyMeasurable.integral_kernel.measurable
  have hLbound (η : Field) : |L η| ≤ C := by
    let : IsProbabilityMeasure (K η) := hp η
    exact expected_test_bound (fun φ => hb (restrictTo V φ))
  have hLint : Integrable L μ :=
    Integrable.of_bound hL.aestronglyMeasurable C (ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact hLbound η)
  have hpt (η : Field) : L η ≤ a + (2 * C) * S.indicator (fun _ => (1 : ℝ)) η := by
    by_cases hη : η ∈ S
    · rw [Set.indicator_of_mem hη, mul_one]
      have h1 := (abs_le.mp (hLbound η)).2
      have h2 := (abs_le.mp (hLbound (plusBoundary r))).1
      change -C ≤ a at h2
      linarith only [h1, h2]
    · rw [Set.indicator_of_notMem hη, mul_zero, add_zero]
      refine local_boundary_order he hfkg hg lam hVr η (plusBoundary r) ?_ F hF hm ⟨C, hb⟩
      intro x hx
      have hx' : x ∈ box (r + 1) := exterior_mem_box hx
      have hn : ¬ (r : ℝ) ^ (1 / 4 : ℝ) < |η x| := by
        intro hbad
        apply hη
        exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx', hbad⟩⟩
      exact (le_abs_self _).trans (not_lt.mp hn)
  have hi := ((integrable_const (μ := μ) (1 : ℝ)).indicator hS).const_mul (2 * C)
  change (∫ φ, f φ ∂μ) ≤ a + (2 * C) * μ.real S
  rw [dlr_integral hμ (box r) hp hfint]
  change (∫ η, L η ∂μ) ≤ a + (2 * C) * μ.real S
  calc
    _ ≤ ∫ η, a + (2 * C) * S.indicator (fun _ => (1 : ℝ)) η ∂μ :=
      integral_mono hLint ((integrable_const a).add hi) hpt
    _ = _ := by
      have hI : (∫ η, S.indicator (fun _ => (1 : ℝ)) η ∂μ) = μ.real S :=
        integral_indicator_one hS
      rw [integral_add (integrable_const a) hi, integral_const_mul, hI]
      simp only [integral_const, probReal_univ, one_smul]

private theorem subsequence_limit_is_largest
    (he : GPPSCurrentExpansion.Stmt) (hmom : GibbsMoments.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (s : ℕ → ℕ) (hs : StrictMono s)
    {ν : Measure Field} (hν : IsTemperedGibbs g lam 0 ν)
    (hc : ConvergesLocallyWithMoments
      (fun r => specification g lam 0 (box (s r)) (plusBoundary (s r))) ν) :
    IsLargestTemperedGibbs g lam ν := by
  refine ⟨hν, fun μ hμ V F hF hmono hb => ?_⟩
  obtain ⟨C, hC⟩ := hb
  have hp : PolyBounded F := ⟨C, 0, fun z => by simpa only [pow_zero, mul_one] using hC z⟩
  have hlim := (hc V F hF hp).2.2.add <|
    ((tempered_badBoundary_tendsto hmom hg hμ).comp hs.tendsto_atTop).const_mul (2 * C)
  simp only [mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim <| hs.tendsto_atTop.eventually
    (upper_sandwich_eventually he hfkg hg lam hμ.1 V F hF hmono hC)

/-- The constant positive exterior used at phi44.tex lines 2773–2781
converges locally with all moments to the largest tempered Gibbs measure. -/
public theorem plus_box_convergence
    (he : GPPSCurrentExpansion.Stmt) (hmom : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field}
    (hγ : IsLargestTemperedGibbs g lam γ) :
    ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ := by
  intro V F hF hp
  have hu := (hext g hg lam).2.1
  have hi : Integrable (fun φ => F (restrictTo V φ)) γ := by
    obtain ⟨s, ν, hs, hν, hc⟩ := plus_subsequence_compact hmom hg lam id strictMono_id
    have hl := subsequence_limit_is_largest he hmom hfkg hg lam s hs hν hc
    exact (hu.unique hl hγ) ▸ (hc V F hF hp).1
  refine ⟨hi, ?_, ?_⟩
  · by_contra hn
    obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    obtain ⟨t, ν, _, _, hc⟩ := plus_subsequence_compact hmom hg lam s hs
    obtain ⟨n, hn⟩ := ((hc V F hF hp).2.1).exists
    exact hbad (t n) hn
  · rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hn
    obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    obtain ⟨t, ν, ht, hν, hc⟩ := plus_subsequence_compact hmom hg lam s hs
    have hl := subsequence_limit_is_largest he hmom hfkg hg lam (s ∘ t) (hs.comp ht) hν hc
    have heq := hu.unique hl hγ
    subst ν
    obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp (hc V F hF hp).2.2) ε hε).exists
    exact hbad (t n) hn

end Phi44.Proofs.GPPSLimit
