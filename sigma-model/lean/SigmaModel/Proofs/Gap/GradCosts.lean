module

public import SigmaModel.Defs.Grad.Chain
public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Defs.Gap.Last
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# The costs of Section 7 depend on the fields in the chart only
P2:L3497–3514. The laws of a level vanish off the chart, and the chart is open. So energies and
tests may be changed off the chart, where the equations of a chain say nothing.
-/

public section

open MeasureTheory
open scoped ENNReal ContDiff Topology

namespace SigmaModel

open Compact Grad

section Laws
variable {R n : ℕ} [NeZero R] {t : Tests} {b : ℝ} {U U' : Config (Site R R) n → ℝ}

theorem Gap.compactWeight_congr (h : ∀ q ∈ chart t.τ, U q = U' q) :
    compactWeight t b U = compactWeight t b U' := by
  funext q
  unfold compactWeight
  split_ifs with hq
  · rw [h q hq]
  · rfl

theorem Gap.omittedWeight_congr (h : ∀ q ∈ chart t.τ, U q = U' q) (D : Finset (Site R R)) :
    omittedWeight t b U D = omittedWeight t b U' D := by
  funext q
  unfold omittedWeight
  split_ifs with hq
  · rw [h q hq.1]
  · rfl

theorem Gap.compactLaw_congr (h : ∀ q ∈ chart t.τ, U q = U' q) :
    compactLaw t b U = compactLaw t b U' := by
  unfold compactLaw compactZ
  rw [Gap.compactWeight_congr h]

theorem Gap.omittedLaw_congr (h : ∀ q ∈ chart t.τ, U q = U' q) (D : Finset (Site R R)) :
    omittedLaw t b U D = omittedLaw t b U' D := by
  unfold omittedLaw compactZ
  rw [Gap.compactWeight_congr h,Gap.omittedWeight_congr h]

private theorem ae_chart {μ : Measure (Config (Site R R) n)} {w : Config (Site R R) n → ℝ≥0∞}
    (h : ∀ q ∉ chart t.τ, w q = 0) : ∀ᵐ q ∂μ.withDensity w, q ∈ chart t.τ := by
  have hm : MeasurableSet ((chart t.τ)ᶜ : Set (Config (Site R R) n)) :=
    (CompactLocalCentres.isOpen_chart t.τ).measurableSet.compl
  rw [ae_iff]
  change μ.withDensity w (chart t.τ)ᶜ = 0
  rw [withDensity_apply _ hm,setLIntegral_congr_fun hm (g := 0) (fun q hq => h q hq)]
  simp

theorem Gap.compactLaw_chart (U : Config (Site R R) n → ℝ) :
    ∀ᵐ q ∂compactLaw t b U, q ∈ chart t.τ := by
  refine ae_chart fun q hq => ?_
  simp [compactWeight, hq]

theorem Gap.omittedLaw_chart (U : Config (Site R R) n → ℝ) (D : Finset (Site R R)) :
    ∀ᵐ q ∂omittedLaw t b U D, q ∈ chart t.τ := by
  refine ae_chart fun q hq => ?_
  simp [omittedWeight, hq]

end Laws

section Costs
variable {R n : ℕ} [NeZero R] {t : Tests} {b : ℝ} {U U' : Config (Site R R) n → ℝ}
  {f f' : Config (Site R R) n → ℂ}

theorem Gap.derivative_congr {S : Set (Config (Site R R) n)} (hS : IsOpen S)
    {g g' : Config (Site R R) n → ℝ} (h : ∀ q ∈ S, g q = g' q) {q : Config (Site R R) n}
    (hq : q ∈ S) : derivative g q = derivative g' q := by
  unfold derivative
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(CompactLocalCentres.isOpen_ambientChart S hS).mem_nhds
    (CompactLocalCentres.ambientChart_coe S q hq)] with v hv
  obtain ⟨h0,hv⟩ := hv
  simp only [normalizedExtension, dite_eq_left h0]
  exact h _ hv

theorem Gap.siteSq_congr (h : ∀ q ∈ chart t.τ, f q = f' q) {q : Config (Site R R) n}
    (hq : q ∈ chart t.τ) (x : Site R R) : complexSiteSq f q x = complexSiteSq f' q x := by
  have ho := CompactLocalCentres.isOpen_chart (n := n) (R := R) t.τ
  unfold complexSiteSq siteDerivativeSq
  rw [Gap.derivative_congr ho (fun q hq => congrArg Complex.re (h q hq)) hq,
    Gap.derivative_congr ho (fun q hq => congrArg Complex.im (h q hq)) hq]

theorem Gap.dualSq_congr (h : ∀ q ∈ chart t.τ, f q = f' q) {q : Config (Site R R) n}
    (hq : q ∈ chart t.τ) (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ) :
    complexDualSq Kvel W f q = complexDualSq Kvel W f' q := by
  have ho := CompactLocalCentres.isOpen_chart (n := n) (R := R) t.τ
  unfold complexDualSq
  rw [Gap.derivative_congr ho (fun q hq => congrArg Complex.re (h q hq)) hq,
    Gap.derivative_congr ho (fun q hq => congrArg Complex.im (h q hq)) hq]

theorem Gap.gradientCost_congr (hU : ∀ q ∈ chart t.τ, U q = U' q)
    (h : ∀ q ∈ chart t.τ, f q = f' q) (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ) :
    gradientCost t b Kvel U W f = gradientCost t b Kvel U' W f' := by
  unfold gradientCost omittedGradient
  rw [Gap.compactLaw_congr hU]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [Gap.compactLaw_chart U'] with q hq
    exact Gap.dualSq_congr h hq _ _
  · refine Finset.sum_congr rfl fun x _ => ?_
    have he : ∀ D, ∫ q, complexSiteSq f q x ∂omittedLaw t b U D =
        ∫ q, complexSiteSq f' q x ∂omittedLaw t b U' D := by
      intro D
      rw [Gap.omittedLaw_congr hU]
      refine integral_congr_ae ?_
      filter_upwards [Gap.omittedLaw_chart U' D] with q hq
      exact Gap.siteSq_congr h hq _
    simp only [he]

theorem Gap.costIntegrable_congr (hU : ∀ q ∈ chart t.τ, U q = U' q)
    (h : ∀ q ∈ chart t.τ, f q = f' q) (Kvel : ℝ) (W : Matrix (Site R R) (Site R R) ℝ) :
    costIntegrable t b Kvel U W f → costIntegrable t b Kvel U' W f' := by
  rintro ⟨h1,h2⟩
  rw [Gap.compactLaw_congr hU] at h1
  refine ⟨h1.congr ?_,fun x D => ?_⟩
  · filter_upwards [Gap.compactLaw_chart U'] with q hq
    exact Gap.dualSq_congr h hq _ _
  · have h3 := h2 x D
    rw [Gap.omittedLaw_congr hU] at h3
    refine h3.congr ?_
    filter_upwards [Gap.omittedLaw_chart U' D] with q hq
    exact Gap.siteSq_congr h hq _

theorem Gap.varL2_congr (hU : ∀ q ∈ chart t.τ, U q = U' q) (h : ∀ q ∈ chart t.τ, f q = f' q) :
    varL2 (compactLaw t b U) f = varL2 (compactLaw t b U') f' := by
  rw [Gap.compactLaw_congr hU]
  have he : f =ᵐ[compactLaw t b U'] f' := by
    filter_upwards [Gap.compactLaw_chart U'] with q hq
    exact h q hq
  unfold varL2
  rw [integral_congr_ae he]
  refine integral_congr_ae ?_
  filter_upwards [he] with q hq
  simp only [hq]

theorem Gap.removalCost_congr (hU : ∀ q ∈ chart t.τ, U q = U' q)
    {Rc Rc' : Option (Site R R) → Config (Site R R) n → ℝ}
    (h : ∀ o, ∀ q ∈ chart t.τ, Rc o q = Rc' o q) :
    removalCost t b U Rc = removalCost t b U' Rc' := by
  unfold removalCost
  rw [Gap.compactLaw_congr hU]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [Gap.compactLaw_chart U'] with q hq
    exact h _ q hq
  · refine Finset.sum_congr rfl fun x _ => ?_
    have he : ∀ D, ∫ q, Rc (some x) q ∂omittedLaw t b U D =
        ∫ q, Rc' (some x) q ∂omittedLaw t b U' D := by
      intro D
      rw [Gap.omittedLaw_congr hU]
      refine integral_congr_ae ?_
      filter_upwards [Gap.omittedLaw_chart U' D] with q hq
      exact h _ q hq
    simp only [he]

/-- The removal cost is monotone in its integrand, when the larger one is integrable. -/
theorem Gap.removalCost_mono {Rc Rc' : Option (Site R R) → Config (Site R R) n → ℝ}
    (hi : removalIntegrable t b U Rc) (h : ∀ o, ∀ q ∈ chart t.τ, 0 ≤ Rc' o q ∧ Rc' o q ≤ Rc o q) :
    removalCost t b U Rc' ≤ removalCost t b U Rc := by
  unfold removalCost
  refine add_le_add ?_ (Finset.sum_le_sum fun x _ => ?_)
  · refine integral_mono_of_nonneg ?_ hi.1 ?_
    · filter_upwards [Gap.compactLaw_chart U] with q hq
      exact (h none q hq).1
    · filter_upwards [Gap.compactLaw_chart U] with q hq
      exact (h none q hq).2
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨D,rfl⟩
    refine le_trans ?_ (le_csSup (Set.finite_range _).bddAbove ⟨D,rfl⟩)
    refine integral_mono_of_nonneg ?_ (hi.2 x D) ?_
    · filter_upwards [Gap.omittedLaw_chart U D] with q hq
      exact (h (some x) q hq).1
    · filter_upwards [Gap.omittedLaw_chart U D] with q hq
      exact (h (some x) q hq).2

theorem Gap.removalIntegrable_congr (hU : ∀ q ∈ chart t.τ, U q = U' q)
    {Rc : Option (Site R R) → Config (Site R R) n → ℝ} (h : removalIntegrable t b U Rc) :
    removalIntegrable t b U' Rc := by
  obtain ⟨h1,h2⟩ := h
  rw [Gap.compactLaw_congr hU] at h1
  exact ⟨h1,fun o D => by rw [← Gap.omittedLaw_congr hU]; exact h2 o D⟩

end Costs

/-- The residual law lives on the fine chart. -/
theorem Gap.conditionalFine_chart {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n) :
    ∀ᵐ q ∂g.conditionalFine φ t b U S Z V, q ∈ chart t.τ :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (CompactLocalCentres.isOpen_chart t.τ).measurableSet)

end SigmaModel
