module

public import Phi44.Proofs.S9.Crit.BoxComparison
public import Phi44.Proofs.S9.Crit.BoxContinuity
public import Phi44.Proofs.S9.Crit.LocalLimit
public import Phi44.Statements.S9.ExtremalMeasures

/-! The free-state comparison and the application of the GPPS criterion
at the limiting mass, paper line 2898. -/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

private theorem eventually_box_contains (x : Site) : ∀ᶠ r in atTop, x ∈ box r := by
  classical
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun k => (x k).natAbs)] with r hr
  rw [box, Fintype.mem_piFinset]
  intro k
  have hk : (x k).natAbs ≤ r := (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ _)).trans hr
  exact Finset.mem_Icc.mpr (abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast hk))

/-- The box comparison persists when both volume and mass vary in the torus
sequence, using continuity of the fixed-box means before taking its limit. -/
public theorem critical_freeState_twoPoint_le (hd : DataGibbsIsProbability.Stmt)
    (hp : PressureLimit.Stmt) (hGKS : GriffithsGinibre.Stmt) (hfree : FreeStateLaw.Stmt)
    {g a : ℝ} (hg : 0 < g) {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    {mass : ℕ → ℝ} (hmass : Tendsto mass atTop (𝓝 a)) {μ : Measure Field}
    (hconv : ConvergesLocallyWithMoments (fun n => torusLaw (L n) (torusGibbs (L n) (mass n) g)) μ) (x : Site) :
    (∫ φ, φ 0 * φ x ∂freeState g a) ≤ ∫ φ, φ 0 * φ x ∂μ := by
  apply le_of_tendsto ((critical_two_point_limit (hfree g hg a).2.2.2 0 x).2.2)
  filter_upwards [eventually_box_contains x, eventually_box_contains (0 : Site)] with r hx h0
  apply le_of_tendsto_of_tendsto
    ((critical_box_correlation_continuous (r := r) hp hd hg 0 x).continuousAt.tendsto.comp hmass)
    ((critical_two_point_limit hconv 0 x).2.2)
  filter_upwards [tendsto_atTop.1 hL (2 * r + 1)] with n hn
  have hN : 2 * r < L n := hn
  have hh := critical_box_le_torus hN hd hp hGKS hg (mass n) ⟨0, h0⟩ ⟨x, hx⟩
  have hperiod : Measurable (periodize (L n)) := by unfold periodize; fun_prop
  rw [torusLaw, integral_map hperiod.aemeasurable (by fun_prop)]
  exact hh

/-- Decay in the torus limit implies uniqueness at the limiting mass. The
free state equals this limit and inherits translation invariance from the
largest tempered Gibbs measure. -/
public theorem critical_unique_of_tuned_decay
    (hd : DataGibbsIsProbability.Stmt) (hp : PressureLimit.Stmt) (hGKS : GriffithsGinibre.Stmt)
    (hfree : FreeStateLaw.Stmt) (hnn : FreeStateCorrelationsNonnegative.ofLimit.Stmt)
    (hGPPS : GPPSCriterion.Stmt) (hext : ExtremalMeasures.Stmt) (hmom : GibbsMoments.Stmt)
    {g a : ℝ} (hg : 0 < g) {L : ℕ → ℕ} [∀ n, NeZero (L n)] (hL : Tendsto L atTop atTop)
    {mass : ℕ → ℝ} (hmass : Tendsto mass atTop (𝓝 a)) {μ : Measure Field}
    (hμ : IsTemperedGibbs g a 0 μ)
    (hconv : ConvergesLocallyWithMoments (fun n => torusLaw (L n) (torusGibbs (L n) (mass n) g)) μ)
    (hdecay : Tendsto (fun x : Site => ∫ φ, φ 0 * φ x ∂μ) cofinite (𝓝 0)) :
    (∃! γ, IsTemperedGibbs g a 0 γ) ∧ IsTemperedGibbs g a 0 (freeState g a) ∧
      IsTranslationInvariant (freeState g a) ∧ freeState g a = μ := by
  have hfree' := (hfree g hg a).2.2
  have hpos := hnn g hg a (freeState g a) (hfree g hg a).1 hfree'
  have hlim := squeeze_zero hpos
    (critical_freeState_twoPoint_le hd hp hGKS hfree hg hL hmass hconv) hdecay
  have hu := hGPPS g hg a (freeState g a) hfree' fun ε hε =>
    (hlim.abs.eventually_le_const (by simpa only [abs_zero] using hε)).frequently
  obtain ⟨γ, hγ, _⟩ := (hext g hg a).2.1
  have hgibbs := critical_freeState_tempered hmom hfree hg a
  have heq : freeState g a = μ := hu.unique hgibbs hμ
  have hγeq : freeState g a = γ := hu.unique hgibbs hγ.1
  have hinv := ((hext g hg a).2.2.2.1 γ hγ).1
  exact ⟨hu, hgibbs, hγeq ▸ hinv, heq⟩

end Phi44.Proofs
