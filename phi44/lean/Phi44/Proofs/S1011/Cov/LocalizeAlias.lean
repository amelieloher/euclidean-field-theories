module

public import Phi44.Proofs.S1011.Cov.IntegratedBound
public import Phi44.Proofs.S1011.Cov.TorusDensity
public import Phi44.Proofs.S1011.Cov.AliasHaar
import Phi44.Proofs.S1011.Cov.PositiveTests

/-! Localizing the tested estimate to an almost-everywhere bound for the
alias average on a coarse momentum region (paper lines 3085–3088). -/

namespace Phi44.Proofs

open Filter MeasureTheory UnitAddTorus Set

private theorem abs_le_of_tests {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {U : Set X} (hU : IsOpen U)
    {F : X → ℝ} (hF : Integrable F μ) (A : ℝ)
    (h : ∀ ϑ : X → ℝ, Continuous ϑ → (∀ x, 0 ≤ ϑ x) → (∀ x, ϑ x ≤ 1) → EqOn ϑ 0 Uᶜ →
      |∫ x, ϑ x * F x ∂μ| ≤ A * ∫ x, ϑ x ∂μ) :
    ∀ᵐ x ∂μ.restrict U, |F x| ≤ A := by
  have hint (ϑ : X → ℝ) (hc : Continuous ϑ) (hn : ∀ x, 0 ≤ ϑ x) (hb : ∀ x, ϑ x ≤ 1) :
      Integrable (fun x => ϑ x * F x) μ := by
    refine hF.norm.mono' (hc.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_of_nonneg (hn x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  have hcint (ϑ : X → ℝ) (hc : Continuous ϑ) (hn : ∀ x, 0 ≤ ϑ x) (hb : ∀ x, ϑ x ≤ 1) :
      Integrable ϑ μ :=
    Integrable.of_mem_Icc 0 1 hc.aemeasurable (Eventually.of_forall fun x => ⟨hn x, hb x⟩)
  have hre (ϑ K : X → ℝ) (hz : EqOn ϑ 0 Uᶜ) : ∫ x in U, ϑ x * K x ∂μ = ∫ x, ϑ x * K x ∂μ := by
    rw [← integral_indicator hU.measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ U
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        change 0 = ϑ x * K x
        rw [hz hx, Pi.zero_apply, zero_mul]
  have hupper := covariance_ae_nonneg_of_tests hU ((integrable_const A).sub hF).restrict
    (f := fun x => A - F x) (fun ϑ hc hn hb hz => by
      rw [hre ϑ (fun x => A - F x) hz]
      simp_rw [mul_sub]
      rw [integral_sub ((hcint ϑ hc hn hb).mul_const A) (hint ϑ hc hn hb), integral_mul_const, mul_comm _ A]
      exact sub_nonneg.mpr ((le_abs_self _).trans (h ϑ hc hn hb hz)))
  have hlower := covariance_ae_nonneg_of_tests hU ((integrable_const A).add hF).restrict
    (f := fun x => A + F x) (fun ϑ hc hn hb hz => by
      rw [hre ϑ (fun x => A + F x) hz]
      simp_rw [mul_add]
      rw [integral_add ((hcint ϑ hc hn hb).mul_const A) (hint ϑ hc hn hb), integral_mul_const, mul_comm _ A]
      have htest := (abs_le.mp (h ϑ hc hn hb hz)).1
      linarith only [htest])
  filter_upwards [hupper, hlower] with x hx hy
  exact abs_le.mpr ⟨by linarith only [hy], sub_nonneg.mp hx⟩

/-- The fine-momentum residual. The floor only affects momenta folding
outside the region on which the tests are supported. -/
@[expose] public noncomputable def covariance_fine_residual (s : ℕ) (δ ν : ℝ)
    (H : UnitAddTorus (Fin 4) → ℝ) (p : UnitAddTorus (Fin 4)) : ℝ :=
  let B := covariance_torusSmoothing p
  covariance_torusBlockWeight s p *
    (B ^ 2 * H p + B / 64 - (s : ℝ) ^ 2 * B /
      (ν * max δ ((s : ℝ) ^ 2 * covariance_torusDispersion p)))

private theorem residual_is_integrable (s : ℕ) {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν)
    {H : UnitAddTorus (Fin 4) → ℝ} (hH : Integrable H) :
    Integrable (covariance_fine_residual s δ ν H) := by
  let F := covariance_spinTest s 1
  let R := covariance_referenceTest s δ ν 0 1 hδ hν le_rfl
  have hF : Integrable (fun p => F p * H p) :=
    hH.bdd_mul F.continuous.aestronglyMeasurable (Eventually.of_forall fun p => F.norm_coe_le_norm p)
  have hR : Integrable R := R.continuous.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
  refine (hF.add hR).congr (Eventually.of_forall fun p => ?_)
  dsimp only [F, R, covariance_spinTest, covariance_referenceTest, covariance_fine_residual, ContinuousMap.coe_mk]
  simp only [ContinuousMap.one_apply, one_mul, zero_mul, add_zero, Pi.add_apply]
  ring

private theorem residual_is_measurable (s : ℕ) {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν)
    {H : UnitAddTorus (Fin 4) → ℝ} (hH : Measurable H) :
    Measurable (covariance_fine_residual s δ ν H) := by
  let F := covariance_spinTest s 1
  let R := covariance_referenceTest s δ ν 0 1 hδ hν le_rfl
  convert (F.continuous.measurable.mul hH).add R.continuous.measurable using 1
  funext p
  dsimp only [F, R, covariance_spinTest, covariance_referenceTest, covariance_fine_residual, ContinuousMap.coe_mk]
  simp only [ContinuousMap.one_apply, one_mul, zero_mul, add_zero, Pi.add_apply, Pi.mul_apply]
  ring

/-- The absolute bound on the tested limit controls the alias average on
the open torus region with dispersion greater than `δ`. -/
public theorem covariance_ae_alias_of_integrated {s : ℕ} [NeZero s] {δ ν A : ℝ}
    (hδ : 0 < δ) (hν : 0 < ν) {G : (Fin 4 → ℝ) → ℝ} (hG : IntegrableOn G brillouinZone)
    (hG₀ : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ G p)
    {H : UnitAddTorus (Fin 4) → ℝ} (hHm : Measurable H) (hH : Integrable H)
    (he : ∀ᵐ p ∂volume.restrict brillouinZone, H (covariance_momentumQuotient p) = G p)
    (h : ∀ ϑ : C(UnitAddTorus (Fin 4), ℝ), (∀ p, 0 ≤ ϑ p) →
      (∀ p, ϑ p ≠ 0 → δ ≤ covariance_torusDispersion p) →
        |(s : ℝ) ^ 2 * ((∫ p, covariance_spinTest s ϑ p ∂(covariance_criticalSpectrum G hG : Measure _)) +
          ∫ p, covariance_referenceTest s δ ν 0 ϑ hδ hν le_rfl p)| ≤ A * ∫ p, ϑ p) :
    ∀ᵐ q, δ < covariance_torusDispersion q →
      |(s : ℝ) ^ 2 * covariance_aliasAverage s (covariance_fine_residual s δ ν H) q| ≤ A := by
  let U := {q | δ < covariance_torusDispersion q}
  have hU : IsOpen U := isOpen_lt continuous_const covariance_torusDispersion.continuous
  let R := covariance_fine_residual s δ ν H
  have hRI := residual_is_integrable s hδ hν hH
  have hRm := residual_is_measurable s hδ hν hHm
  let F (q : UnitAddTorus (Fin 4)) := (s : ℝ) ^ 2 * covariance_aliasAverage s R q
  have hFI : Integrable F := (covariance_aliasAverage_integrable s hRm hRI).const_mul _
  have htest (ϑ : UnitAddTorus (Fin 4) → ℝ) (hc : Continuous ϑ)
      (hn : ∀ p, 0 ≤ ϑ p) (_hb : ∀ p, ϑ p ≤ 1) (hz : EqOn ϑ 0 Uᶜ) :
      |∫ p, ϑ p * F p| ≤ A * ∫ p, ϑ p := by
    let ψ : C(UnitAddTorus (Fin 4), ℝ) := ⟨ϑ, hc⟩
    have hcut (q : UnitAddTorus (Fin 4)) (hq : ψ q ≠ 0) : δ ≤ covariance_torusDispersion q := by
      by_contra! hh
      exact hq (hz (show q ∉ U from fun hu => (lt_asymm hh hu)))
    have hh := h ψ hn hcut
    rw [covariance_criticalSpectrum_integral hG hG₀ hHm he] at hh
    have h₁ : ∫ q, ϑ q * F q =
        (s : ℝ) ^ 2 * (∫ p, ψ (s • p) * R p) := by
      rw [covariance_aliasAverage_integral s hRm hRI ψ, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun p => by dsimp [F, ψ]; ring)
    rw [h₁]
    have hF₁ : Integrable (fun p => covariance_spinTest s ψ p * H p) :=
      hH.bdd_mul (covariance_spinTest s ψ).continuous.aestronglyMeasurable
        (Eventually.of_forall fun p => (covariance_spinTest s ψ).norm_coe_le_norm p)
    have hR₁ : Integrable (covariance_referenceTest s δ ν 0 ψ hδ hν le_rfl) :=
      (covariance_referenceTest s δ ν 0 ψ hδ hν le_rfl).continuous.integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
    apply le_of_eq_of_le _ hh
    congr 2
    rw [← integral_add hF₁ hR₁]
    exact integral_congr_ae (Eventually.of_forall fun p => by
      dsimp only [R, covariance_spinTest, covariance_referenceTest, covariance_fine_residual, ContinuousMap.coe_mk]
      simp only [zero_mul, add_zero]
      ring)
  exact (ae_restrict_iff' hU.measurableSet).mp (abs_le_of_tests hU hFI A htest)

end Phi44.Proofs
