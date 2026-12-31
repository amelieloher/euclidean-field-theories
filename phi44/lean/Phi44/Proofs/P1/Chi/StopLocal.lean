module

public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.Foundations.P1.Gibbs
public import Phi44.Proofs.S1011.Cov.SpinLimit
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S9.Crit.LocalLimit

/-!
# Local convergence of the stopped spin laws

At a limiting stop whose bare mass is strictly above the critical mass,
uniqueness identifies the local moment limit from Lemma 9.1 with the free
state (Proposition 1.1, line 2983).
-/

open Filter MeasureTheory UnitAddTorus
open scoped Topology ENNReal

namespace Phi44.Proofs

/-- A convergent sequence of stopped masses strictly above criticality at its
limit has a subsequence with the free-state local moment limit. -/
public theorem chi_stop_subsequence_of (hM : GibbsMoments.Stmt)
    (hfree : FreeStateIsTemperedGibbs.Stmt) {g lam : ℝ} (hg : 0 < g)
    (huniq : ∃! μ : Measure Field, IsTemperedGibbs g lam 0 μ)
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] {mass : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (hmass : Tendsto mass atTop (𝓝 lam)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ConvergesLocallyWithMoments
      (fun n => torusLaw (L (σ n)) (torusGibbs (L (σ n)) (mass (σ n)) g)) (freeState g lam) := by
  obtain ⟨σ, μ, hσ, hGibbs, hconv⟩ := critical_torus_subsequence hM hg hL hmass
  obtain ⟨ν, _, hν⟩ := huniq
  have heq : μ = freeState g lam := (hν μ hGibbs).trans (hν _ (hfree g hg lam)).symm
  exact ⟨σ, hσ, heq ▸ hconv⟩

private theorem chi_pair_tendsto {μ : ℕ → Measure Field} {ν : Measure Field}
    (h : ConvergesLocallyWithMoments μ ν) (z : Site) :
    Tendsto (fun n => ∫ φ, φ z * φ 0 ∂μ n) atTop (𝓝 (∫ φ, φ z * φ 0 ∂ν)) := by
  classical
  let s : Finset Site := {z, 0}
  let x : s := ⟨z, by simp [s]⟩
  let y : s := ⟨0, by simp [s]⟩
  let F (φ : s → ℝ) := φ x * φ y
  have hc : Continuous F := (continuous_apply x).mul (continuous_apply y)
  have hp : PolyBounded F := by
    refine ⟨1, 2, fun φ => ?_⟩
    change |φ x * φ y| ≤ _
    rw [abs_mul, one_mul, sq]
    have hl (a : s) : |φ a| ≤ 1 + ∑ i, |φ i| :=
      (Finset.single_le_sum (f := fun i => |φ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul (hl x) (hl y) (abs_nonneg _) ((abs_nonneg _).trans (hl x))
  exact (h s F hc hp).2.2

/-- The Fourier coefficients of the spin spectrum converge to the spin
correlations whenever the stopped tori converge locally with all moments. -/
public theorem chi_spin_coeff_tendsto {g : ℝ} {ν : Measure Field}
    {L : ℕ → ℕ} [∀ n, NeZero (L n)] {mass : ℕ → ℝ}
    (hlocal : ConvergesLocallyWithMoments (fun n => torusLaw (L n) (torusGibbs (L n) (mass n) g)) ν)
    (hI : ∀ᶠ n in atTop, ∀ x y : TorusSite (L n),
      Integrable (fun φ => φ x * φ y) (torusGibbs (L n) (mass n) g))
    (z : Site) :
    Tendsto (fun n => ∫ p, mFourier z p ∂(covariance_spinSpectrum (L n) (mass n) g : Measure _))
      atTop (𝓝 (((∫ φ, φ z * φ 0 ∂ν) : ℝ) : ℂ)) := by
  have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp (chi_pair_tendsto hlocal z)
  refine hlim.congr' ?_
  filter_upwards [hI] with n hn
  rw [covariance_spinSpectrum_coefficient torusFourier _ _ hn]
  change ((∫ φ, φ z * φ 0 ∂torusLaw (L n) (torusGibbs (L n) (mass n) g) : ℝ) : ℂ) = _
  apply congrArg Complex.ofReal
  unfold torusLaw
  have hm : Measurable (periodize (L n)) := Measurable.of_eval fun x => measurable_pi_apply _
  have hmeas : Measurable (fun φ : Field => φ z * φ 0) :=
    (measurable_pi_apply z).mul (measurable_pi_apply 0)
  rw [integral_map hm.aemeasurable hmeas.aestronglyMeasurable]
  have hz : (fun i : Fin 4 => ((0 : Site) i : ZMod (L n))) = 0 := by
    funext i
    simp only [Pi.zero_apply, Int.cast_zero]
  simp only [periodize, hz]

/-- At a mass above the critical point the spin covariance is absolutely
summable, and its sum is the real susceptibility. -/
public theorem chi_summable_correlations_of {g lam : ℝ}
    (hnonneg : ∀ z : Site, 0 ≤ ∫ φ, φ 0 * φ z ∂freeState g lam)
    (hfinite : susceptibility g lam < ⊤) :
    let c (z : Site) := ∫ φ, φ z * φ 0 ∂freeState g lam
    Summable c ∧ ∑' z, c z = (susceptibility g lam).toReal := by
  intro c
  have hc (z : Site) : 0 ≤ c z := by simpa only [c, mul_comm] using hnonneg z
  have heq : susceptibility g lam = ∑' z, ENNReal.ofReal (c z) := by
    simp only [susceptibility, c, mul_comm]
  rw [heq] at hfinite ⊢
  let h (z : Site) : NNReal := ⟨c z, hc z⟩
  have hcoe (z : Site) : ENNReal.ofReal (c z) = (h z : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (hc z)
  simp_rw [hcoe] at hfinite ⊢
  have hs := ENNReal.tsum_coe_ne_top_iff_summable.mp hfinite.ne
  refine ⟨NNReal.summable_coe.mpr hs, ?_⟩
  rw [← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  exact (NNReal.coe_tsum (f := h)).symm

end Phi44.Proofs
