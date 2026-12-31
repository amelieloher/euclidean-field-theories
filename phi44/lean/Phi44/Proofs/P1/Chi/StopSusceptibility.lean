module

public import Phi44.Proofs.P1.Chi.StopLocal
public import Phi44.Statements.S7.ReferenceAlias
import Phi44.Proofs.P1.Chi.LevelLaw
import Phi44.Proofs.P1.Chi.SpectralTransfer
import Phi44.Proofs.P1.Chi.WaveComparison
import Phi44.Proofs.P1.Chi.WaveVariance
import Phi44.Proofs.Closed.ProofsGaussianReferencePlaneWave
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.S1011.Cov.TorusComparison
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Susceptibility at a limiting stop

Equation (e.chistop), paper line 2992, once the limiting bare mass is known
to lie above the critical point. The proof uses local moments for the
spin spectrum, then transfers to the level spectrum by the observation law.
-/

open Filter MeasureTheory UnitAddTorus Complex
open scoped Topology ENNReal ComplexConjugate

namespace Phi44.Proofs

private theorem chi_even_coeff_of_limit {μ : ℕ → FiniteMeasure (UnitAddTorus (Fin 4))} {c : Site → ℝ}
    (h : ∀ z, Tendsto (fun n => ∫ q, mFourier z q ∂(μ n : Measure _)) atTop (𝓝 (c z : ℂ)))
    (z : Site) : c (-z) = c z := by
  apply Complex.ofReal_injective
  apply tendsto_nhds_unique (h (-z))
  have hh := Complex.continuous_conj.continuousAt.tendsto.comp (h z)
  rw [Complex.conj_ofReal] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_apply, mFourier_neg, integral_conj]

private theorem chi_local_moments_subseq {μ : ℕ → Measure Field} {ρ : Measure Field} {σ : ℕ → ℕ}
    (h : ConvergesLocallyWithMoments μ ρ) (hσ : StrictMono σ) :
    ConvergesLocallyWithMoments (μ ∘ σ) ρ := by
  intro s F hF hP
  obtain ⟨hI, hE, hT⟩ := h s F hF hP
  exact ⟨hI, hσ.tendsto_atTop.eventually hE, hT.comp hσ.tendsto_atTop⟩

private theorem chi_level_side_growth {b Q : ℕ} [NeZero b] [NeZero Q] (hb : 3 ≤ b) (n : ℕ)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun j => levelSide Q b (M j) n) atTop atTop := by
  have hb' : 1 < b := by omega
  have hg := (tendsto_pow_atTop_atTop_of_one_lt hb').comp ((tendsto_sub_atTop_nat n).comp hM)
  exact tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ (NeZero.pos Q)) hg

private theorem chi_memLp_two_of_moment {X : Type*} {μ : Measure (X → ℝ)}
    (x : X) (C : ℝ) (h : (∫⁻ φ, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal C) :
    MemLp (fun φ => φ x) 2 μ := by
  rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
  · exact h.trans_lt ENNReal.ofReal_lt_top
  · exact (measurable_pi_apply x).aestronglyMeasurable

/-- At each site the sub-Gaussian bound yields an actual (L^2) moment. -/
private theorem chi_subGaussian_L2 {b Q M n : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ}
    (h : SubGaussianMoments b Q M C mass g n) :
    (∀ m ≤ n, ∀ x : TorusSite (levelSide Q b M m),
      MemLp (fun φ => φ x) 2 (levelLaw b Q M mass g m)) ∧
    ∀ x : TorusSite (levelSide Q b M 0), MemLp (fun φ => φ x) 2 (spinLaw b Q M mass g) := by
  obtain ⟨hlevel, hspin⟩ := h 2 le_rfl
  exact ⟨fun m hm x => chi_memLp_two_of_moment x _ (hlevel m hm x),
    fun x => chi_memLp_two_of_moment x _ (hspin x)⟩

private theorem chi_torus_law_congr {N L : ℕ} [NeZero N] [NeZero L]
    (he : N = L) (x g : ℝ) :
    torusLaw N (torusGibbs N x g) = torusLaw L (torusGibbs L x g) := by
  subst L
  rfl

private theorem chi_torus_product_congr {N L : ℕ} [NeZero N] [NeZero L]
    (he : N = L) {x g : ℝ}
    (h : ∀ i j : TorusSite N, Integrable (fun φ => φ i * φ j) (torusGibbs N x g)) :
    ∀ i j : TorusSite L, Integrable (fun φ => φ i * φ j) (torusGibbs L x g) := by
  subst L
  exact h

/-- At fixed level and positive terminal mass, a uniformly small precision
error on the stopped tori gives the susceptibility approximation at their
limiting bare mass. -/
public theorem chi_susceptibility_at_stop (hA : GaussianReference.alias.Stmt) (hM : GibbsMoments.Stmt)
    (hfree : FreeStateIsTemperedGibbs.Stmt)
    {b Q : ℕ} [NeZero b] [NeZero Q] (hb : 3 ≤ b) (ho : Odd b) (hQ : Even Q)
    {M : ℕ → ℕ} (hDepth : Tendsto M atTop atTop)
    {n : ℕ} (hnM : ∀ j, n ≤ M j) {mass ν : ℕ → ℝ} {g lam t E C : ℝ} (hg : 0 < g)
    (hlim : Tendsto mass atTop (𝓝 lam)) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hν : ∀ j, ν j ∈ Set.Icc (1 / 2 : ℝ) 2)
    (huniq : ∃! μ : Measure Field, IsTemperedGibbs g lam 0 μ)
    (hnonneg : ∀ z : Site, 0 ≤ ∫ φ, φ 0 * φ z ∂freeState g lam)
    (hfinite : susceptibility g lam < ⊤)
    (hMom : ∀ᶠ j in atTop, SubGaussianMoments b Q (M j) C (mass j) g n)
    (hE : E ≤ (2 * (36 / t))⁻¹)
    (hprec : ∀ᶠ j in atTop, ∀ k : TorusSite (levelSide Q b (M j) n),
      MemLp (wave k) 2 (levelLaw b Q (M j) (mass j) g n) ∧
      0 < sqNorm (levelLaw b Q (M j) (mass j) g n) (wave k) ∧
      ‖((((sqNorm (levelLaw b Q (M j) (mass j) g n) (wave k)).toReal)⁻¹ : ℝ) : ℂ) -
        (convSymbol (refCov b n (levelSide Q b (M j) n) (ν j) t) k)⁻¹‖ ≤ E) :
    |(susceptibility g lam).toReal - (((b : ℝ) ^ n) ^ 2 / t - 1 / 64)| ≤
      ((b : ℝ) ^ n) ^ 2 * (2 * (36 / t) ^ 2 * E) := by
  let L j := levelSide Q b (M j) 0
  let : ∀ j, NeZero (L j) := fun j => inferInstanceAs (NeZero (levelSide Q b (M j) 0))
  obtain ⟨σ, hσ, hlocal⟩ := chi_stop_subsequence_of hM hfree hg huniq
    (L := L) (chi_level_side_growth hb 0 hDepth) hlim
  obtain ⟨v, hv, κ, hκ, hvlim⟩ := isCompact_Icc.tendsto_subseq (x := ν ∘ σ) (fun j => hν (σ j))
  let p := σ ∘ κ
  have hp := (hσ.comp hκ).tendsto_atTop
  let N j := levelSide Q b (M (p j)) n
  let s := b ^ n
  let : NeZero s := inferInstanceAs (NeZero (b ^ n))
  let : ∀ j, NeZero (N j) := fun j => inferInstanceAs (NeZero (levelSide Q b (M (p j)) n))
  let : ∀ j, NeZero (s * N j) := fun j => inferInstance
  let τ := tau b n
  have hτ : 0 ≤ τ := by dsimp [τ, tau]; positivity
  have hN := chi_level_side_growth (Q := Q) hb n (hDepth.comp hp)
  have heq (j : ℕ) : L (p j) = s * N j := covariance_levelSide_split b Q (M (p j)) n (hnM (p j))
  have hlocal' : ConvergesLocallyWithMoments
      (fun j => torusLaw (s * N j) (torusGibbs (s * N j) (mass (p j)) g)) (freeState g lam) := by
    have hh := chi_local_moments_subseq hlocal hκ
    have he (j : ℕ) :
        torusLaw (s * N j) (torusGibbs (s * N j) (mass (p j)) g) =
          torusLaw (L (p j)) (torusGibbs (L (p j)) (mass (p j)) g) := by
      exact chi_torus_law_congr (heq j).symm _ _
    simp only [he]
    exact hh
  have hInt : ∀ᶠ j in atTop, ∀ x y : TorusSite (s * N j),
      Integrable (fun φ => φ x * φ y) (torusGibbs (s * N j) (mass (p j)) g) := by
    filter_upwards [hp.eventually hMom] with j hj
    have hh := (chi_subGaussian_L2 hj).2
    have hi (x y : TorusSite (L (p j))) :
        Integrable (fun φ => φ x * φ y) (torusGibbs (L (p j)) (mass (p j)) g) :=
      (hh x).integrable_mul (hh y)
    exact chi_torus_product_congr (heq j) hi
  let c (z : Site) := ∫ φ, φ z * φ 0 ∂freeState g lam
  have hcoeff := chi_spin_coeff_tendsto hlocal' hInt
  obtain ⟨hc, hsum⟩ := chi_summable_correlations_of hnonneg hfinite
  obtain ⟨S, _, hS0, hS, hWeak⟩ :=
    chi_spectrum_tendsto_of_summable hc (chi_even_coeff_of_limit hcoeff) hcoeff
  let V (j : ℕ) (k : TorusSite (N j)) := ∫ φ, ‖wave k φ‖ ^ 2 ∂levelLaw b Q (M (p j)) (mass (p j)) g n
  have hV : ∀ᶠ j in atTop, ∀ k, 0 ≤ V j k :=
    Eventually.of_forall fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hVform : ∀ᶠ j in atTop, ∀ k, V j k = τ + (s : ℝ)⁻¹ ^ 2 *
      ∑ l : Fin 4 → Fin s, aliasF s (torusMomentum k) l ^ 2 *
        ((covariance_torusSmoothing (covariance_momentumQuotient (torusMomentum (covariance_aliasIndex k l)))) ^ 2 *
          (∫ φ, ‖wave (covariance_aliasIndex k l) φ‖ ^ 2 ∂torusGibbs (s * N j) (mass (p j)) g) +
        covariance_torusSmoothing (covariance_momentumQuotient (torusMomentum (covariance_aliasIndex k l))) / 64) := by
    filter_upwards [hp.eventually hMom] with j hj k
    obtain ⟨hl, hspin⟩ := chi_subGaussian_L2 hj
    simpa only [covariance_torusSmoothing_eval] using chi_chain_wave_variance chi_levelLawChain
      gaussianReferencePlaneWave hg ho n (hnM (p j)) hl hspin k
  have hW := chi_observation_spectrum_tendsto ho.pow hN hτ hV S hS hWeak hVform
  have hv₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hv.1
  have hν₀ (j : ℕ) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hν (p j)).1
  have hB := chi_stop_spectrum_zero_bound (E := 2 * (36 / t) ^ 2 * E) ho.pow hN hτ ht.1 hν₀ hv₀ hvlim hV S hS hW
  have hbnd : ∀ᶠ j in atTop, ∀ k : TorusSite (N j),
      |V j k - (τ + ∑ l : Fin 4 → Fin s,
        aliasF s (torusMomentum k) l ^ 2 / aliasA s (ν (p j)) t (torusMomentum k) l)| ≤ 2 * (36 / t) ^ 2 * E := by
    filter_upwards [hp.eventually hprec] with j hj k
    obtain ⟨hl, hpos, hp'⟩ := hj k
    have hfin : sqNorm (levelLaw b Q (M (p j)) (mass (p j)) g n) (wave k) ≠ ⊤ := by
      have hh := hl.eLpNorm_lt_top
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hl.aestronglyMeasurable] at hh
      intro ht'
      have hpow : (sqNorm (levelLaw b Q (M (p j)) (mass (p j)) g n) (wave k)) ^ (1 / (2 : ℝ)) < ⊤ := by
        simpa only [eLpNorm', sqNorm, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using hh
      rw [ht', ENNReal.top_rpow_of_pos (by norm_num)] at hpow
      exact (lt_irrefl ⊤) hpow
    have hU := ENNReal.toReal_pos hpos.ne' hfin
    have hNeven : Even (N j) := hQ.mul_right _
    have hbnd := chi_ref_symbol_comparison hA gaussianReferencePlaneWave torusFourier hb ho
      hNeven n (hν (p j)) ht k ht.1 le_rfl hU hE hp'
    dsimp only [V]
    rw [← covariance_wave_sqNorm_toReal hl]
    exact hbnd
  have hS0' : S 0 = (susceptibility g lam).toReal := hS0.trans hsum
  simpa only [hS0', s, Nat.cast_pow] using hB hbnd

end Phi44.Proofs
