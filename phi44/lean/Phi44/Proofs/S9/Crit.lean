module

public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.TwoMassesAtStop
public import Phi44.Statements.S8b.MovingStop
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Statements.S9.ExtremalMeasures
public import Phi44.Statements.S9.GibbsMoments
public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.Foundations.S1011.FreeState
public import Phi44.Statements.Foundations.P1.LatticeGreen
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S9.Crit.TunedPhase
import Phi44.Proofs.S9.Crit.Susceptibility
import Phi44.Proofs.S9.Crit.SpectralLimit
import Phi44.Proofs.S9.Crit.RiemannLebesgue
import Phi44.Proofs.S9.Crit.CriticalUniqueness
import Phi44.Proofs.S9.Crit.CriticalDivergence
import Phi44.Proofs.S9.Crit.PeriodicDensity
import Phi44.Proofs.S9.Crit.Mixing
import Mathlib.Topology.Order.LeftRightNhds

/-! Theorem 9.4, part A, at paper lines 2858–2901. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem sqNorm_eq_ofReal_integral {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {F : TorusField N → ℂ} (h : MemLp F 2 μ) :
    sqNorm μ F = ENNReal.ofReal (∫ φ, ‖F φ‖ ^ 2 ∂μ) := by
  have hi := h.norm.integrable_sq
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [sqNorm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private theorem tuned_scale_inverse (D : TunedSetup) (hb : 3 ≤ D.b) :
    Tendsto (fun n => (D.ell n ^ 2)⁻¹) atTop (𝓝 0) := by
  have hb' : (1 : ℝ) < (D.b : ℝ) := by exact_mod_cast (show 1 < D.b by omega)
  exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_pow_atTop_atTop_of_one_lt hb')).inv_tendsto_atTop

/-- The critical point and the infinite-volume conclusions of Theorem 9.4. -/
public theorem criticalPoint_of (h1 : Phi44.TwoMassesAtStop.Stmt) (h2 : Phi44.MovingStop.Stmt)
    (h3 : Phi44.BelowTunedMass.Stmt) (h4 : Phi44.TunedMass.Stmt) (h5 : Phi44.FlowExports.Stmt)
    (h6 : Phi44.ExtremalMeasures.Stmt) (h7 : Phi44.PressureLimit.Stmt) (h8 : Phi44.GibbsMoments.Stmt)
    (h9 : Phi44.GriffithsGinibre.Stmt) (h10 : Phi44.InfraredBound.Stmt) (h11 : Phi44.GPPSCriterion.Stmt)
    (h12 : Phi44.DataGibbsIsProbability.Stmt) (h13 : Phi44.FreeStateLaw.Stmt)
    (h14 : Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt) (h15 : Phi44.LatticeGreenFunction.Stmt)
    (h16 : Phi44.TorusFourier.Stmt) (h17 : Phi44.RiemannSum.ofCellOscillation.Stmt) :
    Phi44.CriticalPoint.Stmt := by
  obtain ⟨D, A, B, C, E, c, F, hb, hratio, hA, hB, hC, hE, hc, hF, hsetup⟩ :=
    critical_setup h1 h2 h3 h4 h5
  obtain ⟨g₀, hg₀, hgsetup⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsetup
  refine ⟨g₀, hg₀, C, hC, F⁻¹, inv_pos.mpr hF, fun g hg hgg₀ => ?_⟩
  obtain ⟨mass, hm, hstops⟩ := hgsetup ⟨hg, hgg₀⟩
  obtain ⟨a, ha, haexp, habove, hbelow, htorus⟩ :=
    critical_tuned_phase h12 h9 h6 h7 D hb hg hA hC hE hc
      (fun M hM => (hm M hM).2.1) hstops
  have hL := critical_side_tendsto D hb
  obtain ⟨σ, μ, hσ, hμ, hconv⟩ := critical_torus_subsequence h8 hg hL ha
  have hσlarge : ∀ᶠ n in atTop, 1 ≤ σ n := hσ.tendsto_atTop.eventually (eventually_ge_atTop 1)
  have hEven (n : ℕ) : Even (D.side (σ n)) := hratio.2.2.1.mul_right _
  let τ (n : ℕ) := D.θ / (D.ell (σ n)) ^ 2
  have hτ (n : ℕ) : 0 ≤ τ n := div_nonneg hratio.1.le (sq_nonneg _)
  have hscale := (tuned_scale_inverse D hb).comp hσ.tendsto_atTop
  have hτlim : Tendsto τ atTop (𝓝 0) := by
    simpa only [τ, div_eq_mul_inv, Function.comp_apply, mul_zero] using hscale.const_mul D.θ
  have hlow : ∀ᶠ n in atTop, ∀ j : TorusSite (D.side (σ n)),
      F⁻¹ ≤ (latticeSymbol (criticalCenteredMomentum j) + τ n) *
        ∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs (D.side (σ n)) (mass (σ n)) g := by
    filter_upwards [hσlarge] with n hn
    intro j
    obtain ⟨hMem, hpos, hbnd⟩ := (hm (σ n) hn).2.2.2 j
    let W := ∫ φ, ‖wave j φ‖ ^ 2 ∂torusGibbs (D.side (σ n)) (mass (σ n)) g
    have hW : 0 < W := ENNReal.ofReal_pos.mp ((sqNorm_eq_ofReal_integral hMem) ▸ hpos)
    rw [sqNorm_eq_ofReal_integral hMem, ENNReal.toReal_ofReal hW.le, ← criticalCenteredMomentum_symbol] at hbnd
    have hh := (div_le_iff₀ hW).mp (show 1 / W ≤
      F * (latticeSymbol (criticalCenteredMomentum j) + τ n) by simpa only [one_div] using hbnd)
    change F⁻¹ ≤ (latticeSymbol (criticalCenteredMomentum j) + τ n) * W
    rw [← one_div]
    exact (div_le_iff₀ hF).2 (by linarith only [hh])
  have hz : Tendsto (fun n => (D.side (σ n) : ℝ)⁻¹ ^ 4 *
      ∫ φ, ‖wave (0 : TorusSite (D.side (σ n))) φ‖ ^ 2 ∂torusGibbs (D.side (σ n)) (mass (σ n)) g)
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n => (B / (D.Q : ℝ) ^ 4) * (D.ell (σ n) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using hscale.const_mul (B / (D.Q : ℝ) ^ 4)
    apply squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (by positivity)
      (integral_nonneg fun _ => sq_nonneg _)) _ ht
    filter_upwards [hσlarge] with n hn
    rw [critical_zero_mode h12 hg]
    refine (mul_le_mul_of_nonneg_left (hm (σ n) hn).2.2.1 (by positivity)).trans_eq ?_
    have hQ : (D.Q : ℝ) ≠ 0 := by exact_mod_cast D.Q_pos.ne'
    have hℓ : D.ell (σ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast D.b_pos.ne')
    have hs : (D.side (σ n) : ℝ) = (D.Q : ℝ) * D.ell (σ n) := by
      simp only [TunedSetup.side, levelSide, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow, TunedSetup.ell]
    rw [hs]
    field_simp [hQ, hℓ]
  let : ∀ n : ℕ, NeZero ((D.side ∘ σ) n) := fun n =>
    (inferInstance : NeZero (D.side (σ n)))
  obtain ⟨G, hGi, hGb, hGcoeff⟩ := critical_local_spectral_density h12 h16 h17 hg
    (hL.comp hσ.tendsto_atTop) hEven hconv (inv_pos.mpr hF) hτ hτlim hlow h10 hz
  have hdecay : Tendsto (fun x : Site => ∫ φ, φ 0 * φ x ∂μ) cofinite (𝓝 0) := by
    have hlim := (critical_fourier_decay hGi).2.const_mul (((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ)
    have h' := Complex.continuous_re.continuousAt.tendsto.comp hlim
    rw [mul_zero, Complex.zero_re] at h'
    exact h'.congr (fun x => by
      change ((↑((2 * Real.pi)⁻¹ ^ 4) : ℂ) * ∫ p in brillouinZone,
        Complex.exp (Complex.I * (momentumDot p x : ℂ)) * (G p : ℂ)).re = _
      rw [← hGcoeff x, Complex.ofReal_re])
  obtain ⟨hu, hGibbs, hinv, heq⟩ := critical_unique_of_tuned_decay h12 h7 h9 h13 h14 h11 h6 h8 hg
    (hL.comp hσ.tendsto_atTop) (ha.comp hσ.tendsto_atTop) hμ hconv hdecay
  have hGa := (h13 g hg a).2.2
  have hGa_pos := h14 g hg a (freeState g a) (h13 g hg a).1 hGa
  have hGcoeff' (x : Site) :
      ((∫ φ, φ 0 * φ x ∂freeState g a : ℝ) : ℂ) =
        ((2 * Real.pi)⁻¹ ^ 4 : ℝ) * ∫ p in brillouinZone,
          Complex.exp (Complex.I * (momentumDot p x : ℂ)) * (G p : ℂ) := by
    rw [heq]
    exact hGcoeff x
  have hχa : susceptibility g a = ⊤ :=
    critical_susceptibility_diverges hGa_pos hGi (inv_pos.mpr hF) (hGb.mono fun _ h => h.1) hGcoeff'
  have hχ (m : ℝ) : susceptibility g m < ⊤ ↔ a < m := by
    constructor
    · intro hm
      by_contra! hma
      have hh := critical_susceptibility_antitone h9 h13 hg hma
      rw [hχa] at hh
      exact (not_le_of_gt hm) hh
    · intro hm
      obtain ⟨n, _, hn⟩ := htorus m hm
      exact (critical_susceptibility_le h12 h7 h9 h13 h14 hg m (B * D.ell n ^ 2) hL hn).trans_lt
        ENNReal.ofReal_lt_top
  have hcrit : criticalMass g = a := criticalMass_eq_of_iff hχ
  obtain ⟨H, hHi, hHeq, hperiod, hHbd⟩ := critical_periodic_density hGi hGb
  have hmix : IsMixing (freeState g a) := critical_mixing_of_unique h12 h8 hg hGibbs hu hinv
  refine ⟨?_, fun m => (h13 g hg m).2.2, h15.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, H, ?_, hHbd⟩
  · intro m h U η
    rw [← dataSpecification_uniform]
    exact ((h12 g hg).1 (SiteData.uniform m h) U η).1
  · rw [hcrit]
    simpa only [neg_mul] using haexp
  · rw [hcrit]
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hm'
    · exact hu
    · exact habove m hm'
  · simpa only [hcrit] using hbelow
  · simpa only [hcrit] using hχ
  · change IsTemperedGibbs g (criticalMass g) 0 (freeState g (criticalMass g))
    rwa [hcrit]
  · change IsTranslationInvariant (freeState g (criticalMass g))
    rwa [hcrit]
  · change IsMixing (freeState g (criticalMass g))
    rwa [hcrit]
  · refine ⟨hHi, hperiod, fun x => ?_⟩
    change ((∫ φ, φ 0 * φ x ∂freeState g (criticalMass g) : ℝ) : ℂ) = _
    rw [hcrit, hGcoeff' x]
    congr 1
    exact integral_congr_ae (hHeq.mono fun p hp => by
      dsimp only
      rw [hp])

end Phi44.Proofs
