module

public import Phi44.Proofs.S8b.Exports.BarePosterior
public import Phi44.Proofs.S8b.Exports.PosteriorMarginal
import Phi44.Proofs.S8b.Exports.Posterior
import Mathlib.MeasureTheory.Function.L2Space

/-! The averaged posterior fluctuation bound for the bare cubic force,
paper line 2656. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

private theorem posterior_cubic_wave_memLp (hs : FirstObservationPosterior.site.Stmt)
    {N : ℕ} [NeZero N] {mass g : ℝ} (hg : 0 < g) (p : TorusSite N) (u : TorusField N) :
    MemLp (fun φ => wave p (fun x => φ x ^ 3)) 2 (spinConditionalLaw N mass g u) := by
  let ν (x : TorusSite N) := singleSiteFirstPosterior mass g (u x)
  let : ∀ x, IsProbabilityMeasure (ν x) := fun x => isProbabilityMeasure_tilted ((hs.1 N mass g hg u x).1)
  have h (x : TorusSite N) : MemLp (fun s : ℝ => s ^ 3) 2 (ν x) := by
    refine (memLp_two_iff_integrable_sq
      (f := fun s : ℝ => s ^ 3) (by fun_prop)).mpr ?_
    simpa only [← pow_mul] using exports_site_posterior_power_integrable (mass := mass) (u := u x) hg 6
  rw [exports_spinConditionalLaw_eq_pi]
  unfold wave
  exact memLp_finsetSum _ fun x _ =>
    (((h x).comp_measurePreserving (measurePreserving_eval _ x)).ofReal).const_mul _

private theorem spin_six_bound {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hMom : SubGaussianMoments b Q M C mass g n) (x : TorusSite (levelSide Q b M 0)) :
    (∫⁻ φ, ENNReal.ofReal (φ x ^ (6 : ℕ)) ∂spinLaw b Q M mass g) ≤
      ENNReal.ofReal ((C * Real.sqrt 6) ^ 6) := by
  have hh := (hMom 6 (by norm_num)).2 x
  have h := (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 6)).mp (by simpa only [one_div] using hh)
  have hc : 0 ≤ C * Real.sqrt 6 := by positivity
  have he (φ : TorusField (levelSide Q b M 0)) :
      ENNReal.ofReal (φ x ^ (6 : ℕ)) = ‖φ x‖ₑ ^ (6 : ℝ) := by
    rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
      ← abs_pow, abs_of_nonneg ((by decide : Even 6).pow_nonneg _)]
  simpa only [he, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow hc] using h

/-- The diagonal posterior variance bound integrates to the sixth-moment
bound of the spin law, with no volume factor. -/
public theorem exports_bare_cubic_fluctuation_bound (hs : FirstObservationPosterior.site.Stmt)
    (hD : FlowDomain.Stmt) (hChain : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {C mass g : ℝ} {n : ℕ}
    (hg : 0 < g) (hC : 0 ≤ C) (hMom : SubGaussianMoments b Q M C mass g n)
    (p : TorusSite (levelSide Q b M 0)) :
    let N := levelSide Q b M 0
    let F (φ : TorusField N) := wave p (fun x => φ x ^ 3)
    (∫⁻ u, ∫⁻ φ, ‖F φ - spinCondExp N mass g F u‖ₑ ^ 2 ∂spinConditionalLaw N mass g u
      ∂levelLaw b Q M mass g 0) ≤ ENNReal.ofReal ((C * Real.sqrt 6) ^ 6) := by
  intro N F
  let μ := spinLaw b Q M mass g
  let ν := levelLaw b Q M mass g 0
  let κ := spinConditionalLaw N mass g
  have hmarg : ν.bind κ = μ := exports_first_posterior_marginal hD hChain hg
  have hκ : Measurable κ := exports_spinConditionalLaw_measurable mass g
  let J (x : TorusSite N) (u : TorusField N) := ∫⁻ φ, ENNReal.ofReal (φ x ^ (6 : ℕ)) ∂κ u
  have hJ (x : TorusSite N) : Measurable (J x) :=
    (Measure.measurable_lintegral (f := fun φ : TorusField N => ENNReal.ofReal (φ x ^ (6 : ℕ)))
      (by fun_prop)).comp hκ
  let d := (((N : ℝ) ^ 4)⁻¹ : ℝ)
  have hd : 0 ≤ d := by positivity
  have hPoint (u : TorusField N) :
      ∫⁻ φ, ‖F φ - spinCondExp N mass g F u‖ₑ ^ 2 ∂κ u ≤ ENNReal.ofReal d * ∑ x, J x u := by
    let : IsProbabilityMeasure (κ u) := ((hD b Q M mass g hg).2.1 u).isProbabilityMeasure
    have hF : MemLp F 2 (κ u) := posterior_cubic_wave_memLp hs hg p u
    have hInt : Integrable (fun φ => ‖F φ - spinCondExp N mass g F u‖ ^ 2) (κ u) :=
      (hF.sub (memLp_const _)).integrable_norm_pow (p := 2) (by decide)
    have hvar := exports_bare_cubic_posterior_variance hs (mass := mass) hg p u
    have hL : (∫⁻ φ, ‖F φ - spinCondExp N mass g F u‖ₑ ^ 2 ∂κ u) =
        ENNReal.ofReal (∫ φ, ‖F φ - spinCondExp N mass g F u‖ ^ 2 ∂κ u) := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _)]
      simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hJ' (x : TorusSite N) :
        J x u = ENNReal.ofReal (∫ s : ℝ, s ^ 6 ∂singleSiteFirstPosterior mass g (u x)) := by
      dsimp only [J, κ]
      rw [exports_spinConditionalLaw_eq_firstPosterior]
      let f (s : ℝ) := s ^ (6 : ℕ)
      have hi : Integrable f (singleSiteFirstPosterior mass g (u x)) :=
        exports_site_posterior_power_integrable hg 6
      have hh := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (by decide : Even 6).pow_nonneg _)
      calc
        _ = ∫⁻ s, ENNReal.ofReal (f s) ∂singleSiteFirstPosterior mass g (u x) := by
          rw [← (hs.1 N mass g hg u x).2,
            lintegral_map (f := fun s => ENNReal.ofReal (f s)) (by unfold f; fun_prop) (measurable_pi_apply x)]
        _ = _ := hh.symm
    rw [hL]
    refine (ENNReal.ofReal_le_ofReal hvar).trans_eq ?_
    rw [ENNReal.ofReal_mul hd, ENNReal.ofReal_sum_of_nonneg]
    · simp only [hJ']; rfl
    · exact fun _ _ => integral_nonneg fun _ => (by decide : Even 6).pow_nonneg _
  have hsum (x : TorusSite N) : (∫⁻ u, J x u ∂ν) ≤ ENNReal.ofReal ((C * Real.sqrt 6) ^ 6) := by
    dsimp only [J]
    have hmeas : Measurable (fun φ : TorusField N => ENNReal.ofReal (φ x ^ (6 : ℕ))) := by fun_prop
    rw [← Measure.lintegral_bind hκ.aemeasurable hmeas.aemeasurable, hmarg]
    exact spin_six_bound hC hMom x
  change (∫⁻ u, ∫⁻ φ, ‖F φ - spinCondExp N mass g F u‖ₑ ^ 2 ∂κ u ∂ν) ≤ _
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun x _ => hJ x), lintegral_finsetSum _ (fun x _ => hJ x)]
  calc
    _ ≤ ENNReal.ofReal d * (∑ _ : TorusSite N, ENNReal.ofReal ((C * Real.sqrt 6) ^ 6)) :=
      by gcongr; exact hsum _
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul hd]
      have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      simp only [Finset.card_univ, show Fintype.card (TorusSite N) = N ^ 4 by simp [TorusSite],
        Nat.cast_pow, d]
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN), one_mul]

end Phi44.Proofs
