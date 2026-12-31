module

public import Phi44.Proofs.P1.MobLim.KernelResponse
public import Phi44.Proofs.P1.MobLim.KernelFourier
public import Phi44.Statements.S1314.InfVol
import Phi44.Proofs.P1.MobLim.ShiftResponse
import Phi44.Proofs.P1.MobLim.SpinSpectrum
import Phi44.Proofs.P1.MobLim.WeightedSpinFourier
import Phi44.Proofs.S1011.Cov.TorusDensity

/-!
# The critical slow-compression symbol

At (s=R^{-2}) the multiplier of the slow compression is (alpha_R-1)
(Theorem E, Step 1, paper lines 5027–5040).
-/

open Filter MeasureTheory UnitAddTorus Set
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs.MobLim

private theorem symbol_algebra {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ : ℝ → Ω → Field} {R : ℝ} (hR : 0 < R) (p : Fin 4 → ℝ)
    (hreal : (dynSymbol φ P R p).im = 0) (hnz : dynSymbolInv φ P R p ≠ 0)
    {A : ℂ} (h : 1 - ((R ^ 2)⁻¹ : ℝ) * ((1 + A) * dynSymbolInv φ P R p) =
      (symbolAtInfinity φ P p : ℂ) * dynSymbolInv φ P R p) :
    A = ((alphaSymbol φ P R p - 1 : ℝ) : ℂ) := by
  let s : ℂ := ((R ^ 2)⁻¹ : ℝ)
  let K := dynSymbolInv φ P R p
  let D : ℂ := (symbolAtInfinity φ P p : ℂ)
  have he : dynSymbol φ P R p = ((dynSymbol φ P R p).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hreal
  have hh : K⁻¹ = D + s * (1 + A) := by
    calc
      _ = 1 / K := (one_div K).symm
      _ = _ := ((eq_div_iff hnz).2 (by
        change (D + s * (1 + A)) * K = 1
        linear_combination -h)).symm
  have hh' : (R : ℂ) ^ 2 * (dynSymbol φ P R p - D) = 1 + A := by
    rw [dynSymbol, show dynSymbolInv φ P R p = K from rfl, hh]
    have hs : (R : ℂ) ^ 2 * s = 1 := by
      dsimp only [s]
      rw [Complex.ofReal_inv, Complex.ofReal_pow, mul_inv_cancel₀]
      exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne')
    rw [add_sub_cancel_left, ← mul_assoc, hs, one_mul]
  simp only [alphaSymbol, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one]
  rw [← he, show (symbolAtInfinity φ P p : ℂ) = D from rfl, hh']
  ring

/-- Step 1 of Theorem E. The compression of the shifted slow resolvent is
the Fourier multiplier (alpha_R-1), expressed in the paper's momentum
coordinates. -/
public theorem slowCompression_critical_multiplier
    {g : ℝ} [IsProbabilityMeasure (criticalLaw g)] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {φ : ℝ → Ω → Field}
    {C R : ℝ} (hR : 0 < R) (hφ : IsCriticalLangevin g ξ φ P)
    (hstat : IsStationaryProcess φ P) (htrans : IsTranslationInvariant (criticalLaw g))
    (hc : GradientClosable (criticalLaw g))
    (hC : ∀ F V, (F, V) ∈ gradGraph (criticalLaw g) → ‖meanGrad (criticalLaw g) V‖ ≤ C * ‖F‖)
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 (criticalLaw g))
    (hderiv : ∀ t ≥ 0, ∀ x : Site, HasDerivWithinAt (fun r => dynCorrelation φ P r x)
      (-dynKernel φ P t x) (Ici 0) t)
    (hkernel : ∀ t ≥ 0,
      (∀ x : Site, 0 ≤ dynKernel φ P t x ∧ dynKernel φ P t x = dynKernel φ P t (-x)) ∧
      Summable (dynKernel φ P t) ∧ ∑' x, dynKernel φ P t x ≤ 1)
    (hex : criticalGeneratorResolventExistsUnique g)
    (hres : ∀ (F G : L2 (criticalLaw g)) (U : L2 (criticalLaw g)),
      IsGradResolvent (criticalLaw g) (R ^ 2)⁻¹ F U →
      IntegrableOn (fun t => Real.exp (-(R ^ 2)⁻¹ * t) * timePairing φ P G F t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Real.exp (-(R ^ 2)⁻¹ * t) * timePairing φ P G F t = ⟪G, U⟫_ℝ)
    {Ghat : (Fin 4 → ℝ) → ℝ} (hGhat : IsCriticalSpectralDensity g Ghat)
    {c : ℝ} (hlo : 0 < c) (hIR : ∀ᵐ p : Fin 4 → ℝ, c / latticeSymbol p ≤ Ghat p ∧ Ghat p ≤ 1 / latticeSymbol p)
    (hinf : ∀ᵐ p ∂volume.restrict brillouinZone, 0 < Ghat p ∧ symbolAtInfinity φ P p = (Ghat p)⁻¹)
    (hreal : ∀ p, (dynSymbol φ P R p).im = 0)
    (hnz : ∀ p, dynSymbolInv φ P R p ≠ 0) :
    let hs : 0 < (R ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hR)
    ∃ a : FourierL2 (Fin 4),
      (∀ u : ComplexEll2, latticeFourierIso (complexify (slowCompression hs hC) u) =ᵐ[fourierHaar (Fin 4)]
        fun p => a p * latticeFourierIso u p) ∧
      ∀ᵐ p ∂volume.restrict brillouinZone,
        a (covariance_momentumQuotient p) = ((alphaSymbol φ P R p - 1 : ℝ) : ℂ) := by
  intro hs
  let μ := criticalLaw g
  let s : ℝ := (R ^ 2)⁻¹
  let J := spinGradient hc hC hspin
  let N := slowCompression hs hC
  let b (x : Site) := spinInSpan (hspin x)
  obtain ⟨a, ha⟩ := translation_commutant (complexify N)
    (complexify_commutes_shift N (slowCompression_commutes_shift htrans hs hc hC))
  refine ⟨a, ha, ?_⟩
  obtain ⟨U, k, _, hk, hJ, hpair⟩ := critical_laplaceKernel_spinResponse hs hφ hstat hc hC hspin hderiv
    (fun t ht => ⟨fun x => ((hkernel t ht).1 x).1, (hkernel t ht).2⟩) hex hres
  let V := (spinSpan μ).toSubmodule.orthogonalProjectionOnto U
  let W := b 0 - s • V
  have hWP (x : Site) : ⟪b x, W⟫_ℝ = k x := by
    have hh := hpair (b x)
    rw [gradient_of_spin hc hC hspin x, lp.inner_single_left, RCLike.inner_apply, conj_trivial, mul_one] at hh
    have hv : ⟪(b x : L2 μ), (V : L2 μ)⟫_ℝ = ⟪(b x : L2 μ), U⟫_ℝ := by
      have hp := (spinSpan μ).toSubmodule.sub_starProjection_mem_orthogonal U
      have hz := hp (b x) (b x).property
      change ⟪(b x : L2 μ), U - (V : L2 μ)⟫_ℝ = 0 at hz
      rwa [inner_sub_right, sub_eq_zero, eq_comm] at hz
    change ⟪(b x : L2 μ), (b 0 : L2 μ) - s • (V : L2 μ)⟫_ℝ = _
    rw [inner_sub_right, real_inner_smul_right, hv, show (b 0 : L2 μ) = (hspin 0).toLp _ from spinInSpan_val _]
    exact hh.symm
  obtain ⟨H, hHm, hHi, hHe⟩ := covariance_exists_torus_density hGhat.1
  have hlow : ∀ᵐ q : UnitAddTorus (Fin 4), c / 16 ≤ H q := by
    apply (covariance_ae_quotient_iff (measurableSet_le measurable_const hHm)).2
    filter_upwards [hHe, spectral_bound_below hlo (hinf.mono fun _ h => h.1) hIR] with p hp hb
    rwa [hp]
  have hWF := weighted_spin_gradient_fourier b (spinInSpan_dense hspin) J
    (gradient_of_spin hc hC hspin) H hHm hHi (div_pos hlo (by norm_num)) hlow
    (spin_gram_torus htrans hspin hGhat hHm hHe) W k hWP
  let L : Ell2 →L[ℝ] FourierL2 (Fin 4) :=
    ((latticeFourierIso (d := Fin 4)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
      complexSequenceMap
  have hL (v : Ell2) : L v = latticeFourierIso (complexSequence v) := by
    change latticeFourierIso (complexSequenceMap v) = _
    rw [complexSequenceMap_apply]
  have hLW : L (J W) = mFourierLp 2 (0 : Site) - s • (L k + L (N k)) := by
    rw [show W = b 0 - s • V from rfl, map_sub, map_smul, map_sub, map_smul,
      gradient_of_spin hc hC hspin 0, ← hJ, spinEnergyResponse_apply, map_add]
    rw [hL, complexSequence_single, latticeFourierIso_single]
  rw [← hL (J W), ← hL k, hLW] at hWF
  have ha' := ha (complexSequence k)
  rw [complexify_real, ← hL, ← hL] at ha'
  have hkF := laplaceKernel_fourier_on_zone hR hderiv
    (fun t ht => hkernel t ht.le) k hk
  rw [← hL] at hkF
  have hstep : ∀ᵐ q ∂(fourierHaar (Fin 4)),
      1 - (s : ℂ) * ((1 + a q) * L k q) = (H q : ℂ)⁻¹ * L k q := by
    filter_upwards [hWF, ha', coeFn_mFourierLp 2 (0 : Site),
      Lp.coeFn_sub (mFourierLp 2 (0 : Site)) (s • (L k + L (N k))),
      Lp.coeFn_smul s (L k + L (N k)), Lp.coeFn_add (L k) (L (N k))]
      with q hq hN hzero hsub hsmul hadd
    rw [hsub, Pi.sub_apply, hzero, mFourier_zero, ContinuousMap.one_apply, hsmul,
      Pi.smul_apply, Complex.real_smul, hadd, Pi.add_apply, hN] at hq
    simpa only [add_mul, one_mul] using hq
  filter_upwards [ae_from_momentum_quotient hstep, hkF, hHe, hinf] with p hp hpk hHp hInf
  rw [hpk, hHp, ← Complex.ofReal_inv, ← hInf.2] at hp
  exact symbol_algebra hR p (hreal p) (hnz p) hp

end Phi44.Proofs.MobLim
