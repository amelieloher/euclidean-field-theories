module

public import Phi44.Proofs.P1.MobLim.ComplexSequence
public import Phi44.Statements.S1314.Kernel
public import Phi44.Proofs.S1011.Cov.SpinLimit
public import Phi44.Proofs.P1.MobLim.FourierMeasure
import Phi44.Proofs.P1.Couple.SpectralQuotient
import Phi44.Proofs.P1.MobLim.KernelLaplace

/-!
# Fourier transform of the Laplace coefficients

An absolutely summable sequence gives a continuous Fourier series on the
momentum torus. The sign of the series is immaterial for the even kernel
of (e.AR), paper line 219.
-/

open Filter MeasureTheory UnitAddTorus Complex Set
open scoped ENNReal

namespace Phi44.Proofs.MobLim

private abbrev MomentumTorus := UnitAddTorus (Fin 4)

private theorem character_norm (x : Site) (p : MomentumTorus) : ‖mFourier x p‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

/-- Pull back an almost-everywhere Haar statement to Brillouin momenta. -/
public theorem ae_from_momentum_quotient {P : UnitAddTorus (Fin 4) → Prop}
    (h : ∀ᵐ p ∂fourierHaar (Fin 4), P p) :
    ∀ᵐ p ∂volume.restrict brillouinZone, P (covariance_momentumQuotient p) := by
  have hm : Measurable covariance_momentumQuotient :=
    Measurable.of_eval fun i => AddCircle.measurable_mk'.comp ((measurable_pi_apply i).div_const _)
  have he : Measure.QuasiMeasurePreserving covariance_momentumQuotient
      (volume.restrict brillouinZone) volume := by
    refine ⟨hm, ?_⟩
    rw [covariance_brillouin_quotient_map]
    exact Measure.absolutelyContinuous_of_le_smul le_rfl
  rw [fourierHaar_eq_volume] at h
  exact he.tendsto_ae.eventually h

/-- The absolutely convergent character series agrees with the lattice
Fourier transform of an absolutely summable sequence. -/
public theorem latticeFourier_ae_series (k : ComplexEll2) (hk : Summable fun x => ‖k x‖) :
    latticeFourierIso k =ᵐ[(fourierHaar (Fin 4))]
      fun p => ∑' x : Site, k x * mFourier x p := by
  let f (x : Site) : C(MomentumTorus, ℂ) := k x • mFourier x
  have hf : Summable f := by
    apply hk.of_norm_bounded
    intro x
    rw [show f x = k x • mFourier x from rfl, norm_smul]
    have hn : ‖mFourier x‖ ≤ 1 := (ContinuousMap.norm_le _ (by norm_num)).2
      (fun p => (character_norm x p).le)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (norm_nonneg (k x))
  let : IsFiniteMeasure (fourierHaar (Fin 4)) := by rw [fourierHaar_eq_volume]; infer_instance
  let T := ContinuousMap.toLp (E := ℂ) 2 (fourierHaar (Fin 4)) ℂ
  have hT : T (∑' x, f x) = latticeFourierIso k := by
    have hh := hf.hasSum.mapL T
    have hl := (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) k).mapL
      (latticeFourierIso (d := Fin 4)).toContinuousLinearEquiv.toContinuousLinearMap
    have he (x : Site) : T (f x) = latticeFourierIso (lp.single 2 x (k x)) := by
      rw [show f x = k x • mFourier x from rfl, map_smul,
        show lp.single 2 x (k x) = k x • (lp.single 2 x 1 : ComplexEll2) by
          rw [← lp.single_smul, smul_eq_mul, mul_one],
        map_smul, latticeFourierIso_single]
    simp_rw [he] at hh
    exact hh.unique hl
  rw [← hT]
  refine (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (fourierHaar (Fin 4)) (∑' x, f x)).trans ?_
  refine Eventually.of_forall fun p => ?_
  have hh := hf.hasSum.mapL (ContinuousMap.evalCLM ℂ p)
  exact hh.tsum_eq.symm

/-- The Fourier transform of the real vector of Laplace coefficients is the
inverse dynamical symbol on the Brillouin zone. -/
public theorem laplaceKernel_fourier_on_zone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {φ : ℝ → Ω → Field} {R : ℝ} (hR : 0 < R)
    (hd : ∀ t ≥ 0, ∀ x : Site, HasDerivWithinAt (fun r => dynCorrelation φ P r x)
      (-dynKernel φ P t x) (Ici 0) t)
    (hk : ∀ t > 0, (∀ x, 0 ≤ dynKernel φ P t x ∧ dynKernel φ P t x = dynKernel φ P t (-x)) ∧
      Summable (dynKernel φ P t) ∧ ∑' x, dynKernel φ P t x ≤ 1)
    (k : Ell2) (hcoeff : ∀ x : Site, k x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(R ^ 2)⁻¹ * t) * dynKernel φ P t x) :
    ∀ᵐ p ∂volume.restrict brillouinZone, latticeFourierIso (complexSequence k)
      (covariance_momentumQuotient p) = dynSymbolInv φ P R p := by
  have he (x : Site) : k x = ∫ t in Ioi (0 : ℝ), Real.exp (-t / R ^ 2) * dynKernel φ P t x := by
    rw [hcoeff]
    simp only [div_eq_mul_inv, mul_comm, neg_mul, mul_neg]
  have hseries p := dynSymbolInv_eq_tsum_laplaceKernel hR hd
    (fun t ht => ⟨fun x => (hk t ht).1 x |>.1, (hk t ht).2⟩) p
  have hsum : Summable fun x : Site => k x := by simpa only [← he] using (hseries 0).2.1
  have hpos (x : Site) : 0 ≤ k x := by
    rw [he]
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (Real.exp_pos _).le ((hk t ht).1 x).1
  have hsym (x : Site) : k (-x) = k x := by
    rw [he, he]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact congrArg (Real.exp (-t / R ^ 2) * ·) (((hk t ht).1 x).2.symm)
  have hnorm : Summable fun x => ‖complexSequence k x‖ := by
    have hnorm_eq (x : Site) : ‖complexSequence k x‖ = k x := by
      rw [complexSequence_apply, Complex.norm_real, Real.norm_of_nonneg (hpos x)]
    simpa only [hnorm_eq] using hsum
  filter_upwards [ae_from_momentum_quotient (latticeFourier_ae_series _ hnorm)] with p hp
  rw [hp, (hseries p).2.2]
  simp_rw [complexSequence_apply, ← he]
  rw [← (Equiv.neg Site).tsum_eq (fun x : Site => (k x : ℂ) *
    mFourier x (covariance_momentumQuotient p))]
  congr 1
  funext x
  change (k (-x) : ℂ) * mFourier (-x) (covariance_momentumQuotient p) = _
  rw [hsym, coupling_fourier_quotient]
  simp only [momentumDot, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
    Complex.ofReal_neg, mul_comm]

end Phi44.Proofs.MobLim
