module

public import Phi44.Proofs.P1.W2.SharedGaussian
public import Phi44.Defs.P1.LatticeOps
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Spectral kernels for the common-noise representation of the lattice
free field at paper lines 3397–3399. -/

public noncomputable section

open MeasureTheory WithLp
open scoped ENNReal ComplexConjugate RealInnerProductSpace

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "X" => Fin 4 → ℝ

/-- White-noise frequency space with its real Hilbert structure. -/
abbrev LatticeNoiseSpace := Lp ℂ 2 (volume : Measure E)

private def latticePhase (p : X) (x : Site) : ℂ :=
  Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))

private theorem norm_latticePhase (p : X) (x : Site) : ‖latticePhase p x‖ = 1 := by
  rw [latticePhase, ← mul_neg, ← Complex.ofReal_neg, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem continuous_latticePhase (x : Site) : Continuous (fun p => latticePhase p x) := by
  unfold latticePhase momentumDot
  fun_prop

private def latticeAmplitude (ν : ℝ) (p : X) : ℝ :=
  (Real.sqrt ν)⁻¹ * (Real.sqrt (latticeSymbol p))⁻¹

private theorem latticeAmplitude_sq {ν : ℝ} (hν : 0 < ν) (p : X) :
    latticeAmplitude ν p ^ 2 = ν⁻¹ * (latticeSymbol p)⁻¹ := by
  have hp : 0 ≤ latticeSymbol p := by
    unfold latticeSymbol
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _))
  rw [latticeAmplitude, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hν.le, Real.sq_sqrt hp]

private def unitKernel (ν : ℝ) (x : Site) : X → ℂ :=
  brillouinZone.indicator (fun p => latticeAmplitude ν p • latticePhase p x)

private theorem measurable_unitKernel (ν : ℝ) (x : Site) : Measurable (unitKernel ν x) := by
  apply Measurable.indicator _ isClosed_Icc.measurableSet
  have hm : Measurable (latticeAmplitude ν) := by unfold latticeAmplitude latticeSymbol; fun_prop
  exact hm.smul (continuous_latticePhase x).measurable

private theorem unitKernel_normSq {ν : ℝ} (hν : 0 < ν) (x : Site) (p : X) :
    ‖unitKernel ν x p‖ ^ 2 = brillouinZone.indicator (fun p => ν⁻¹ * (latticeSymbol p)⁻¹) p := by
  by_cases hp : p ∈ brillouinZone
  · rw [unitKernel, Set.indicator_of_mem hp, Set.indicator_of_mem hp, norm_smul,
      norm_latticePhase, mul_one, Real.norm_eq_abs, sq_abs, latticeAmplitude_sq hν]
  · rw [unitKernel, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, norm_zero]
    norm_num

private theorem unitKernel_memLp {ν : ℝ} (hν : 0 < ν)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) (x : Site) :
    MemLp (unitKernel ν x) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_unitKernel ν x).aestronglyMeasurable]
  simp_rw [unitKernel_normSq hν]
  exact (integrable_indicator_iff isClosed_Icc.measurableSet).mpr (hω.const_mul ν⁻¹)

/-- The normalized momentum in Mathlib's Fourier convention. -/
@[expose] def latticeMomentum (R : ℝ) (ξ : E) : X := ofLp (((2 * Real.pi) / R) • ξ)

/-- The spectral integrand for a single lattice coordinate. The reciprocal
square of the scale accounts for the frequency volume in four dimensions. -/
def latticeNoiseIntegrand (ν R : ℝ) (x : Site) (ξ : E) : ℂ :=
  (R⁻¹ ^ 2 : ℝ) • unitKernel ν x (latticeMomentum R ξ)

/-- The factor for the rescaled value at a single cell, in paper line 3397. -/
theorem rescaled_latticeNoiseIntegrand (ν : ℝ) {R : ℝ} (hR : 0 < R) (x : Site) (ξ : E) :
    R • latticeNoiseIntegrand ν R x ξ =
      (Real.sqrt ν)⁻¹ • brillouinZone.indicator (fun p =>
        (Real.sqrt (R ^ 2 * latticeSymbol p))⁻¹ •
          Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))) (latticeMomentum R ξ) := by
  let p := latticeMomentum R ξ
  by_cases hp : p ∈ brillouinZone
  · rw [latticeNoiseIntegrand, unitKernel, Set.indicator_of_mem hp, Set.indicator_of_mem hp,
      latticeAmplitude, latticePhase, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR.le]
    simp only [smul_smul, mul_inv]
    congr 1
    field_simp
  · rw [latticeNoiseIntegrand, unitKernel, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp,
      smul_zero, smul_zero, smul_zero]

private theorem memLp_latticeNoiseIntegrand {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) (x : Site) :
    MemLp (latticeNoiseIntegrand ν R x) 2 volume := by
  have hpi : (2 * Real.pi / R) ≠ 0 := by positivity
  have hmom : Measurable (latticeMomentum R) :=
    (PiLp.volume_preserving_ofLp (Fin 4)).measurable.comp
      (continuous_id.const_smul (2 * Real.pi / R)).measurable
  have hm : Measurable (latticeNoiseIntegrand ν R x) :=
    ((measurable_unitKernel ν x).comp hmom).const_smul (R⁻¹ ^ 2 : ℝ)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have hi := (memLp_two_iff_integrable_sq_norm (measurable_unitKernel ν x).aestronglyMeasurable).mp
    (unitKernel_memLp hν hω x)
  have he := (PiLp.volume_preserving_ofLp (Fin 4)).integrable_comp_of_integrable hi
  have hh := (he.comp_smul hpi).const_mul ((R⁻¹ ^ 2 : ℝ) ^ 2)
  refine hh.congr (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only [latticeNoiseIntegrand, latticeMomentum, Function.comp_apply]
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]

/-- The lattice noise kernel as an element of the common spectral space. -/
def latticeNoiseKernel {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) (x : Site) : LatticeNoiseSpace :=
  (memLp_latticeNoiseIntegrand hν hR hω x).toLp (latticeNoiseIntegrand ν R x)

theorem latticeNoiseKernel_ae {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) (x : Site) :
    ⇑(latticeNoiseKernel hν hR hω x) =ᵐ[volume] latticeNoiseIntegrand ν R x :=
  (memLp_latticeNoiseIntegrand hν hR hω x).coeFn_toLp

private theorem re_phase_product (p : X) (x y : Site) :
    (conj (latticePhase p x) * latticePhase p y).re = Real.cos (momentumDot p (x - y)) := by
  rw [latticePhase, latticePhase, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_add]
  have hdot : momentumDot p (x - y) = momentumDot p x - momentumDot p y := by
    simp only [momentumDot, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
  have he : -(-Complex.I * (momentumDot p x : ℂ)) + -(Complex.I * (momentumDot p y : ℂ)) =
      (momentumDot p (x - y) : ℂ) * Complex.I := by rw [hdot]; push_cast; ring
  rw [he, Complex.exp_ofReal_mul_I_re]

private theorem re_unitKernel_product {ν : ℝ} (hν : 0 < ν) (p : X) (x y : Site) :
    (conj (unitKernel ν x p) * unitKernel ν y p).re =
      brillouinZone.indicator (fun p => ν⁻¹ * (Real.cos (momentumDot p (x - y)) / latticeSymbol p)) p := by
  by_cases hz : p ∈ brillouinZone
  · simp only [unitKernel, Set.indicator_of_mem hz, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← pow_two,
      latticeAmplitude_sq hν, re_phase_product, div_eq_mul_inv]
    ring
  · simp only [unitKernel, Set.indicator_of_notMem hz, map_zero, mul_zero, Complex.zero_re]

private theorem momentum_integral {R : ℝ} (hR : 0 < R) (F : X → ℝ) :
    (∫ ξ, F (latticeMomentum R ξ)) = ((2 * Real.pi / R) ^ 4)⁻¹ * ∫ p, F p := by
  have hd : 0 ≤ 2 * Real.pi / R := by positivity
  change (∫ ξ : E, (F ∘ ofLp) ((2 * Real.pi / R) • ξ)) = _
  rw [Measure.integral_comp_smul_of_nonneg volume (F ∘ ofLp) _ (hR := hd), finrank_euclideanSpace_fin]
  change _ • (∫ ξ : E, F (ofLp ξ)) = _
  rw [smul_eq_mul, (PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
      (MeasurableEquiv.toLp 2 X).symm.measurableEmbedding F]

/-- Covariance computation for the scaled lattice spectral kernels in paper
line 3399, with the original lattice Green function. -/
theorem latticeNoiseKernel_inner {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (hω : IntegrableOn (fun p => (latticeSymbol p)⁻¹) brillouinZone) (x y : Site) :
    ⟪latticeNoiseKernel hν hR hω x, latticeNoiseKernel hν hR hω y⟫ =
      ν⁻¹ * latticeGreen (x - y) := by
  rw [L2.inner_def]
  let F (p : X) :=
    brillouinZone.indicator (fun p => ν⁻¹ * (Real.cos (momentumDot p (x - y)) / latticeSymbol p)) p
  have he : (∫ ξ, ⟪latticeNoiseKernel hν hR hω x ξ, latticeNoiseKernel hν hR hω y ξ⟫) =
      ∫ ξ, (R⁻¹ ^ 4) * F (latticeMomentum R ξ) := by
    apply integral_congr_ae
    filter_upwards [latticeNoiseKernel_ae hν hR hω x, latticeNoiseKernel_ae hν hR hω y] with ξ hx hy
    rw [hx, hy, latticeNoiseIntegrand, latticeNoiseIntegrand, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_eq_re_inner, RCLike.inner_apply']
    change R⁻¹ ^ 2 * (R⁻¹ ^ 2 * (conj (unitKernel ν x (latticeMomentum R ξ)) *
      unitKernel ν y (latticeMomentum R ξ)).re) = _
    rw [re_unitKernel_product hν]
    ring
  have hmZ : MeasurableSet brillouinZone := isClosed_Icc.measurableSet
  have hF : (∫ p, F p) = ν⁻¹ * ∫ p in brillouinZone,
      Real.cos (momentumDot p (x - y)) / latticeSymbol p := by
    exact (integral_indicator (f := fun p : X =>
      ν⁻¹ * (Real.cos (momentumDot p (x - y)) / latticeSymbol p)) hmZ).trans (integral_const_mul _ _)
  rw [he, integral_const_mul, momentum_integral hR F, hF, latticeGreen]
  field_simp

end Phi44.Proofs.W2
