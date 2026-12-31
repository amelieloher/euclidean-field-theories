module

public import SigmaModel.Proofs.Bg.Oper.Spectrum.ScalarMeasure
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.Holder

/-!
# Scalar spectral measures and the cyclic isometry

`SpectrumResolventMeasure` at L219–L226. The continuous calculus at a vector
extends isometrically from its scalar (L^2) space. Injectivity of the
resolvent rules out an atom at zero.
-/

public section

noncomputable section

namespace SigmaModel.Bg.Spectrum

open MeasureTheory RCLike
open scoped InnerProductSpace ENNReal

local notation "I" => ResolventInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem lp_norm_sq {μ : Measure I} (v : Lp ℂ 2 μ) {a : I → ℂ} (ha : v =ᵐ[μ] a) :
    ‖v‖ ^ 2 = ∫ x, ‖a x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  calc
    _ = ⟪v, v⟫_ℂ := by
      exact (Complex.ofReal_pow ..).trans (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
    _ = _ := by
      rw [L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae (ha.mono fun x hx => ?_)
      change ⟪v x, v x⟫_ℂ = _
      rw [hx]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a x)).trans (Complex.ofReal_pow ..).symm

private theorem continuousCalc_norm_sq (S : CompactSpectrum E) (g : C(I, ℂ)) (f : E) :
    ‖S.continuousCalc g f‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂S.measure f := by
  let h : C(I, ℝ) := ⟨fun x => ‖g x‖ ^ 2, g.continuous.norm.pow _⟩
  have hh : star g * g =
      ⟨fun x => (h x : ℂ), Complex.continuous_ofReal.comp h.continuous⟩ := by
    ext x
    change star (g x) * g x = ((‖g x‖ ^ 2 : ℝ) : ℂ)
    rw [mul_comm]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (g x)).trans (Complex.ofReal_pow ..).symm
  have he : (S.continuousCalc g).adjoint * S.continuousCalc g =
      realContinuousCalc S.positive S.contraction h := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← map_mul, hh]
    exact complexContinuousCalc_ofReal S.positive S.contraction h
  calc
    _ = re ⟪S.continuousCalc g f, S.continuousCalc g f⟫_ℂ := (inner_self_eq_norm_sq _).symm
    _ = re ⟪f, realContinuousCalc S.positive S.contraction h f⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← mul_apply_eq_comp, he]
    _ = _ := (S.integral_real f h).symm

private def atVector (S : CompactSpectrum E) (f : E) : C(I, ℂ) →ₗ[ℂ] E where
  toFun g := S.continuousCalc g f
  map_add' g h := by simp
  map_smul' c g := by simp

private theorem atVector_norm (S : CompactSpectrum E) (f : E) (g : C(I, ℂ)) :
    ‖atVector S f g‖ = ‖ContinuousMap.toLp 2 (S.measure f) ℂ g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (continuousCalc_norm_sq S g f).trans
    (lp_norm_sq _ (ContinuousMap.coeFn_toLp _ g)).symm

/-- The isometric extension of continuous spectral vectors to scalar (L^2). -/
def CompactSpectrum.vectorIsometry (S : CompactSpectrum E) (f : E) :
    Lp ℂ 2 (S.measure f) →ₗᵢ[ℂ] E :=
  (atVector S f).extendOfIsometry
    (e := (ContinuousMap.toLp 2 (S.measure f) ℂ).toLinearMap)
    (ContinuousMap.toLp_denseRange ℂ _ ℂ (by simp)) (atVector_norm S f)

theorem CompactSpectrum.vectorIsometry_continuousCalc (S : CompactSpectrum E) (f : E)
    (g : C(I, ℂ)) :
    S.vectorIsometry f (ContinuousMap.toLp 2 (S.measure f) ℂ g) = S.continuousCalc g f :=
  LinearMap.extendOfIsometry_eq _ _ _ g

/-- Multiplication of scalar (L^2) by an essentially bounded function. -/
def lpMultiply {μ : Measure I} (m : Lp ℂ ∞ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let M : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun g => m • g
      map_add' := Lp.add_smul m
      map_smul' := fun c g => (Lp.smul_comm c m g).symm }
  M.mkContinuous ‖m‖ (Lp.norm_smul_le m)

theorem lpMultiply_ae {μ : Measure I} (m : Lp ℂ ∞ μ) (g : Lp ℂ 2 μ) :
    lpMultiply m g =ᵐ[μ] fun x => m x * g x :=
  Lp.coeFn_lpSMul m g

private theorem intertwines_coordinate (S : CompactSpectrum E) (f : E)
    (g : Lp ℂ 2 (S.measure f)) :
    S.resolvent (S.vectorIsometry f g) =
      S.vectorIsometry f
        (lpMultiply (ContinuousMap.toLp ∞ (S.measure f) ℂ intervalCoordinate) g) := by
  refine (ContinuousMap.toLp_denseRange ℂ (S.measure f) ℂ (p := 2) (by simp)).induction
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) g
  rintro _ ⟨k, rfl⟩
  have he : lpMultiply (ContinuousMap.toLp ∞ (S.measure f) ℂ intervalCoordinate)
        (ContinuousMap.toLp 2 (S.measure f) ℂ k) =
      ContinuousMap.toLp 2 (S.measure f) ℂ (intervalCoordinate * k) := by
    apply Lp.ext
    filter_upwards [lpMultiply_ae (ContinuousMap.toLp ∞ (S.measure f) ℂ intervalCoordinate)
      (ContinuousMap.toLp 2 (S.measure f) ℂ k), ContinuousMap.coeFn_toLp (S.measure f)
      (p := ∞) (𝕜 := ℂ) intervalCoordinate,
      ContinuousMap.coeFn_toLp (S.measure f) (p := 2) (𝕜 := ℂ) k,
      ContinuousMap.coeFn_toLp (S.measure f) (p := 2) (𝕜 := ℂ) (intervalCoordinate * k)] with
      x ha hb hc hd
    rw [ha, hb, hc, hd]
    rfl
  rw [he, S.vectorIsometry_continuousCalc, S.vectorIsometry_continuousCalc,
    map_mul, S.continuousCalc_coordinate, mul_apply_eq_comp]

theorem CompactSpectrum.measure_zero_atom (S : CompactSpectrum E)
    (hinj : Function.Injective S.resolvent) (f : E) : S.measure f {intervalZero} = 0 := by
  let μ := S.measure f
  let z : Set I := {intervalZero}
  have hz : MeasurableSet z := measurableSet_singleton _
  let g : Lp ℂ 2 μ := indicatorConstLp 2 hz (measure_ne_top μ z) 1
  let m : Lp ℂ ∞ μ := ContinuousMap.toLp ∞ μ ℂ intervalCoordinate
  have hmul : lpMultiply m g = 0 := by
    apply Lp.ext
    filter_upwards [lpMultiply_ae m g,
      ContinuousMap.coeFn_toLp μ (p := ∞) (𝕜 := ℂ) intervalCoordinate,
      indicatorConstLp_coeFn (p := 2) (c := (1 : ℂ)) (hs := hz)
        (hμs := measure_ne_top μ z), Lp.coeFn_zero ℂ 2 μ] with x ha hb hc hd
    change m x = intervalCoordinate x at hb
    change g x = z.indicator (fun _ => (1 : ℂ)) x at hc
    rw [ha, hb, hc, hd, Pi.zero_apply]
    by_cases hx : x ∈ z
    · have : x = intervalZero := hx
      subst x
      exact zero_mul _
    · rw [Set.indicator_of_notMem hx, mul_zero]
  have hg : g = 0 := by
    apply (S.vectorIsometry f).injective
    apply hinj
    rw [intertwines_coordinate, show lpMultiply m g = 0 from hmul, map_zero, map_zero]
  have hn := norm_indicatorConstLp (p := 2) (μ := μ) (c := (1 : ℂ)) (hs := hz)
    (hμs := measure_ne_top μ z) (by simp) (by simp)
  change ‖g‖ = _ at hn
  rw [hg, norm_zero, norm_one, one_mul] at hn
  by_contra hne
  exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hne (measure_ne_top μ z)) _).ne' hn.symm

end SigmaModel.Bg.Spectrum

namespace SigmaModel.Bg

open Spectrum

/-- The scalar spectral measure of an injective positive contraction (L219–L226). -/
theorem SpectrumResolventMeasure.proof : SpectrumResolventMeasure.Stmt := by
  intro E _ _ _ R hR hn hinj f
  let S := CompactSpectrum.ofResolvent hR hn
  refine ⟨S.measure f, ⟨S.mass f, S.measure_zero_atom hinj f, ?_⟩, fun _ h => S.unique_measure f h⟩
  intro h hh
  have he := S.integral_real f ⟨fun x => h x.val, hh.domRestrict⟩
  rwa [realContinuousCalc_eq_cfc _ _ h hh] at he

end SigmaModel.Bg

