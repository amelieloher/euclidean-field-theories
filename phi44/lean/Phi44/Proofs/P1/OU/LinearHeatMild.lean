module

public import Phi44.Proofs.P1.OU.LinearMildOrbit
public import Phi44.Proofs.P1.OU.BackwardHeatSchwartz
import Phi44.Proofs.P1.OU.BackwardHeatEquation
import Phi44.Proofs.P1.OU.WhiteNoiseSteps
import Phi44.Proofs.P1.OU.MovingNoiseLimit

/-!
# Mild formula for annular tests in the linear dynamics

The time-reversed heat orbit solves the backward equation when tested
against every tempered distribution. The weak continuum equation then
gives the mild formula for each tested time and finite sums of them.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped FourierTransform Laplacian

namespace Phi44.Proofs

private theorem ou_angular_fourier_injective : Function.Injective ouAngularFourier := by
  intro f h he
  have hh : (𝓕 (f.postcompCLM Complex.ofRealCLM) : SchwartzMap Space ℂ) =
      𝓕 (h.postcompCLM Complex.ofRealCLM) := by
    ext x
    let q : Fin 4 → ℝ := (2 * Real.pi) • WithLp.ofLp x
    have hx : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 q : Space) = x := by
      change (2 * Real.pi)⁻¹ • ((2 * Real.pi) • x) = x
      rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    have hq := congrFun he q
    simpa only [ouAngularFourier, hx] using hq
  have hi := congrArg (𝓕⁻ : SchwartzMap Space ℂ → SchwartzMap Space ℂ) hh
  simp only [FourierTransform.fourierInv_fourier_eq] at hi
  ext x
  exact Complex.ofReal_injective (congrArg (fun z : SchwartzMap Space ℂ => z x) hi)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : (ℝ × Space → ℝ) → Ω → ℝ} {D : ℝ → Ω → RealDistribution} {η ν : ℝ}

/-- The mild formula along the real heat orbit of an annular test. -/
public theorem ou_linear_heat_mild (h : IsLinearSolution η ν ξ D P)
    {b : ℝ} (hb : 0 ≤ b) (f : SchwartzTestFn) (v : ℝ → SchwartzTestFn)
    (hv : Continuous v) (hvF : ∀ u q,
      ouAngularFourier (v u) q = (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * ouAngularFourier f q) :
    ∀ᵐ ω ∂P, D b ω f = D 0 ω (v ((η * ν) * b)) +
      √(2 * η) * ξ (ouMovingNoise 0 b (fun s => v ((η * ν) * (b - s)))) ω := by
  let w := fun s => v ((η * ν) * (b - s))
  have hw : Continuous w := hv.comp ((continuous_const.sub continuous_id).const_mul (η * ν))
  have hDeriv (F : RealDistribution) (s : ℝ) :
      HasDerivAt (fun z => F (w z)) (-F ((η * ν) • Δ (w s))) s := by
    have he := ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul (η * ν)
    have hh := (ou_heat_schwartz_scalar_equation f v hv hvF F ((η * ν) * (b - s))).comp s he
    convert hh using 1
    · rfl
    · simp only [w, map_smul, smul_eq_mul, zero_sub, mul_neg, mul_one]
      ring
  have hvzero : v 0 = f := by
    apply ou_angular_fourier_injective
    funext q
    simpa using hvF 0 q
  filter_upwards [ou_linear_mild_backward_orbit h le_rfl hb w hw.continuousOn (fun F s _ => hDeriv F s)]
    with ω hω
  simpa only [w, sub_self, mul_zero, sub_zero, hvzero] using hω

/-- A finite collection of tested times has a common mild formula with
one initial-field test and one deterministic noise test. -/
public theorem ou_linear_heat_mild_sum (h : IsLinearSolution η ν ξ D P)
    {ι : Type*} (J : Finset ι) (t : ι → ℝ) (f : ι → SchwartzTestFn)
    (v : ι → ℝ → SchwartzTestFn) (ht : ∀ j ∈ J, 0 ≤ t j)
    (hv : ∀ j ∈ J, Continuous (v j))
    (hvF : ∀ j ∈ J, ∀ u q,
      ouAngularFourier (v j u) q = (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * ouAngularFourier (f j) q) :
    let a := ∑ j ∈ J, v j ((η * ν) * t j)
    let w := fun j => ouMovingNoise 0 (t j) (fun s => v j ((η * ν) * (t j - s)))
    MemLp (∑ j ∈ J, w j) 2 continuumNoiseIntensity ∧
    ∀ᵐ ω ∂P, (∑ j ∈ J, D (t j) ω (f j)) = D 0 ω a + √(2 * η) * ξ (∑ j ∈ J, w j) ω := by
  intro a w
  classical
  have hW (j : ι) (hj : j ∈ J) : MemLp (w j) 2 continuumNoiseIntensity :=
    ou_moving_noise_memLp (((hv j hj).comp ((continuous_const.sub continuous_id).const_mul _)).continuousOn)
  refine ⟨memLp_finsetSum' J hW, ?_⟩
  have hmild : ∀ᵐ ω ∂P, ∀ j ∈ J, D (t j) ω (f j) =
      D 0 ω (v j ((η * ν) * t j)) + √(2 * η) * ξ (w j) ω :=
    (eventually_all_finset J).mpr fun j hj => ou_linear_heat_mild h (ht j hj) (f j) (v j) (hv j hj) (hvF j hj)
  filter_upwards [hmild, ou_white_noise_finset_sum h.noise J w hW] with ω hω hξ
  dsimp only [a]
  rw [hξ, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj => hω j hj

end Phi44.Proofs
