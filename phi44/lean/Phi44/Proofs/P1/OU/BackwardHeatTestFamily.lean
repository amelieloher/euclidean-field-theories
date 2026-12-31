module

public import Phi44.Proofs.P1.OU.BackwardHeatSchwartz
public import Phi44.Proofs.P1.OU.SampledBracket
import Phi44.Proofs.S1011.Cov.MomentumGeometry

/-!
# Backward heat pieces as actual sampled tests

Each polynomial on the torus momentum grid comes from a continuous
real Schwartz orbit on the corresponding time slab of paper line 4991.
-/

open Filter Topology
open scoped FourierTransform

namespace Phi44.Proofs

private noncomputable def ouAngularFourierEval (q : Fin 4 → ℝ) :
    SchwartzTestFn →ₗ[ℝ] ℂ where
  toFun := fun h => ouAngularFourier h q
  map_add' h f := by
    unfold ouAngularFourier
    rw [map_add, FourierTransform.fourier_add]
    rfl
  map_smul' r h := by
    let T := (FourierTransform.fourierCLM ℝ (SchwartzMap Space ℂ)).comp
      (SchwartzMap.postcompCLM Complex.ofRealCLM)
    let p : Space := (2 * Real.pi)⁻¹ • WithLp.toLp 2 q
    change (T (r • h)) p = r • (T h) p
    rw [T.map_smul]
    rfl

/-- The selected backward heat profile consists of actual Schwartz
tests, supported in the same Fourier band as the observations. -/
public theorem ou_backward_heat_piece_tests (t : ℕ → ℝ) (K : ℕ) (κ B : ℝ)
    (f : ℕ → SchwartzTestFn)
    (hSupport : ∀ j q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ≤ B) :
    ∃ v : ℕ → ℝ → SchwartzTestFn, (∀ k, Continuous (v k)) ∧ ∀ k s q,
      ouAngularFourier (v k s) q =
        ouHeatPiece t K (κ * euclidNorm q ^ 2) (fun j => ouAngularFourier (f j) q) k s := by
  choose v hv hV using fun j => ou_heat_schwartz_continuous_orbit (f j) B (hSupport j)
  let w (k : ℕ) (s : ℝ) := ∑ j ∈ (Finset.range K).filter (fun j => k ≤ j),
    v j (κ * (t (j + 1) - s))
  refine ⟨w, fun k => ?_, fun k s q => ?_⟩
  · exact continuous_finsetSum _ fun j _ => (hv j).comp
      ((continuous_const.sub continuous_id).const_mul κ)
  · change ouAngularFourierEval q (w k s) = _
    rw [show w k s = _ from rfl, map_sum]
    dsimp only [ouHeatPiece, ouAngularFourierEval, LinearMap.coe_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ouAngularFourier (v j (κ * (t (j + 1) - s))) q = _
    rw [hV, Complex.real_smul]
    congr 2
    ring_nf

/-- Sampling the backward heat Schwartz test multiplies the sampled
observation coefficients by exactly the heat factors on the grid. -/
public theorem ou_sampled_heat_piece_coeff (t : ℕ → ℝ) (K : ℕ) (κ : ℝ)
    (f : ℕ → SchwartzTestFn) (v : ℕ → ℝ → SchwartzTestFn)
    (hv : ∀ k s q, ouAngularFourier (v k s) q =
      ouHeatPiece t K (κ * euclidNorm q ^ 2) (fun j => ouAngularFourier (f j) q) k s)
    {R : ℝ} (hR : 0 < R) {L : ℕ} [NeZero L] (k : ℕ) (s : ℝ) (i : TorusSite L) :
    ouSampledCoeff (v k s) R i =
      ouHeatPiece t K (κ * (R * euclidNorm (torusMomentumBZ i)) ^ 2)
        (fun j => ouSampledCoeff (f j) R i) k s := by
  unfold ouSampledCoeff
  rw [hv, covariance_euclidNorm_smul, abs_of_pos hR]
  simp only [ouHeatPiece, Finset.mul_sum, Complex.real_smul]
  exact Finset.sum_congr rfl fun j _ => by ring

end Phi44.Proofs
