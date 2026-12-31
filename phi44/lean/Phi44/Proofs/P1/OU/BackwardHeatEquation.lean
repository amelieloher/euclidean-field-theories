module

public import Phi44.Proofs.P1.OU.BackwardHeatSchwartz
import Phi44.Proofs.P1.OU.SchwartzWeakDerivative
import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The scalar heat equation for the Schwartz orbit

The angular Fourier multiplier differentiates to the Laplacian
symbol. Scalar distribution testing commutes with this differentiation
by the Schwartz Riemann-sum argument.
-/

open Filter Topology
open scoped FourierTransform Laplacian ContDiff

namespace Phi44.Proofs

private theorem ou_schwartz_postcomp_laplacian (f : SchwartzMap Space ℂ) :
    (Δ f).postcompCLM Complex.reCLM = Δ (f.postcompCLM Complex.reCLM) := by
  ext x
  simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.laplacian_apply]
  let b := stdOrthonormalBasis ℝ Space
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change Complex.reCLM (iteratedFDeriv ℝ 2 f x ![b i, b i]) =
    iteratedFDeriv ℝ 2 (Complex.reCLM ∘ (f : Space → ℂ)) x ![b i, b i]
  rw [Complex.reCLM.iteratedFDeriv_comp_left ((f.smooth ⊤).contDiffAt) (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)]
  rfl

/-- After applying any real tempered distribution, the angular
exponential realizes the classical heat equation on a Schwartz orbit. -/
public theorem ou_heat_schwartz_scalar_equation (h : SchwartzTestFn) (v : ℝ → SchwartzTestFn)
    (hv : Continuous v) (hvF : ∀ u q,
      ouAngularFourier (v u) q = (Real.exp (-u * euclidNorm q ^ 2) : ℂ) * ouAngularFourier h q)
    (D : RealDistribution) (t : ℝ) :
    HasDerivAt (fun u => D (v u)) (D (Δ (v t))) t := by
  let W := fun u => (𝓕 ((v u).postcompCLM Complex.ofRealCLM) : SchwartzMap Space ℂ)
  let H : SchwartzMap Space ℂ := 𝓕 (h.postcompCLM Complex.ofRealCLM)
  let k := fun p : Space => ‖p‖ ^ 2
  let α := -(2 * Real.pi) ^ 2
  let F : SchwartzMap Space ℂ →L[ℝ] SchwartzMap Space ℂ :=
    FourierTransform.fourierInvCLM ℝ (SchwartzMap Space ℂ)
  let Re : SchwartzMap Space ℂ →L[ℝ] SchwartzTestFn := SchwartzMap.postcompCLM Complex.reCLM
  let L := D.comp (Re.comp F)
  have hk : k.HasTemperateGrowth := by dsimp [k]; fun_prop
  let W' := fun u => α • SchwartzMap.smulLeftCLM ℂ k (W u)
  have hW : Continuous W := (FourierTransform.fourierCLM ℝ (SchwartzMap Space ℂ)).continuous.comp
    ((SchwartzMap.postcompCLM Complex.ofRealCLM).continuous.comp hv)
  have hW' : Continuous W' := ((SchwartzMap.smulLeftCLM ℂ k).continuous.comp hW).const_smul α
  have he (u : ℝ) (p : Space) : W u p = (Real.exp (α * k p * u) : ℂ) * H p := by
    let q : Fin 4 → ℝ := (2 * Real.pi) • WithLp.ofLp p
    have hq : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 q : Space) = p := by
      change (2 * Real.pi)⁻¹ • ((2 * Real.pi) • p) = p
      rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    have hn' : ‖(WithLp.toLp 2 (WithLp.ofLp p) : Space)‖ = euclidNorm (WithLp.ofLp p) := by
      rw [EuclideanSpace.norm_eq]
      simp only [euclidNorm, Real.norm_eq_abs, sq_abs]
    have hn : euclidNorm q = (2 * Real.pi) * ‖p‖ := by
      rw [covariance_euclidNorm_smul, abs_of_pos Real.two_pi_pos, ← hn', WithLp.toLp_ofLp]
    have hφ := hvF u q
    simp only [ouAngularFourier, hq, hn, mul_pow] at hφ
    rw [show α * k p * u = -u * ((2 * Real.pi) ^ 2 * ‖p‖ ^ 2) by dsimp [α, k]; ring]
    simpa only [W, H, mul_pow] using hφ
  have hd (u : ℝ) (p : Space) : HasDerivAt (fun s => W s p) (W' u p) u := by
    have h := ((((hasDerivAt_id u).const_mul (α * k p)).exp).ofReal_comp).mul_const (H p)
    have hEq : (fun s => W s p) = fun s => (Real.exp (α * k p * s) : ℂ) * H p :=
      funext fun s => he s p
    rw [hEq]
    convert h using 1
    · rfl
    · change α • (SchwartzMap.smulLeftCLM ℂ k (W u)) p = _
      rw [SchwartzMap.smulLeftCLM_apply_apply hk, he]
      simp only [Complex.real_smul, Complex.ofReal_mul, id_eq, mul_one]
      ring
  have h := ou_schwartz_test_derivative W W' hW' hd L t
  have hRec (u : ℝ) : Re (F (W u)) = v u := by
    change (𝓕⁻ (W u)).postcompCLM Complex.reCLM = v u
    unfold W
    rw [FourierTransform.fourierInv_fourier_eq]
    ext x
    rfl
  have hLap : F (W' t) = Δ ((v t).postcompCLM Complex.ofRealCLM) := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply]
    change F (α • _) = α • F _
    rw [map_smul]
  have hVal : L (W' t) = D (Δ (v t)) := by
    change D (Re (F (W' t))) = _
    rw [hLap, show ∀ z, Re (Δ z) = Δ (Re z) from ou_schwartz_postcomp_laplacian]
    have he : Re ((v t).postcompCLM Complex.ofRealCLM) = v t := by ext x; rfl
    rw [he]
  have hFun : (fun u => L (W u)) = fun u => D (v u) := funext fun u => by
    change D (Re (F (W u))) = _
    rw [hRec]
  rwa [hFun, hVal] at h

end Phi44.Proofs
