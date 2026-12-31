module

public import SigmaModel.Proofs.Euclid.Pair.LinearEstimate
public import SigmaModel.Proofs.Euclid.Flow.Gradient
public import SigmaModel.Proofs.Euclid.Propagator.Exists
public import SigmaModel.Proofs.Euclid.Inverse.Conjugation
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
# Pathwise distance between synchronous flows
P2:L2570–2573. The mean Hessian retains the weighted coercivity.
-/

public section

open Finset MeasureTheory
open scoped Matrix

namespace SigmaModel.EuclidPair

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {W V : EuclidCoords ι d → ℝ} {γ : ℝ}

/-- Hessian averaged along the straight segment. -/
def meanHessian (W : EuclidCoords ι d → ℝ) (z u : EuclidCoords ι d)
    (c e : EuclidCoord ι d) : ℝ :=
  ∫ s in (0 : ℝ)..1, euclidHess W (z + s • (u-z)) c e

theorem meanHessian_continuous (hW : EuclidPotential W γ)
    {z u : ℝ → EuclidCoords ι d} (hz : Continuous z) (hu : Continuous u)
    (c e : EuclidCoord ι d) :
    Continuous (fun t => meanHessian W (z t) (u t) c e) := by
  unfold meanHessian
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (hW.continuous_hess c e).comp
    ((hz.comp continuous_fst).add
      (continuous_snd.smul ((hu.sub hz).comp continuous_fst)))

theorem meanHessian_bounded (hW : EuclidPotential W γ) :
    ∃ K ≥ 0, ∀ z u c e, |meanHessian W z u c e| ≤ K := by
  obtain ⟨K,hK⟩ := hW.2.2.2
  refine ⟨max K 0, le_max_right _ _, fun z u c e => ?_⟩
  unfold meanHessian
  rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := max K 0)
    (fun s _ => (hK _ c e).trans (le_max_left _ _))).trans_eq (by simp)

theorem meanHessian_gradient (hW : EuclidPotential W γ)
    (z u : EuclidCoords ι d) (c : EuclidCoord ι d) :
    euclidGrad W u c - euclidGrad W z c =
      ∑ e, meanHessian W z u c e * (u-z) e := by
  let L : ℝ → EuclidCoords ι d := fun s => z + s • (u-z)
  have hD (s : ℝ) : HasDerivAt (fun s => euclidGrad W (L s) c)
      (∑ e, euclidHess W (L s) c e * (u-z) e) s := by
    have hl : HasDerivAt L (u-z) s := by
      simpa [L] using ((hasDerivAt_id s).smul_const (u-z)).const_add z
    rw [← EuclidFlowTools.fderiv_grad_coord]
    exact ((contDiff_pi.mp (EuclidFlowTools.contDiff_grad hW.2.1) c).differentiable
      (by simp) _).hasFDerivAt.comp_hasDerivAt s hl
  have hcont (e : EuclidCoord ι d) : Continuous (fun s => euclidHess W (L s) c e *
      (u-z) e) := ((hW.continuous_hess c e).comp (by fun_prop : Continuous L)).mul
        continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hD s) ((continuous_finsetSum _ fun e _ => hcont e).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_finsetSum (fun e _ => (hcont e).intervalIntegrable 0 1)] at hi
  simp only [intervalIntegral.integral_mul_const] at hi
  simpa [meanHessian, L] using hi.symm

variable [PseudoMetricSpace ι]

theorem meanHessian_conjugation {a M : ℝ} {B : ι → ι → ℝ}
    (hW : EuclidPotential W γ) (hB : EuclidRange W B a M)
    (w : ι → ℝ) (hw : ∀ x y, |w x - w y| ≤ euclidRate γ a M * dist x y)
    (z u v : EuclidCoords ι d) :
    γ / 2 * (∑ c, v c ^ 2) ≤
      ∑ c, ∑ e, Real.exp (w c.1 - w e.1) * v c * meanHessian W z u c e * v e := by
  let L : ℝ → EuclidCoords ι d := fun s => z + s • (u-z)
  let F (c e : EuclidCoord ι d) (s : ℝ) :=
    Real.exp (w c.1 - w e.1) * v c * euclidHess W (L s) c e * v e
  have hF (c e : EuclidCoord ι d) : Continuous (F c e) :=
    (continuous_const.mul ((hW.continuous_hess c e).comp
      (by fun_prop : Continuous L))).mul continuous_const
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (continuous_const.intervalIntegrable 0 1)
    ((continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun e _ => hF c e)
      |>.intervalIntegrable 0 1)
    (fun s _ => EuclidConjugation.proof d γ a M W B hW hB w hw (L s) v)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hh
  rw [intervalIntegral.integral_finsetSum (fun c _ =>
    (continuous_finsetSum _ fun e _ => hF c e).intervalIntegrable 0 1)] at hh
  simp_rw [intervalIntegral.integral_finsetSum (fun e _ => (hF _ e).intervalIntegrable 0 1),
    F, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hh
  exact hh

omit [PseudoMetricSpace ι] in
theorem grad_sub (hW : EuclidPotential W γ) (hV : EuclidPotential V γ) (z : EuclidCoords ι d) :
    euclidGrad (V-W) z = euclidGrad V z - euclidGrad W z := by
  ext c
  unfold euclidGrad Bg.coordDeriv
  rw [fderiv_sub (hV.2.1.1.differentiable (by simp) z)
    (hW.2.1.1.differentiable (by simp) z)]
  rfl

/-- Difference bound along a single realization of the synchronous noise. -/
theorem distance_path {a M : ℝ} {B : ι → ι → ℝ}
    (hW : EuclidPotential W γ) (hV : EuclidPotential V γ) (hB : EuclidRange W B a M)
    {N : EuclidNoise ι d} {X Y : EuclidFlow N}
    (hX : X.IsSolution N W) (hY : Y.IsSolution N V)
    (ξ : N.Ω) (z u : EuclidCoords ι d) (T : ℝ) (hT : 0 ≤ T) (x : ι) :
    ‖euclidSite (Y ξ u T - X ξ z T) x‖ ≤
      (∑ y, Real.exp (-γ * T / 2 - euclidRate γ a M * dist x y) *
        ‖euclidSite (Y ξ u 0 - X ξ z 0) y‖) +
      ∫ s in (0 : ℝ)..T, ∑ y, Real.exp (-γ * (T-s) / 2 - euclidRate γ a M * dist x y) *
        ‖euclidSite (euclidGrad (V-W) (Y ξ u s)) y‖ := by
  let A := fun t => X ξ z t
  let C := fun t => Y ξ u t
  have hA : Continuous A := (hX.2 ξ z).1
  have hC : Continuous C := (hY.2 ξ u).1
  let H := fun t => meanHessian W (A t) (C t)
  have hr : 0 ≤ euclidRate γ a M := le_min hB.1.le (Real.sqrt_nonneg _)
  apply forced_path_bound hr H (meanHessian_continuous hW hA hC) ?_
    (fun w hw t v => meanHessian_conjugation hW hB w hw (A t) (C t) v)
    (fun t => C t - A t) (fun t => euclidGrad (V-W) (C t))
    (hC.sub hA) ((EuclidFlowTools.contDiff_grad
      (Bg.Homotopy.jets_sub hV.2.1 hW.2.1)).continuous.comp hC) ?_ T hT x
  · obtain ⟨K,hK,h⟩ := meanHessian_bounded hW
    exact ⟨K,hK,fun t => h (A t) (C t)⟩
  · intro t ht i
    let g : ℝ → EuclidCoords ι d := fun s => euclidGrad V (C s) - euclidGrad W (A s)
    have hg : Continuous g :=
      ((EuclidFlowTools.contDiff_grad hV.2.1).continuous.comp hC).sub
        ((EuclidFlowTools.contDiff_grad hW.2.1).continuous.comp hA)
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable 0 t) hg.stronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuousAt
    have heq : HasDerivAt (fun t => C t - A t) (-g t) t := by
      apply ((hi.neg).const_add (u-z)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [show C s = _ from (hY.2 ξ u).2 s hs.le,
        show A s = _ from (hX.2 ξ z).2 s hs.le]
      dsimp [g]
      rw [intervalIntegral.integral_sub (f := fun s => euclidGrad V (C s))
        (g := fun s => euclidGrad W (A s))
        (((EuclidFlowTools.contDiff_grad hV.2.1).continuous.comp hC).intervalIntegrable 0 s)
        (((EuclidFlowTools.contDiff_grad hW.2.1).continuous.comp hA).intervalIntegrable 0 s)]
      abel
    have hv := (hasDerivAt_pi.mp heq) i
    convert hv using 1
    change -(∑ k, meanHessian W (A t) (C t) i k * (C t-A t) k) -
      euclidGrad (V-W) (C t) i = -(euclidGrad V (C t) i - euclidGrad W (A t) i)
    rw [← meanHessian_gradient hW, grad_sub hW hV]
    simp only [Pi.sub_apply]
    ring

end

end SigmaModel.EuclidPair
