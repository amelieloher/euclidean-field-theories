module

public import Phi44.Proofs.P1.OU.SmoothTorusGenerator
public import Phi44.Proofs.P1.OU.HeatPieceEndpoints
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The torus Itô remainder along the backward heat profile

The endpoint increments telescope to the observation sum.
The remaining finite variation is the temporal derivative
plus the Langevin generator, as in paper lines 4993–4997.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ContDiff

namespace Phi44.Proofs

open TorusRev

variable {L : ℕ} [NeZero L]

/-- At each time the heat piece defines a smooth slow observable
by its finite Fourier coefficients. -/
@[expose] public noncomputable def ouTorusHeatObservable
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (k : ℕ) (q : ℝ × TorusField L) : ℂ :=
  ∑ j ∈ J, ouHeatPiece t K (d j) (fun i => c i j) k q.1 * F j q.2

/-- Smoothness of the classical observable on each entire closed piece. -/
public theorem ou_torus_heat_observable_smooth
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, ContDiff ℝ ∞ (F j)) (k : ℕ) :
    ContDiff ℝ ∞ (ouTorusHeatObservable J K t d c F k) := by
  refine ContDiff.sum fun j hj => ?_
  exact (((ou_heat_piece_smooth t K (d j) (fun i => c i j) k).of_le (le_top)).comp
    contDiff_fst).mul ((hF j hj).comp contDiff_snd)

omit [NeZero L] in
/-- The temporal derivative is obtained by differentiating the heat
coefficients while keeping the field fixed. -/
public theorem ou_torus_heat_observable_time_deriv
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (k : ℕ) (u : ℝ) (z : TorusField L) :
    deriv (fun s => ouTorusHeatObservable J K t d c F k (s, z)) u =
      ∑ j ∈ J, (d j : ℂ) * ouHeatPiece t K (d j) (fun i => c i j) k u * F j z := by
  have hh (j : TorusSite L) (_ : j ∈ J) :=
    (ou_heat_piece_deriv t K (d j) (fun i => c i j) k u).mul_const (F j z)
  exact (HasDerivAt.fun_sum hh).deriv

/-- The torus Itô remainder equals the endpoint increment minus the
integral of the temporal derivative and field generator. -/
public theorem ou_torus_ito_remainder_generator
    {Ω : Type*} (m g : ℝ) (z : ℝ → Ω → TorusField L) (w : Ω)
    {r t : ℝ} (hz : ContinuousOn (fun u => z u w) (Set.uIcc r t))
    (f : ℝ × TorusField L → ℂ) (hf : ContDiff ℝ 2 f) :
    let F := ouRealTorusObservable f
    let X := fun u w => (u, WithLp.toLp 2 (z u w))
    let b := fun u w => ouTorusItoDrift m g (X u w).2
    ouItoRemainder ouTorusItoNoise X b F r t w =
      (f (t, z t w)).re - (f (r, z r w)).re -
        ∫ u in r..t, (deriv (fun s => f (s, z u w)) u +
          generator (gibbsEnergy L m g) (fun y => f (u, y)) (z u w)).re := by
  intro F X b
  have hF := ou_real_torus_observable_contDiff hf
  have hX : ContinuousOn (fun u => X u w) (Set.uIcc r t) :=
    continuousOn_id.prodMk ((PiLp.continuous_toLp 2 _).comp_continuousOn hz)
  have hb : ContinuousOn (fun u => b u w) (Set.uIcc r t) :=
    (continuous_const.prodMk (contDiff_torusForce m g).continuous.neg).comp_continuousOn hX.snd
  have hD₁ : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by decide)
  have hD₂ : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)).continuous_fderiv (by decide)
  have hi₁ := ((hD₁.comp_continuousOn hX).clm_apply hb).intervalIntegrable (μ := volume)
  have hi₂ : IntervalIntegrable (fun u => ∑ i : TorusSite L,
      fderiv ℝ (fderiv ℝ F) (X u w)
        (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i))
        (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i))) volume r t := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_finsetSum _ fun i _ =>
      (((hD₂.comp_continuousOn hX).clm_apply continuousOn_const).clm_apply continuousOn_const)
  have he (u : ℝ) := ou_torus_ito_generator m g hf u (WithLp.toLp 2 (z u w))
  unfold ouItoRemainder
  have hh := intervalIntegral.integral_add hi₁ (hi₂.const_mul (1 / 2))
  simp only [Function.comp_apply] at hh
  rw [← intervalIntegral.integral_const_mul, sub_sub, ← hh]
  simp only [F, ouRealTorusObservable, X]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  exact he u

end Phi44.Proofs
