module

public import KPZ.Defs.SHF.Kernels

/-!
# The three free energies of the mollified equation (SHF paper, Theorem 6.3)

Source: `paper-shf/sections/06-fluctuations.tex:214-221` ((e.E.P)).

With the noise acting during the whole time `[0, T]`:
* `pointToPoint η d v ξ T = P^pp_T = log(𝒵_{0,T}(0,0)/p_T(0))`,
* `pointToPlane η d v ξ T = P^pl_T = log ∫ 𝒵_{0,T}(0,y) dy`,
* `flatToPoint η d v ξ T = P^fl_T = log ∫ 𝒵_{0,T}(x,0) dx`.
Theorem 6.3 takes the smoothing length `d = 1` (and `d = ε` in part (d)).

For a flow `Z` (`06-fluctuations.tex:76-83`): `uniformDisk q = 𝒰_q = (πq²)⁻¹ 1_{B_q}` and
`diskLog Z T q = log Z_{0,T}(𝒰_q ⊗ 1)`; for `Z = kernelFlow …` it is `D_T(q)` of Lemma 6.2, for a
reference limit point `D^*_T(q)`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- `P^pp_T = log(𝒵_{0,T}(0,0)/p_T(0))` (e.E.P). -/
def pointToPoint (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  Real.log ((transitionKernel η d v ξ (Set.Icc 0 T) 0 T 0 0 ω).toReal / heatKernel T 0)

/-- `P^pl_T = log ∫ 𝒵_{0,T}(0,y) dy` (e.E.P). -/
def pointToPlane (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  Real.log (∫⁻ y, transitionKernel η d v ξ (Set.Icc 0 T) 0 T 0 y ω).toReal

/-- `P^fl_T = log ∫ 𝒵_{0,T}(x,0) dx` (e.E.P). -/
def flatToPoint (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  Real.log (∫⁻ x, transitionKernel η d v ξ (Set.Icc 0 T) 0 T x 0 ω).toReal

/-- The uniform density `𝒰_q = (πq²)⁻¹ 1_{B_q}` on the closed disk of radius `q`. -/
def uniformDisk (q : ℝ) (x : Plane) : ℝ :=
  (Real.pi * q ^ 2)⁻¹ * (Metric.closedBall (0 : Plane) q).indicator (fun _ => (1 : ℝ)) x

/-- `log Z_{0,T}(𝒰_q ⊗ 1) = log ∬ 𝒰_q(x) Z_{0,T}(dx, dy)`. -/
def diskLog (Z : Flow Ω) (T q : ℝ) (ω : Ω) : ℝ :=
  Real.log (∫⁻ z, ENNReal.ofReal (uniformDisk q z.1) ∂(Z 0 T ω)).toReal

end KPZ.SHF
