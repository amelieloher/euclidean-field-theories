module

public import KPZ.Defs.SHF.Flows
public import KPZ.Defs.SHF.Parameters
public import KPZ.Defs.Growth

/-!
# Kernels of the mollified equation and smoothed kernels of a flow (SHF paper)

Source: `paper-shf/sections/02-setting.tex:9-27` ((e.FK), the kernels `K^I_{s,t}` and the kernel
`𝒵_{s,t} = K^{[s,t]}_{s,t}` with all its noise), `01-introduction.tex:128-135` ((e.intro.K),
(e.Atheta)), `01-introduction.tex:224-228` ((e.intro.Av)), `02-setting.tex:80` (smoothed kernels
of the flow at `t - s = 2b`), `02-setting.tex:215-219` ((e.gamma0)).

* `kernelFlow η d v ξ` is the flow `𝒵_{s,t}(x,y) dx dy` of the mollified equation with
  smoothing length `d` and strength `v`, for a white noise of side `l` (`l = ⊤`: the plane;
  `l < ⊤`: the torus, the kernel being not summed over the periods, `02-setting.tex:9`).
* `smoothedGain η d v ξ b s t x y` is the gain `G^b_{s,t}(x,y)` of the mollified equation
  (the noise switched off during the time `b` at both ends); `b = 1` is
  `KPZ.twoEndedHeight` up to its normalisation where the mass is infinite.
* For a flow `Z`: `flowKernel Z b s t x y = K^{Z,b}_{s,t}(x,y) = ∬ p_b(x'-x) p_b(y-y')
  Z_{s+b,t-b}(dx',dy')` for `t - s > 2b` and `p_{t-s}(y-x)` otherwise (the paper sets
  `p_{2b}(y-x)` at `t - s = 2b` and does not use `t - s < 2b`), and `flowGain Z b s t x y`
  `= G^{Z,b}_{s,t}(x,y) = log(K^{Z,b}_{s,t}(x,y)/p_{t-s}(y-x))`.
* `flowSize P Z b T = 1 + Var[G^{Z,b}_{0,T}(0,0)]^{1/2}` for `T > 2b`, `1` otherwise; with
  `b = R_*(θ)²` it is `A_θ(T)` of (e.Atheta), with `b = 1` and `Z` a reference limit point it
  is `A_*(T)` of Proposition 2.4. `flowRadius P Z b T = (T A)^{1/2}` is `𝔯_θ(T)`.
* `flowFreeEnergy P Z b = lim_{T→∞} E[G^{Z,b}_{0,T}(0,0)]/T` (as `limUnder`).
* `gammaZero η θ P Z = e^{-θ} · flowFreeEnergy P Z (R_*(θ)²)`: the number `γ₀` read from a
  flow `Z` of parameter `θ`. For a reference limit point (`θ = θ_*`, `R_* = 1`) it is
  `γ_* e^{c_ρ}` of (e.gamma0).

Departure from print: `A_θ`, `𝔯_θ`, `γ₀` are numbers attached to the law of the flow `Z`, not to
the parameter `θ`; without Tsai's uniqueness (T1) the law of a limit point is not known to
depend on `θ` only. `KPZ.SHF.TsaiFacts` gives back the printed reading.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KPZ.SHF

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The flow `𝒵_{s,t}(x,y) dx dy` of the mollified equation, `𝒵_{s,t} = K^{[s,t]}_{s,t}`
(`02-setting.tex:17`), as measures on `ℝ² × ℝ²`. -/
def kernelFlow (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) : Flow Ω := fun s t ω =>
  (volume : Measure (Plane × Plane)).withDensity fun z =>
    transitionKernel η d v ξ (Set.Icc s t) s t z.1 z.2 ω

/-- The gain `G^b_{s,t}(x,y) = log(K^b_{s,t}(x,y)/p_{t-s}(y-x))` of the mollified equation
((e.intro.Av); `02-setting.tex:17`: `K^b_{s,t} = K^{[s+b,t-b]}_{s,t}`). -/
def smoothedGain (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (b s t : ℝ)
    (x y : Plane) (ω : Ω) : ℝ :=
  Real.log (mass η d v ξ (Set.Icc (s + b) (t - b)) s t
    (Kernel.const Ω (Measure.dirac (x, y))) ω).toReal

/-- The smoothed kernel `K^{Z,b}_{s,t}(x,y)` of a flow (e.intro.K); `p_{t-s}(y-x)` if
`t - s ≤ 2b`. -/
def flowKernel (Z : Flow Ω) (b s t : ℝ) (x y : Plane) (ω : Ω) : ℝ≥0∞ :=
  if s + 2 * b < t then
    ∫⁻ z, ENNReal.ofReal (heatKernel b (z.1 - x) * heatKernel b (y - z.2)) ∂(Z (s + b) (t - b) ω)
  else ENNReal.ofReal (heatKernel (t - s) (y - x))

/-- The gain `G^{Z,b}_{s,t}(x,y) = log(K^{Z,b}_{s,t}(x,y)/p_{t-s}(y-x))` (e.intro.K). -/
def flowGain (Z : Flow Ω) (b s t : ℝ) (x y : Plane) (ω : Ω) : ℝ :=
  Real.log ((flowKernel Z b s t x y ω).toReal / heatKernel (t - s) (y - x))

/-- The size `1 + Var[G^{Z,b}_{0,T}(0,0)]^{1/2}` for `T > 2b`, and `1` for `T ≤ 2b`
((e.Atheta) with `b = R_*(θ)²`). -/
def flowSize (P : Measure Ω) (Z : Flow Ω) (b T : ℝ) : ℝ :=
  if 2 * b < T then 1 + Real.sqrt (variance (flowGain Z b 0 T 0 0) P) else 1

/-- The radius `𝔯(T) = (T · flowSize)^{1/2}` ((e.Atheta)). -/
def flowRadius (P : Measure Ω) (Z : Flow Ω) (b T : ℝ) : ℝ :=
  Real.sqrt (T * flowSize P Z b T)

/-- The free energy `lim_{T→∞} E[G^{Z,b}_{0,T}(0,0)]/T` of a flow (as `limUnder`; its existence
is part of Proposition 2.4(ii) and Theorem D). -/
def flowFreeEnergy (P : Measure Ω) (Z : Flow Ω) (b : ℝ) : ℝ :=
  limUnder atTop fun T : ℝ => (∫ ω, flowGain Z b 0 T 0 0 ω ∂P) / T

/-- The number `γ₀` read from a flow `Z` of parameter `θ`:
`e^{-θ} lim_{T→∞} E[G^{Z,R_*(θ)²}_{0,T}(0,0)]/T` (Theorem D(a); (e.gamma0)). -/
def gammaZero (η : Mollifier) (θ : ℝ) (P : Measure Ω) (Z : Flow Ω) : ℝ :=
  Real.exp (-θ) * flowFreeEnergy P Z (unitLength η θ ^ 2)

end KPZ.SHF
