module

public import KPZ.Defs.SHF.Parameters
public import KPZ.Defs.SHF.Kernels
public import KPZ.Statements.Sec11.Limit
public import KPZ.Defs.Sec09a.Setting

/-!
# The rescaled logarithm of a flow (SHF paper, Theorem F)

Source: `paper-shf/sections/01-introduction.tex:293-306` ((e.L.star) and `𝓛^θ` of Theorem F(a)).

For a flow `Z` on `(Ω, P)` and `T > 0`, with `γ = flowFreeEnergy P Z 1`, `A = flowSize P Z 1 T`,
`𝔯 = flowRadius P Z 1 T`:
* `flowLandscape P Z T (s,t)` is the function
  `(x, y) ↦ 𝓛^{Z,T}_{s,t}(x,y) = (log K^{Z,1}_{Ts,Tt}(𝔯x, 𝔯y) - γ T (t-s))/A`, as an element of
  `KernelSlice = C(ℝ² × ℝ², ℝ)` (compact-open topology, Section 11 of the library); it is
  `0` if `T(t-s) ≤ 2` or if the function is not continuous (it is continuous almost surely, by
  the convexity (e.convex), and the paper uses it only for `T(t-s) > 2`). For a reference limit
  point `Z` it is `𝓛^{*,T}` of (e.L.star), with `γ_* = γ₀ e^{θ_*}` read from `Z`.
* `flowLandscapeAt η θ P Z (s,t)` is `𝓛^θ_{s,t}(x,y) = (log K^{θ,R_*²}_{s,t}(A^{1/2}x, A^{1/2}y)
  - γ₀ e^θ (t-s))/A` with `A = A_θ(1) = flowSize P Z (R_*(θ)²) 1` and `γ₀ = gammaZero η θ P Z`,
  for `t - s > 2R_*(θ)²`.

For the mollified equation (`07-polymer.tex:133-139`), `mollifiedLandscape η d v P ξ ξ' T (s,t)` is
`𝓛^{v,T}_{s,t}` (`ξ' = ξ`, the plane) or `𝓛^{v,T,L}_{s,t}` (`ξ'` a torus noise, the kernel not
summed over the periods): `(log K^1_{Ts,Tt}(𝔯x, 𝔯y) - γ(v) T (t-s))/A_v(T)` with the kernel of
`ξ'` and the numbers `γ(v)`, `A_v(T)`, `𝔯_v(T)` of the plane noise `ξ`.

Strong limits are those of the library (`KPZ.IsStrongLimit η Cw`, Section 11 of the original paper,
which is `ALstrong` Theorem 8.1); Theorem F uses the window constant `Cw = 1`
(`07-polymer.tex:165`: `v_k ≤ 1`): in units of `R_*` the parameters `(e^{-2π/v}, v)`, `v ≤ 1`,
satisfy `TwoSidedWindow 1`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real function on `ℝ² × ℝ²` as an element of `KernelSlice`, or `0` if it is not
continuous. -/
def sliceOf (f : Plane × Plane → ℝ) : KernelSlice :=
  open Classical in
  if hf : Continuous f then ⟨f, hf⟩ else 0

/-- `𝓛^{Z,T}_{s,t}` of (e.L.star) as a function in `KernelSlice` (`0` if `T(t-s) ≤ 2`). -/
def flowLandscape (P : Measure Ω) (Z : Flow Ω) (T : ℝ) (st : OrderedTimes) (ω : Ω) :
    KernelSlice :=
  open Classical in
  if 2 < T * (st.1.2 - st.1.1) then
    sliceOf fun z => (Real.log (flowKernel Z 1 (T * st.1.1) (T * st.1.2)
        (flowRadius P Z 1 T • z.1) (flowRadius P Z 1 T • z.2) ω).toReal -
      flowFreeEnergy P Z 1 * T * (st.1.2 - st.1.1)) / flowSize P Z 1 T
  else 0

/-- `𝓛^θ_{s,t}` of Theorem F(a), for a flow `Z` of parameter `θ` (`0` if
`t - s ≤ 2R_*(θ)²`). -/
def flowLandscapeAt (η : Mollifier) (θ : ℝ) (P : Measure Ω) (Z : Flow Ω) (st : OrderedTimes)
    (ω : Ω) : KernelSlice :=
  open Classical in
  let b := unitLength η θ ^ 2
  let A := flowSize P Z b 1
  if 2 * b < st.1.2 - st.1.1 then
    sliceOf fun z => (Real.log (flowKernel Z b st.1.1 st.1.2
        (Real.sqrt A • z.1) (Real.sqrt A • z.2) ω).toReal -
      gammaZero η θ P Z * Real.exp θ * (st.1.2 - st.1.1)) / A
  else 0

/-- `𝓛^{v,T}_{s,t}` (or `𝓛^{v,T,L}_{s,t}` for a torus noise `ξ'`) of `07-polymer.tex:133-139`, in
`KernelSlice` (`0` if `T(t-s) ≤ 2`). -/
def mollifiedLandscape (η : Mollifier) (d v : ℝ) (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ)
    {l : ℝ≥0∞} (ξ' : NoiseSpace l → Ω → ℝ) (T : ℝ) (st : OrderedTimes) (ω : Ω) : KernelSlice :=
  open Classical in
  let A := twoEndedGrowthSize η d v P ξ T
  let r := Real.sqrt (T * A)
  if 2 < T * (st.1.2 - st.1.1) then
    sliceOf fun z => (Real.log (heatKernel (T * (st.1.2 - st.1.1)) (r • z.2 - r • z.1) *
        (twoEndedMass η d v ξ' (T * st.1.1) (T * st.1.2) (r • z.1) (r • z.2) ω).toReal) -
      velocity η d v P ξ * T * (st.1.2 - st.1.1)) / A
  else 0

end KPZ.SHF
