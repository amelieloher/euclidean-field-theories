module

public import KPZ.Defs.SHF.Kernels
public import KPZ.Defs.SHF.Junction
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The continuum polymer of a limit point (SHF paper, Section 7)

Source: `paper-shf/sections/01-introduction.tex:274-280` ((e.polymer), the polymer of the
mollified equation `𝐏^v_T`), `07-polymer.tex:8-46` ((e.flow.gaps), (CM1)-(CM3), the variables
`N^0, N^ς, N^*, N^{*,ς}`, (e.N)). The limit-point reading is used (the polymer
as a function of the limit, `𝐏_T = Φ_T(Z)`, in place of Clark–Mian's path measure (CM3)).

* `PathOn a c` is `C([a, c], ℝ²)`, and `evalPath h X t` evaluates at `t` projected to `[a, c]`.
* `gapPieces Z ς t` is the product of the measures `Z_{t_0,t_1}` and `Z_{t_{i-1}+ς, t_i}`,
  `2 ≤ i ≤ m+1`, on `(ℝ² × ℝ²)^{m+1}` (`Measure.pi`), and `gapPositions` reads the positions
  `x_0, x_1, …, x_{m+1}` from the pairs `(x_0, x_1), (x'_2, x_2), …`.
* `gapIntegral Z b ς t ψ = Z^{ς}_{t_0,…,t_{m+1}}(p_b ⊗ ψ ⊗ p_b)` of (e.flow.gaps), with the
  junctions `p_ς(x'_i - x_{i-1})`; for `b = 1` and `Z` a reference limit point it is
  `N^{*,ς}(ψ)` of Section 7.1.
* `IsPolymerOf P Z b T h Pol`: `Pol` is a random probability measure on `C([b, T-b], ℝ²)` whose
  finite-dimensional integrals are the limits in probability, as `ς → 0`, of
  `N^{*,ς}(ψ)/N^{*,ς}(1)`, for bounded continuous `ψ`. By (CM1)-(CM3) this characterises the
  paper's `𝐏^{θ,b}_T` of (e.polymer); here it is the definition (Clark–Mian's path measure is
  not used), and its existence and uniqueness are `KPZ.SHF.PolymerExists.Stmt`.
* `mollifiedPolymer η v ξ T` is `𝐏^v_T`: the law, given the noise, of the bridge from `(0,0)` to
  `(T,0)` reweighted by the noise during `[1, T-1]` (`SHF.pathLaw`), restricted to `[1, T-1]`;
  the Dirac mass at the zero path where this is not a probability measure.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Continuous paths on the interval `[a, c]`. -/
abbrev PathOn (a c : ℝ) := C(Set.Icc a c, Plane)

/-- Evaluate a path on `[a, c]` at the time `t` projected to `[a, c]`. -/
def evalPath {a c : ℝ} (h : a ≤ c) (X : PathOn a c) (t : ℝ) : Plane :=
  X (Set.projIcc a c h t)

/-- The paths that reach the distance `r` from the origin: `sup_t |X_t| ≥ r`. -/
def exitEvent {a c : ℝ} (r : ℝ) : Set (PathOn a c) := {X | ∃ s, r ≤ ‖X s‖}

/-- The paths that go beyond the distance `r` from the origin: `sup_t |X_t| > r`. -/
def strictExitEvent {a c : ℝ} (r : ℝ) : Set (PathOn a c) := {X | ∃ s, r < ‖X s‖}

/-- The product of the pieces `Z_{t_0,t_1}` and `Z_{t_i + ς, t_{i+1}}`, `1 ≤ i ≤ m`. -/
def gapPieces (Z : Flow Ω) (ς : ℝ) {m : ℕ} (t : Fin (m + 2) → ℝ) (ω : Ω) :
    Measure (Fin (m + 1) → Plane × Plane) :=
  Measure.pi fun i : Fin (m + 1) =>
    Z (if i = 0 then t 0 else t i.castSucc + ς) (t i.succ) ω

/-- The positions `x_0, …, x_{m+1}` read from the pairs `(x_0, x_1), (x'_2, x_2), …`. -/
def gapPositions {m : ℕ} (z : Fin (m + 1) → Plane × Plane) : Fin (m + 2) → Plane :=
  Fin.cons (z 0).1 fun i => (z i).2

/-- `Z^{ς}_{t_0,…,t_{m+1}}(p_b ⊗ ψ ⊗ p_b)` of (e.flow.gaps). -/
def gapIntegral (Z : Flow Ω) (b ς : ℝ) {m : ℕ} (t : Fin (m + 2) → ℝ)
    (ψ : (Fin (m + 2) → Plane) → ℝ) (ω : Ω) : ℝ :=
  ∫ z, heatKernel b (gapPositions z 0) * ψ (gapPositions z) *
      heatKernel b (gapPositions z (Fin.last (m + 1))) *
      ∏ i : Fin m, heatKernel ς ((z i.succ).1 - (z i.castSucc).2) ∂(gapPieces Z ς t ω)

/-- `Pol` is the polymer `𝐏^{Z,b}_T` of the flow `Z` (e.polymer): a measurable random probability
measure on `C([b, T-b], ℝ²)` whose finite-dimensional integrals are the limits in probability of
`N^{ς}(ψ)/N^{ς}(1)` as `ς → 0`. -/
def IsPolymerOf (P : Measure Ω) (Z : Flow Ω) (b T : ℝ) (h : b ≤ T - b)
    (Pol : Ω → ProbabilityMeasure (PathOn b (T - b))) : Prop :=
  Measurable Pol ∧
  ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t → t 0 = b → t (Fin.last (m + 1)) = T - b →
    ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ,
      TendstoInMeasure P
        (fun ς ω => gapIntegral Z b ς t ψ ω / gapIntegral Z b ς t (fun _ => 1) ω) (𝓝[>] 0)
        (fun ω => ∫ X, ψ (fun i => evalPath h X (t i)) ∂(Pol ω : Measure (PathOn b (T - b))))

/-- A measure as a probability measure: itself if it is one, else the Dirac mass at `x₀`. -/
def toProb {X : Type*} [MeasurableSpace X] (x₀ : X) (μ : Measure X) : ProbabilityMeasure X :=
  open Classical in
  if h : IsProbabilityMeasure μ then ⟨μ, h⟩ else ⟨Measure.dirac x₀, inferInstance⟩

/-- The polymer `𝐏^v_T` of the mollified equation in units of `R_*`
(`07-polymer.tex:21`): `SHF.pathLaw` with the active set `[1, T-1]` and the ends
`δ_0 ⊗ δ_0`, restricted to `[1, T-1]`. -/
def mollifiedPolymer (η : Mollifier) (v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    ProbabilityMeasure (PathOn 1 (T - 1)) :=
  toProb (ContinuousMap.const _ 0)
    ((pathLaw η (refCutoff v) v ξ (Set.Icc 1 (T - 1)) 0 T
      (ProbabilityTheory.Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map
      fun X : Path => X.restrict (Set.Icc 1 (T - 1)))

end KPZ.SHF
