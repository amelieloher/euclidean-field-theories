module

public import Phi44.Defs.S12.Chain
public import Phi44.Defs.S12.Response
public import Phi44.Defs.S8b.Waves

/-!
# The tuned torus as a chain, the sector and the block symbol (paper, lines 445, 2328–2342, 4103, 4298–4310)

**The tuned torus** (line 445: "the stop `n = M` with `θ' = θ`, at the mass `λ_M`"). The objects of Section 8 are those of
`Defs/S8b/Flow.lean` and `Waves.lean`: the energies `flowEnergy b Q M λ g m = H_m` of the torus of side
`L = Q b^M` and depth `M`, the tuned mass `λ_M`, characterized by `IsTunedMass b Q M θ g C̄ K'` (band constant `C̄` and walls `K'` explicit, as in
Theorem 8.15), the coordinates (`IsCoords`, `IsFlowCoords`) with the schedule `schedAt b M θ m = θ b^{2(m-M)}`, the waves
`wave`, the projection `perpPart`, the generator `generator`, the folded momentum `foldMomentum`, the laws `levelLaw`, `spinLaw`.

`depthChain b Q M λ g` is the chain `φ, φ_0, …, φ_M` of this torus as an `ObservationChain` (`Chain.lean`); its laws are
`spinLaw` (extended level `0`) and `levelLaw … m` (extended level `m + 1`), by definition.

**The sector** (line 4103): the functions which a shift of the field multiplies by the same phase as the wave.

**The block symbol** `B̂_j(p)` (line 4300).
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix ComplexConjugate

namespace Phi44

section Flow

variable (b Q M : ℕ) [NeZero b] [NeZero Q]

/-- The chain `φ, φ_0, …, φ_M` of the torus of side `Q b^M` and depth `M` at the bare mass `mass` and coupling `g`, with the
energies `flowEnergy`. -/
noncomputable def depthChain (mass g : ℝ) : ObservationChain where
  b := b
  M := M
  side := levelSide Q b M
  side_pos _ := Nat.pos_of_ne_zero (NeZero.ne _)
  b_pos := Nat.pos_of_ne_zero (NeZero.ne _)
  side_step j hj := levelSide_succ Q b M j hj
  mass := mass
  g := g
  H := flowEnergy b Q M mass g

/-- Check of the definition: the law of the spins of the chain is `spinLaw`. -/
theorem depthChain_extLaw_zero (mass g : ℝ) : (depthChain b Q M mass g).extLaw 0 = spinLaw b Q M mass g := rfl

/-- Check of the definition: the law of `φ_m` in the chain is `levelLaw`, at the levels `m ≤ M` of the torus. -/
theorem depthChain_extLaw_succ (mass g : ℝ) (m : ℕ) (_hm : m ≤ M) :
    (depthChain b Q M mass g).extLaw (m + 1) = levelLaw b Q M mass g m := rfl

end Flow

section Sector

/-- The translate `φ(· - a)` of a field on the torus. -/
def torusShiftField {N : ℕ} (a : TorusSite N) (φ : TorusField N) : TorusField N := fun x => φ (x - a)

/-- The *sector* of the wave of momentum `q = 2πk/N` (line 4103): the functions which a shift of the field multiplies by the
same phase as the wave, `F(φ(· - a)) = e^{iq·a} F(φ)`, almost everywhere in the law `μ`. -/
def InSector {N : ℕ} [NeZero N] (μ : Measure (TorusField N)) (k : TorusSite N) (F : TorusField N → ℂ) : Prop :=
  ∀ a : TorusSite N, ∀ᵐ φ ∂μ, F (torusShiftField a φ) = Complex.exp (wavePhase k a * Complex.I) * F φ

/-- The functions of `L²(μ)` in the sector of the wave `Y = wave k` and orthogonal to it: the space on which `ℒ^⊥` acts
(line 4305, "the functions `f` of `φ_j` in the sector of `Y_j` which are orthogonal to `Y_j`", a closed subspace of `L²`).
The membership asks `Y ∈ L²(μ)` and `F ∈ L²(μ)`, so that `⟨Y, F⟩` is a true integral (without them a divergent
pairing would count as `0`). If `Y ∉ L²(μ)` the set is empty; the statements that read it
at the laws of the paper assert `Y ∈ L²` (`SourceResolvent.Stmt`, and `FlowExports.Stmt`). -/
def sectorPerp {N : ℕ} [NeZero N] (μ : Measure (TorusField N)) (k : TorusSite N) : Set (TorusField N → ℂ) :=
  {F | MemLp (wave k) 2 μ ∧ MemLp F 2 μ ∧ InSector μ k F ∧ l2Inner μ (wave k) F = 0}

/-- The symbol `B̂_j(p) = B̂(p) ∏_e sin(ℓ_j e·p/2)/(ℓ_j sin(e·p/2))`, `B̂(p) = 1 - ω(p)/64`, a factor with `sin(e·p/2) = 0` being
one (line 4300), at the momentum `p = torusMomentum k`, with `ℓ = ℓ_j`. -/
noncomputable def blockSymbol {N : ℕ} [NeZero N] (ℓ : ℝ) (k : TorusSite N) : ℝ :=
  (1 - omegaSymbol (torusMomentum k) / 64) *
    ∏ e : Fin 4, (if Real.sin (torusMomentum k e / 2) = 0 then 1 else
      Real.sin (ℓ * torusMomentum k e / 2) / (ℓ * Real.sin (torusMomentum k e / 2)))

end Sector

end Phi44
