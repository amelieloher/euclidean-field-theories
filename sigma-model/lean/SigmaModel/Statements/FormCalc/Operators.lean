module

public import SigmaModel.Defs.FormCalc.Operators
public import SigmaModel.Statements.Bg.Laws.CondTower
public import SigmaModel.Statements.Bg.Oper.Spectrum

/-!
# x.s1719.wave, e.mass.pairing

(Paper, L6272–L6281, L7398–L7412.) The wave and the partial derivatives are defined on functions of
all spins, for a torus and for the plane. No forms of positive degree and no conditional operators
on the plane occur. The smooth dependence of the conditional wave on the exterior spins is not
stated: `partialGraph` gives a closed operator in the exterior spins without it.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace SigmaModel.FormCalc

universe u v w

/-- The partial derivatives are closed operators for a Gibbs law on a torus or on the plane, by
integration by parts at the sites of `S` against smooth local fields (L7400–L7403). The operator for
all sites is the gradient, and an element of the gradient graph restricts to every `S`. -/
def PartialGraphClosed.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ →
    partialGraph μ Set.univ = gradGraph μ ∧ ∀ S : Set (Site t w),
      Bg.Spectrum.IsClosedGraph (partialGraph μ S) ∧
      ∀ (F : FunL2 μ) (d dS : FormL2 μ), WithLp.toLp 2 (F, d) ∈ gradGraph μ →
        (∀ᵐ z ∂μ.prod Measure.count, dS z = open Classical in if z.2 ∈ S then d z else 0) →
        WithLp.toLp 2 (F, dS) ∈ partialGraph μ S

/-- For a finite region the partial operator is the conditional one at almost every exterior
(L7409–L7412): the components are labelled in `Q` and the fibres lie in the conditional graphs. For
the converse choose near approximants from one countable family, as in `Bg.FibreDual`. -/
def PartialFibre.Stmt : Prop :=
  ∀ (n t w : ℕ), 0 < n → ∀ (β : ℝ) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (Q : Finset (Site t w)), μ.bind (Bg.condUpdate β Q) = μ → ∀ (F : FunL2 μ) (d : FormL2 μ),
    WithLp.toLp 2 (F, d) ∈ partialGraph μ (Q : Set (Site t w)) ↔
      (∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ Q → d z = 0) ∧
      ∀ᵐ η ∂μ, let ν := condLaw β Q η
        let f := fun q => funArr (F (glue Q q η))
        let g := fun q => oneArr fun (x : Q) (i : Fin n) => d (glue Q q η, (x : Site t w)) i
        IsClass (cls ν f) f ∧ IsClass (cls ν g) g ∧
          WithLp.toLp 2 (cls ν f, cls ν g) ∈ extGraph ℂ ν (fun _ => 1) 0

/-- Two wave groups of the same closed operator agree. The generator of a group extends `iT`, and
`T` is self-adjoint; so the group preserves the domain of `T`. -/
def WaveUnique.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))), Bg.Spectrum.IsClosedGraph G →
    ∀ W W' : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F),
      IsWaveGroup G W → IsWaveGroup G W' → W = W'

/-- x.s1719.wave: every closed operator has exactly one wave group. It applies to `gradGraph μ` and
to `partialGraph μ I` for every Gibbs law. Assembled from `Bg.SpectrumWaveGroup` and `WaveUnique`.
-/
def WaveGroup.Stmt : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (G : Submodule ℂ (WithLp 2 (E × F))), Bg.Spectrum.IsClosedGraph G → ∃! W, IsWaveGroup G W

/-- (e.mass.pairing) and the formulas after it, on a finite system with a smooth density of mass
one. For `z > 0` the pairing is `⟨Dg, (ℋ+z)⁻¹Df⟩`. At `z = 0` it is `⟨Dg, W⟩` with the gradient `W =
Du` which solves `δW = f - E f`, that is `ℋW = Df` in the closed span of gradients. It is the
covariance and the limit `z → 0`. The value on the diagonal is `M/z` for the response `M`
(e.response). -/
def MassPairing.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ), 2 ≤ n →
    ∀ U : (ι → Amb n) → ℝ, ContDiff ℝ ∞ U → let ν := expLaw U
    IsProbabilityMeasure ν → let G := extGraph ℂ ν (fun _ => 1) 0
    ∀ (g f : FormSp ℂ ν 0) (Dg Df : FormSp ℂ ν 1),
      WithLp.toLp 2 (g, Dg) ∈ G → WithLp.toLp 2 (f, Df) ∈ G →
      (∀ z : ℝ, 0 < z → massPairing ν z g f = ((z⁻¹ : ℝ) : ℂ) * ⟪Dg,
        (minPair (F := PairSp ℂ ν 0) (hodgeGraph ℂ ν (fun _ => (√z)⁻¹) 0) Df).fst⟫_ℂ) ∧
      (∃ W, (∃ u, WithLp.toLp 2 (u, W) ∈ G) ∧
        Bg.GraphAdjoint G W (f - ⟪funCls ν fun _ => (1 : ℂ), f⟫_ℂ • funCls ν fun _ => (1 : ℂ)) ∧
        massPairing ν 0 g f = ⟪Dg, W⟫_ℂ) ∧
      Tendsto (fun z => massPairing ν z g f) (𝓝[>] 0) (𝓝 (massPairing ν 0 g f)) ∧
      ∀ X : Config ι n → ℂ, f = funCls ν X → MemLp X 2 ν → ∀ z : ℝ, 0 < z →
        responseMin ν X z = z * (massPairing ν z f f).re

end SigmaModel.FormCalc
