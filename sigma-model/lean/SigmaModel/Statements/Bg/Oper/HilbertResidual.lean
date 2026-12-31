module

public import SigmaModel.Statements.Bg.Oper.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# b.hilbert-residual

* e.cost, u.model.cost-dual, p.cost.forms/ii: attainment, primal and dual squares and
  zero-penalty limit (L369–L378, L4730–L4749, L5353). The graph is the closed conditional d.
* e.cost.low and u.s1415.telescope: regularised filter, both derivative bounds and
  comparisons between penalties (L4792–L4796, L5935–L5969). The graph is that of d.
* u.model.response-dual, p.cost.forms/i, e.mass.pairing, u.s1415.pairingid:
  scalar minimum and polarisation (L415–L421, L4725–L4745, L6272–L6281, L6377–L6380).
  Apply to the gradient graph and to the graph on the closed span of gradients.
* e.mob.diff and e.scr.system: score comparison (L5425–L5428, L5752–L5761).
  The entering gradient is killed by d, and the scalar equation tests against its solution.
* e.scr.fix, x.s1415.norms: dual formula on the closed scalar or joint energy graph
  (L5816–L5825, L5895–L5900). x.s1415.pairenergy: linearity on the speed-weighted
  graph (L5735–L5740). b.fibred-l2 uses the pair on the integrated graph (L4752–L4755).
  b.cost-smooth uses uniqueness and coercivity on the fixed graph (L5869).

See exists_isResidual, score_le, bounds
and model/InfiniteH.lean (cost_at_infinity). The bound 1/4 is universal.
-/

@[expose] public section

open Filter RCLike
open scoped InnerProductSpace Topology

namespace SigmaModel.Bg

universe u v w x


variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Weak equation for the residual and the penalised adjoint trial. -/
structure HilbertResidual.IsResidual (G : Submodule 𝕜 (WithLp 2 (E × F))) (μ : ℝ)
    (U Y : E) (T : F) : Prop where
  mem : WithLp.toLp 2 (Y, (μ : 𝕜) • T) ∈ G
  adj : GraphAdjoint G T (U - Y)

/-- Primal cost, including the infimum at penalty zero. -/
noncomputable def HilbertResidual.cost (G : Submodule 𝕜 (WithLp 2 (E × F))) (μ : ℝ) (U : E) : ℝ :=
  sInf {c | ∃ T Z, GraphAdjoint G T Z ∧ c = ‖U - Z‖ ^ 2 + μ * ‖T‖ ^ 2}

/-- Dual functional. The graph norm uses the reciprocal penalty. -/
noncomputable def HilbertResidual.dual (μ : ℝ) (U : E) (w : WithLp 2 (E × F)) : ℝ :=
  2 * re ⟪U, w.fst⟫_𝕜 - ‖w.fst‖ ^ 2 - μ⁻¹ * ‖w.snd‖ ^ 2

open HilbertResidual

/-- Monotonicity and the zero-penalty limit in e.cost and u.model.cost-dual
(L369–L378, L4730–L4749, L5353). -/
def ResidualPenaltyLimit.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F : Type w) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (G : Submodule 𝕜 (WithLp 2 (E × F))),
    (∀ U (μ ν : ℝ), 0 ≤ μ → μ ≤ ν → cost G μ U ≤ cost G ν U) ∧
    (∀ U, Tendsto (fun μ : ℝ => cost G μ U) (𝓝[>] 0) (𝓝 (cost G 0 U)))

/-- The zero-penalty projection and value for e.cost and u.model.cost-dual (L369–L378). -/
def ResidualZeroProjection.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F : Type w) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (G : Submodule 𝕜 (WithLp 2 (E × F))),
    IsClosed (G : Set (WithLp 2 (E × F))) →
    ∀ U, ∃! Y : E, WithLp.toLp 2 (Y, (0 : F)) ∈ G ∧
      (∀ V : E, WithLp.toLp 2 (V, (0 : F)) ∈ G → ⟪U - Y, V⟫_𝕜 = 0) ∧
      cost G 0 U = ‖Y‖ ^ 2

/-- Bounded linear residual selection for x.s1415.pairenergy and b.cost-smooth
(L5735–L5740, L5869). -/
def ResidualOperator.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F : Type w) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (G : Submodule 𝕜 (WithLp 2 (E × F))),
    IsClosed (G : Set (WithLp 2 (E × F))) →
    ∀ μ : ℝ, 0 < μ → ∃ R : E →L[𝕜] WithLp 2 (E × F),
      ∀ U, IsResidual G μ U (R U).fst (R U).snd

/-- Unique residual at positive penalty for e.cost and p.cost.forms/ii (L4730–L4749). -/
def ResidualUnique.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F : Type w) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (G : Submodule 𝕜 (WithLp 2 (E × F))),
    IsClosed (G : Set (WithLp 2 (E × F))) →
    ∀ (μ : ℝ) (U : E), 0 < μ →
      ∃! p : E × F, IsResidual G μ U p.1 p.2

/-- The two values, contraction and universal 1/4 bound for e.cost.low, p.cost.forms/ii,
and u.s1415.telescope (L4730–L4749, L4792–L4796, L5935–L5969). -/
def ResidualValue.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F : Type w) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (G : Submodule 𝕜 (WithLp 2 (E × F))),
    ∀ (μ : ℝ) (U Y : E) (T : F), 0 < μ → IsResidual G μ U Y T →
      cost G μ U = re ⟪U, Y⟫_𝕜 ∧ cost G μ U = ‖Y‖ ^ 2 + μ * ‖T‖ ^ 2 ∧
      ‖Y‖ ≤ ‖U‖ ∧ μ * ‖T‖ ^ 2 ≤ ‖U‖ ^ 2 / 4 ∧ ‖U - Y‖ ≤ ‖U‖ ∧
      (∀ ν : ℝ, 0 ≤ ν → cost G ν U ≤ ‖Y‖ ^ 2 + ν * ‖T‖ ^ 2)

/-- Primal and dual square identities for p.cost.forms, e.mass.pairing, e.scr.fix and
x.s1415.norms (L4725–L4749, L5816–L5825, L5895–L5900, L6272–L6281). -/
def ResidualSquares.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F : Type w) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (G : Submodule 𝕜 (WithLp 2 (E × F))),
    ∀ (μ : ℝ) (U Y : E) (T : F), 0 < μ → IsResidual G μ U Y T →
      (∀ w ∈ G, cost G μ U - dual (𝕜 := 𝕜) μ U w =
        ‖Y - w.fst‖ ^ 2 + μ⁻¹ * ‖(μ : 𝕜) • T - w.snd‖ ^ 2) ∧
      (∀ T' Z, GraphAdjoint G T' Z →
        ‖U - Z‖ ^ 2 + μ * ‖T'‖ ^ 2 - cost G μ U =
          ‖(U - Z) - Y‖ ^ 2 + μ * ‖T' - T‖ ^ 2)

/-- Score comparison for e.mob.diff and e.scr.system (L5425–L5428, L5752–L5761). -/
def ResidualScore.Stmt : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (E : Type v) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] (F : Type w) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] (G : Submodule 𝕜 (WithLp 2 (E × F))),
    ∀ (H : Type x) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      (μ : ℝ) (U Z Dg : E) (T : F) (w : WithLp 2 (E × F)) (g S δw : H),
      0 < μ → GraphAdjoint G T Z → w ∈ G → WithLp.toLp 2 (Dg, (0 : F)) ∈ G →
      re ⟪U, Dg⟫_𝕜 = re ⟪S, g⟫_𝕜 → re ⟪w.fst, Dg⟫_𝕜 = re ⟪δw, g⟫_𝕜 →
      re ⟪S, g⟫_𝕜 = μ * ‖g‖ ^ 2 + ‖Dg‖ ^ 2 →
      re ⟪S, g⟫_𝕜 ≤ ‖U - Z‖ ^ 2 + μ * ‖T‖ ^ 2 - dual (𝕜 := 𝕜) μ U w + μ⁻¹ * ‖δw‖ ^ 2

end SigmaModel.Bg
