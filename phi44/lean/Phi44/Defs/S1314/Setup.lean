module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.S1314.Corrector
public import Mathlib.Topology.Order.Basic

/-!
# The setup of Sections 13 and 14, the tuned tori and the critical flow (paper, lines 79–119, 398–449, 4442–4445, 5062)

`TunedSetup`, `TunedFlow` and `TunedFlowExists.Stmt` are defined, unchanged, in `Defs/S9/TunedFlow.lean`;
this file imports them and adds `dynInverseMobility`.

**The setup.** Line 4371: "Throughout, `g` is sufficiently small and `b`, chosen after `κ`, is so large that `K₀ ≤ b^κ`." The
numbers fixed before `g` that the statements of Sections 13–14 mention are, in order: the power `κ` of
Hypothesis 12.6 (line 4207, fixed before `b`), the odd `b`, `θ`, the even ratio `Q = L/ℓ_M` with `Q² ≥ b²/θ`, the band constant
`C̄` and the wall `K'` of the tuned mass (Theorem 8.15). `TunedSetup` collects them; `TunedSetup.Eventually P` says
that `P` holds for every choice made in this order, each "sufficiently small (large) depending on the earlier ones": the order
and the nested `∀ᶠ` form of `ResponseStep.Stmt` and of the statements of Sections 8 and 9, so that their statements combine with
these ones without reordering. The other constants of Section 7.2 (`ϱ`, `γ`, `δ`, `Λ`, `ϱ'`, `Λ'`, `ς`) do not occur in any object
of the statements (the tuned mass depends on `b, Q, M, θ, g, C̄, K'` only); as in `ResponseStep.Stmt`, they are fixed inside the proofs.
A finite conjunction of such statements is again one, so all statements of Sections 13–14 hold for one common setup, as in the
paper. The constants that the paper chooses inside the proofs (the response constants, the induction lags `k` and amplitudes
`D` of Theorems 12.10 and 13.5) do not appear in the statements.

**The tuned torus of depth `M`** (line 445): side `L = Q b^M`, the stop `(M, θ)`, a tuned mass `λ_M` (`IsTunedMass` of
Theorem 8.15). Its spins have the law `torusGibbs L λ_M g`, the level `j` the law `levelLaw`, the couplings
`g_j^{(M)}` are coordinates of `H_j` with the mass `t_j = θb^{2(j-M)}` (`IsFlowCoords`, Definition 8.1).

**The critical flow** (Proposition 9.5): `g_m = lim_{M→∞} g_m^{(M)}` and `ν_m`. By design (no object chosen by a
property, no `limUnder`), the tuned masses, the coordinates and the limits are the fields of `TunedFlow D g`, with their
defining properties as fields; every statement quantifies over all `T : TunedFlow D g`, and `TunedFlowExists.Stmt` states that
there is one. The structure itself is not unique (`lam 0`, `coup M j` for `j > M` are unconstrained); its
values at `M ≥ 1`, `j ≤ M` and its limits are, and no statement reads the other values.

**The inverse mobility of the dynamics** (Theorem 13.11, line 4887): `η_∞^{-1} := lim_{R→∞} α_R(0)`. As `α_R(0)` increases in
`R` (Theorem 13.11), it is `sup_R α_R(0)` (`dynInverseMobility`); Theorem 13.11 states the convergence. By
`Phi44.MobilityEqLimit.Stmt` it is `(criticalMobility g)⁻¹`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace Phi44

/-- `η_∞^{-1} = lim_{R→∞} α_R(0)` for a solution of the critical dynamics (Theorem 13.11, line 4887), written as the
supremum `sup_{R>0} α_R(0)` (no choice of a limit); Theorem 13.11 states that `α_R(0)` increases to it. -/
def dynInverseMobility {Ω : Type*} [MeasurableSpace Ω] (φ : ℝ → Ω → Field) (P : Measure Ω) : ℝ :=
  ⨆ R : Set.Ioi (0 : ℝ), alphaSymbol φ P R 0

end Phi44
