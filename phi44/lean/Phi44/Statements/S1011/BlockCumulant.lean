module

public import Phi44.Defs.S1011.Domains
public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.P1.Block

/-!
# Theorem 11.8 (`t.four2`, paper line 3763): the cumulant of a block
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Phi44

/-- The discrepancy `e_m = (ν_m/ν_∞)² g̃_m − g_m` of Theorem 11.8 (line 3765), with `g_m = T.critG m`, `ν_m = T.critNu m`
(the limits of Proposition 9.5, line 3760, fields of `T : TunedFlow D g`), `ν_∞ = stiffness g` (Part I;
`FlowStiffnessEq.Stmt` identifies it with `lim ν_m`) and `g̃_m = renormalizedCoupling g b m` (e.tildeg). -/
def blockDiscrepancy {D : TunedSetup} {g : ℝ} (T : TunedFlow D g) (m : ℕ) : ℝ :=
  (T.critNu m / stiffness g) ^ 2 * renormalizedCoupling g D.b m - T.critG m

/-- **Theorem 11.8** (`t.four2`, paper `phi44.tex` lines 3762–3768, proof 3698–3729, *Cumulant of a block*).

Paper: *Let `g` be sufficiently small. There is a level `m₀(g)` such that, at `λ_c` and for every `m ≥ m₀(g)`, the
discrepancy `e_m = (ν_m/ν_∞)²g̃_m − g_m` satisfies `|e_m| ≤ Cg_m²` and `|e_{m+1} − e_m| ≤ Cg_m³`.*

Form.
* Order: the setup of the tuned tori (`TunedSetup.Eventually`: `κ`, which nothing here uses, `b` large and odd, `θ` small,
  the even ratio `Q`, `C̄`, `K'` large; these fix the tuned tori whose limits are `g_m`, `ν_m`), then `C`, then `g` small, then
  `T`, then `m₀(g)`.
* `e_m` is `blockDiscrepancy T m`; the bounds hold for every `T : TunedFlow D g` (all have the same limits), and
  `TunedFlowExists.Stmt` makes this non-vacuous; the conclusions that do not involve `T` are outside the quantifier.
* No junk values in `g̃_m`, `ν_∞`, the critical law: the statement concludes `BlockIntegralIsFinitePositive`
  (the integrals defining `I` exist and `0 < I`: Step 3, line 3791: "this also shows that `0 < I < ∞`"),
  `CriticalFieldDefined g` (the critical law is the paper's), `StiffnessDefined g` (the limit defining `ν_∞` exists and is
  positive; from `FlowStiffnessEq.Stmt`), the integrability of `S_m⁴` under the critical law for every `m` (a polynomial in
  finitely many spins; Step 1 bounds `S_m` in `L⁶`), and, for every `T`, `ν_m → stiffness g` (so that `stiffness g` is the
  paper's `ν_∞ = lim ν_m` of line 3764). -/
def BlockCumulant.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
    BlockIntegralIsFinitePositive ∧ CriticalFieldDefined g ∧ StiffnessDefined g ∧
    (∀ m : ℕ, Integrable (fun φ => blockAverage D.b m φ ^ 4) (criticalLaw g)) ∧
    ∀ T : TunedFlow D g, Tendsto T.critNu atTop (𝓝 (stiffness g)) ∧
      ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        |blockDiscrepancy T m| ≤ C * T.critG m ^ 2 ∧
        |blockDiscrepancy T (m + 1) - blockDiscrepancy T m| ≤ C * T.critG m ^ 3

end Phi44
