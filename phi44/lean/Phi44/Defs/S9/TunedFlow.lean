module

public import Phi44.Defs.S8b.Waves
public import Mathlib.Topology.Order.Basic

/-!
# The tuned tori and the critical flow (paper, lines 398–449, 2356, 2908, 4442–4445)

Moved verbatim from `S1314/Defs/Setup.lean` (the one object of Sections 9–14 for the tuned tori and the
critical flow), with the same names; the explanations are those of the module docstring of that file, repeated here.

**The setup.** Line 4371: "Throughout, `g` is sufficiently small and `b`, chosen after `κ`, is so large that `K₀ ≤ b^κ`." The
numbers fixed before `g` are, in order: the power `κ` of Hypothesis 12.6 (line 4207, fixed before
`b`), the odd `b`, `θ`, the even ratio `Q = L/ℓ_M` with `Q² ≥ b²/θ`, the band constant `C̄` and the wall `K'` of the tuned mass
(Theorem 8.15). `TunedSetup` collects them; `TunedSetup.Eventually P` says that `P` holds for every choice made in
this order, each "sufficiently small (large) depending on the earlier ones". The other constants of Section 7.2 (`ϱ`, `γ`, `δ`,
`Λ`, `ϱ'`, `Λ'`, `ς`) do not occur in any object of the statements (the tuned mass depends on `b, Q, M, θ, g, C̄, K'` only).

**The tuned torus of depth `M`** (line 445): side `L = Q b^M`, the stop `(M, θ)`, a tuned mass `λ_M` (`IsTunedMass`,
Theorem 8.15). Its spins have the law `torusGibbs L λ_M g`, the level `j` the law `levelLaw`, the couplings `g_j^{(M)}` are
coordinates of `H_j` with the mass `t_j = θb^{2(j-M)}` (`IsFlowCoords`, Definition 8.1).

**The critical flow** (Proposition 9.5): `g_m = lim_{M→∞} g_m^{(M)}` and `ν_m`. By design (no object chosen by a
property, no `limUnder`), the tuned masses, the coordinates and the limits are the fields of `TunedFlow D g`, with their
defining properties as fields; every statement quantifies over all `T : TunedFlow D g`, and `TunedFlowExists.Stmt` states that
there is one.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology

namespace Phi44

/-- The numbers fixed before `g` in Sections 13 and 14 (module docstring). -/
structure TunedSetup where
  /-- The power `κ` of Hypothesis 12.6 (line 4207). -/
  kap : ℝ
  /-- The odd integer `b`. -/
  b : ℕ
  /-- The number `θ` of the stop `(M, θ)` of the tuned tori. -/
  θ : ℝ
  /-- The even ratio `Q = L/ℓ_M`. -/
  Q : ℕ
  /-- The band constant `C̄` of the tuned mass (Theorem 8.15). -/
  Cbar : ℝ
  /-- The wall `K'` of the tuned mass (Theorem 8.15). -/
  K' : ℝ
  b_pos : 0 < b
  Q_pos : 0 < Q

namespace TunedSetup

/-- `P` holds for every setup chosen in the order of the paper, each number sufficiently small (large) depending on the
earlier ones (module docstring): the order of `ResponseStep.Stmt`: `κ`, `b`, `θ`, `Q`, `C̄`, `K'`. -/
def Eventually (P : TunedSetup → Prop) : Prop :=
  ∀ᶠ kap in 𝓝[>] (0 : ℝ),
  ∀ᶠ b : ℕ in atTop, ∀ hb : 0 < b, Odd b →
  ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ Q : ℕ, ∀ hQ : 0 < Q, IsDepthRatio b θ Q →
  ∀ᶠ Cbar in atTop, ∀ᶠ K' in atTop,
    P ⟨kap, b, θ, Q, Cbar, K', hb, hQ⟩

variable (D : TunedSetup)

instance : NeZero D.b := ⟨D.b_pos.ne'⟩

instance : NeZero D.Q := ⟨D.Q_pos.ne'⟩

/-- `ℓ_j = b^j` (line 148). -/
def ell (j : ℕ) : ℝ := (D.b : ℝ) ^ j

/-- The side `L = Q b^M` of the tuned torus of depth `M`. -/
def side (M : ℕ) : ℕ := levelSide D.Q D.b M 0

/-- The side `L/ℓ_j` of the level `j` of the torus of depth `M`. -/
def levSide (M j : ℕ) : ℕ := levelSide D.Q D.b M j

instance (M : ℕ) : NeZero (D.side M) := by unfold side; infer_instance

instance (M j : ℕ) : NeZero (D.levSide M j) := by unfold levSide; infer_instance

end TunedSetup

/-- **The tuned tori and the critical flow at the coupling `g`** (lines 445, 2356, 2908), as data with their defining
properties (no object is chosen by a property; every statement quantifies over all `T : TunedFlow D g`).
* `lam M`: a tuned mass `λ_M` of the torus of depth `M ≥ 1` (line 2356), `IsTunedMass` (Theorem 8.15 asserts that
  it exists and is unique);
* `nu M j`, `coup M j`: the coordinates `ν_j`, `g_j` of `H_j` with mass `t_j = θb^{2(j-M)}` on that torus (Definition 8.1,
  line 1687; `IsFlowCoords` at the levels `j ≤ M` and the mass `{λ_M}`, with some `r_j`; unique by Theorem 8.15).
  `r_j` is not a field: no statement of Sections 13–14 uses it;
* `critNu m`, `critG m`: the limits as `M → ∞` (Proposition 9.5, "denoted by the same letters").
The properties determine all fields at `M ≥ 1` (uniqueness in Theorem 8.15 and Definition 8.1, uniqueness of limits); `lam 0`
etc. are unconstrained and never used. Existence: `TunedFlowExists.Stmt`. -/
structure TunedFlow (D : TunedSetup) (g : ℝ) where
  lam : ℕ → ℝ
  isTunedMass : ∀ M, 1 ≤ M → IsTunedMass D.b D.Q M D.θ g D.Cbar D.K' (lam M)
  nu : ℕ → ℕ → ℝ
  coup : ℕ → ℕ → ℝ
  isFlowCoords : ∀ M, 1 ≤ M → ∃ r : ℕ → ℝ → ℝ,
    IsFlowCoords D.b D.Q M D.θ g (schedAt D.b M D.θ) M {lam M} (fun j _ => nu M j) r (fun j _ => coup M j)
  critNu : ℕ → ℝ
  critG : ℕ → ℝ
  tendsto_nu : ∀ m, Tendsto (fun M => nu M m) atTop (𝓝 (critNu m))
  tendsto_coup : ∀ m, Tendsto (fun M => coup M m) atTop (𝓝 (critG m))

namespace TunedFlow

variable {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)

/-- The law of the spins on the tuned torus of depth `M`: the Gibbs measure at the tuned mass (`= spinLaw`). -/
def gibbs (M : ℕ) : Measure (TorusField (D.side M)) := torusGibbs (D.side M) (T.lam M) g

/-- The law of `φ_j` on the tuned torus of depth `M` (`levelLaw`). -/
def law (M j : ℕ) : Measure (TorusField (D.levSide M j)) := levelLaw D.b D.Q M (T.lam M) g j

end TunedFlow

/-- **Background (existence of the tuned data)**: in the setup, for `g` small there is a `TunedFlow D g`. From Theorem 8.15
(existence of the tuned mass and of the coordinates at every level `j ≤ M`, which `IsTunedMass` contains) and
Proposition 9.5 (convergence of `ν_m`, `g_m` as `M → ∞`). It makes the statements of Sections 13–14, which
quantify over `T : TunedFlow D g`, non-vacuous. -/
def TunedFlowExists.Stmt : Prop :=
  TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), Nonempty (TunedFlow D g)

end Phi44
