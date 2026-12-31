module

public import YMFlow.M3.Statements.Common
public import YMFlow.Paper.Defs.AppBGraph2

/-!
# M3 statements, part of `Joint`: the successor of l.fieldenergy and x.vacuumgraphs

`FieldEnergy.Stmt` (`Joint.lean:34-39`) reads `F2AbsConv`, whose last clause is false for every
gauge condition (at `d = 0`, `m = 1`, `k = 0` its terms are `(𝒩𝒟(0))(φ,φ) = 1` at every internal gauge label), so the
statement holds only where none of its objects exists. The earlier files are not changed: `FieldEnergyS`
takes the place of `FieldEnergy` in the graph, with the successor `F2AbsConvS` (`Paper/Defs/AppBGraph2`), and the
new node x.vacuumgraphs states the claim of B:43 on which the proof of l.fieldenergy rests (B:75): on a torus,
`F_2(V)` is the sum of the values of the connected vacuum graphs of order `β^{-1}` (B:43 says it for every `h ≥ 2`;
the proof of l.fieldenergy reads only `F_2`, B:73-75).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace YMFlow.M3

variable {N : ℕ} {ε : ℝ}

namespace FieldEnergyS

/-- **l.fieldenergy** (B:59-62): "For every gauge condition, `a_{∞,2} = 2[t²]𝔉₂(t)`" — every gauge condition in the
sense of `IsGaugeCond` (AppBGraph, with the target representation as a parameter), every unit `X`, the Haar chart,
and the inverse `G0` at `t = 0` in the tree gauge, which `𝔉₂` uses for the lines (B:29). Flow of order `q ≥ 2`
(`W_{∞,h} = Fd.Winf h`). The sums of `𝔉₂` converge absolutely at every order (`F2AbsConvS`, B:57). The successor of
`FieldEnergy.Stmt`: the same statement with `F2AbsConvS` in place of `F2AbsConv`, whose last
clause also ran over the maps `σ` which are not traces of `logDetDerivZ`. `G0` exists by M2's l.criticalfield
(`IsInvExpZ`). The proof uses x.vacuumgraphs (B:43, B:75) and x.reproduction (B:45-53). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Fd : M2.PertFlow K q, ∀ (T : Type) (TT : ℕ+ → Type) (G : GaugeCond N T TT),
    IsGaugeCond K.b G → ∀ X : Lie N, ‖X‖ = 1 → ∀ H : HaarChart N,
    ∀ G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ, IsTreeInv0 K (Fd.Winf 0) X G0 →
      (∀ nt : ℕ, F2AbsConvS K (Fd.Winf 0) (Fd.Winf 1) (Fd.Winf 2) H X G.tgZ G.onZ G0 nt) ∧
      Fd.ainf 2 = 2 * frakF2 K (Fd.Winf 0) (Fd.Winf 1) (Fd.Winf 2) H X G.tgZ G.onZ G0 2

end FieldEnergyS

namespace VacuumGraphs

/-- **x.vacuumgraphs** (new node; B:19-43, the claim of B:43 at `h = 2`): on the coarse torus of side
`L_c`, for the coefficients `F_0, …, F_3` of Laplace's expansion of the actions `W_{∞,0}, W_{∞,1}, W_{∞,2}` of a flow
of order `q ≥ 2` (the predicate `IsLaplaceCoeffs`, which determines them near the flat field up to constants),
every gauge condition (`IsGaugeCond`; its kernels on the fine torus) and the Haar chart: there is a radius `c₀ > 0`
such that for every radius `0 < c' ≤ c₀` of the region of integration there is `c'' > 0` such that, up to a number
`κ` which does not depend on `V`, `F_2(V)` is the sum of the values of the connected vacuum graphs of order `β^{-1}`
(`graphSumT` at `h = 2`, B:41) at `U_* = U_*(V)`, the critical point in the region (`IsCriticalT`, l.criticalfield),
for every coarse field `V` with `|V_f| ≤ c''`. B:43 says this for every `h ≥ 2`; only `h = 2` is stated, the case
which the proof of l.fieldenergy uses (B:73-75: `D²F_2(1) = K_{𝔢^Λ}`; no node uses the `h = 3` graph identity). The lines
are `Π_𝔨𝒢^𝒯Π_𝔨*` (B:29), the vertices the derivatives at `A = 0` of `A ↦ Φ(exp(A)U_*, V)`, of `W_{∞,1}`, `W_{∞,2}` at
`exp(A)U_*`, of `-log 𝔥` and of `-log|det(𝔨_*𝒟(A))|` (B:39-41). The proof: the gauge-fixing change of variables
`(g,A) ↦ g exp(A)U_*` with its Haar density (B:21-27), the inverse on `ker 𝔨_*` (B:29-31), Laplace's method with
error `O(β^{-3})` (B:33) and Wick's rule (B:43). Used by l.fieldenergy (B:75). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (q : ℕ) (hq : 2 ≤ q) (Fd : M2.PertFlow K q),
    let W : Fin 3 → LocalAction N Fd.c Fd.Cj := fun h => Fd.Winf ⟨h, by omega⟩
    ∀ (Lc : ℕ+) (F : Fin 4 → Field (Torus Lc) (SU N) → ℝ), IsLaplaceCoeffs K W Lc F →
    ∀ (T : Type) (TT : ℕ+ → Type) (G : GaugeCond N T TT), IsGaugeCond K.b G → ∀ H : HaarChart N,
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c' : ℝ, 0 < c' → c' ≤ c₀ → ∃ c'' : ℝ, 0 < c'' ∧ ∃ κ : ℝ,
      ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ c'') →
      ∀ (Lf : ℕ+) (U : Field (Torus Lf) (SU N)), IsCriticalT K (W 0) c' V U →
        F 2 V = graphSumT K (W 0) (W 1) (W 2) H V U (G.tgT Lf) (G.onT Lf) 2 le_rfl + κ

end VacuumGraphs

end YMFlow.M3
