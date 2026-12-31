module

public import YMFlow.M456.Statements.Common

/-!
# M5: Lemma 13.1 (l.localmatrix) and Theorem D (t.typical)

`YMFlow.M456.LocalMatrix.Stmt` (13:11-19, proof 13:21-54) and `YMFlow.M456.TheoremD.Stmt` (01:176-182, proof
13:56-75), the θ-form of Theorem D; its root `RootM5.Stmt` is composed in `Roots.lean`.
-/

@[expose] public section

noncomputable section

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

namespace M456

namespace LocalMatrix

/-- **Lemma 13.1 (l.localmatrix)** (13:11-19), (e.farterms). Clause map:
* "In this section … the constants $c$ and~$C$ depend only on~$N$" (13:6) → `∃ c C` before the flow (they may
  depend on the construction, as everywhere);
* "Let $U_m$ be defined, let $S_m=\alpha W+E$ be the decomposition of Definition d.admissible for~$H_m$"
  → `∀ F m (hm : F.Def m)`, `S_m` the M1 `Flow.S`, `α = β_m`;
* "let $K_m[U]$ be the transported periodic kernel of Section s.results" → `Flow.Ktransported`, with the
  stated `K.KmDomain` asserted (the condition under which it is the paper's matrix, `transportedKern`));
* "For every field~$U$ on the torus of~$U_m$ and every link~$e$ with initial point~$x$" → `∀ U e`, `x = e.1`;
* (e.farterms): `Σ_f |(Hess S_m(U) - αK_m[U])(e,f)| ≤ C + Cα Σ_p e^{-c dist(x,p)} |U(p)|` → the block norms
  (`matOpNorm` of `blockOf`, 13:6) of the matrix of the Hessian (`formMat` of `vHess`), `|U(p)|` the
  Core `absSU` of the holonomy, `dist(x,p)` the distance to the nearest vertex (`plaqVertDist`).
-/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  K.KmDomain ∧
  ∃ c C : ℝ, 0 < c ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N))
    (e : Link (Torus (F.side m))),
    ∑ f, matOpNorm (blockOf (formMat (vHess (F.S m hm) U) - F.βs m • F.Ktransported m U) e f) ≤
      C + C * F.βs m * ∑ p : Plaq (Torus (F.side m)),
        Real.exp (-(c * (plaqVertDist e.1 p : ℝ))) * absSU (hol U p)

end LocalMatrix

namespace TheoremD

/-- **Theorem D (t.typical)** (01:176-182) in the θ-form: for every two-loop number `θ`, Theorem D at the exit
data of `θ` (`Construction.TypicalAtTh`, the predicate `TypicalAt` with the exit setting of `θ`) in the modular
form `M2.ModularPartTh` (for every constant `C_x > 0` of c.exit a floor above which it holds at every exit
data with the conclusions of c.exit). Its proof (13:56-75) reads Theorem B in the same form (M2
`TheoremB.Stmt`); `RootM5.Stmt` is Theorem D as printed (`51/121`), composed with M3's root. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ θ : ℝ, K.IsTwoLoopNumber θ → M2.ModularPartTh K θ (K.TypicalAtTh θ)

end TheoremD

end M456

end YMFlow
