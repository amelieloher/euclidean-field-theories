module

public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Order
public import YMFlow.M1.Defs.Joint
public import YMFlow.M1.Statements.Step

/-!
# Statements 6.11, 6.13, 6.14, 6.15 and 7.1 of the working note for M1

`Interpolation.Stmt` is 6.11 (s:interpolation), `Fe.Stmt` is 6.13 (s:fe), `PolyZero.Stmt` is 6.14
(s:polyzero), `Hessian.Stmt` is 6.15 (s:hessian), `Forms.Stmt` is 7.1 (s:forms). Constants in the
order (`N`, `ε`, `K`, fixed objects `c₁`, `χ₀`, `H`, parameters, existential
constants and thresholds, flow, level, objects). Nothing here is proved.

Auxiliary definitions (`zeroTree`, the fine field with its tree links set to zero, is in Defs/Common,
since 6.10 uses it too; `LocalVar.val` and `localEval`, the value of a local polynomial at
a fine and a coarse Lie field, are in Defs/Common, since 8.2 uses them too):
* `InterpHyp`, `interpDiv` (6.11): the hypothesis of 6.11 on `f`, and `∂_{e'}f_{[e]} = Σ_a ⟨X_a, ∂_{e',X_a}f_{[e]}⟩`;
* `fineDist` (6.13): the distance `r_e` of a fine link from `b𝒴`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Auxiliary definitions -/

/-- The hypothesis of Statement 6.11 on `f` (note:1587): for every coarse field `B`, `f(·, B)` is `C²`
on the space of the fine coordinates outside `𝒯` (read through `zeroTree`), and `f(·, B)` and its
first and second derivatives are bounded by a polynomial in `1 + |A|` on the fields which vanish on
`𝒯` (`|A|` the largest norm of a component, the sup norm of the finite product). The polynomial may
depend on `B`. -/
def InterpHyp {K : Construction N ε} (F : Flow K) (m : ℕ)
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ) : Prop :=
  ∀ B : Field (Torus (F.side (m + 1))) (Lie N),
    ContDiff ℝ 2 (fun A => f (zeroTree K.b A) B) ∧
    ∃ (C : ℝ) (q : ℕ), ∀ A : Field (Torus (F.side m)) (Lie N), (∀ e, inTreeT K.b e → A e = 0) →
      |f A B| ≤ C * (1 + ‖A‖) ^ q ∧
      ‖fderiv ℝ (fun A' => f (zeroTree K.b A') B) A‖ ≤ C * (1 + ‖A‖) ^ q ∧
      ‖iteratedFDeriv ℝ 2 (fun A' => f (zeroTree K.b A') B) A‖ ≤ C * (1 + ‖A‖) ^ q

/-- `∂_{e'}f_{[e]}(A, B) = Σ_a ⟨X_a, ∂_{e',X_a} f_{[e]}(A, B)⟩` (note, 6.11: "for the `su`-valued
function `f_{[e]}`, `∂_{e'}f_{[e]}` stands for `Σ_a⟨X_a, ∂_{e',X_a}f_{[e]}⟩` with an orthonormal
basis"), with the basis `lieBasis` and the derivative of `X ↦ f_{[e]}(A + X 1_{e'}, B)` at `0`. -/
def interpDiv {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (e e' : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N))
    (B : Field (Torus (F.side (m + 1))) (Lie N)) : ℝ :=
  ∑ a, inner ℝ (lieBasis N a)
    (fderiv ℝ (fun X : Lie N => F.interpGrad m hm1 f e (A + atLink e' X) B) 0 (lieBasis N a))

/-- The distance `r_e = min_{y ∈ 𝒴} |x - by|` of a fine link `e = (x, i)` from `b𝒴` in the fine lattice
(note, 6.13; the formula of `LocalVar.dist`). -/
def fineDist {b : ℕ} {Lc Lf : ℕ+} (h : (Lf : ℕ) = b * Lc) (𝒴 : Finset (Pt (Torus Lc)))
    (e : Link (Torus Lf)) : ℕ :=
  ((𝒴.image fun y => pdist e.1 (coarsePt h y)).min).untopD 0

/-! ## Statement 6.11 -/

namespace Interpolation

/-- **Statement 6.11** (s:interpolation, note:1585-1598). Whenever `U_{m+1}` is defined, for every real
`f` of a fine and a coarse Lie field with `InterpHyp`, every fine field `A` which vanishes on `𝒯` and
every coarse field `B`:
* for free links `e, e'`, `X ↦ f_{[e]}(A + X 1_{e'}, B)` is differentiable at `0` (note:1597,
  "Differentiating `f_{[e]}` in `A_{e'}` under the two integrals"), so `interpDiv` is a genuine
  derivative;
* (e.interpolation): `f(A,B) - E[f(J^ΛB + Z^Λ, B)] = Σ_{e∉𝒯} ⟨(A - J^ΛB)_e, f_{[e]}(A,B)⟩ -
  Σ_{e,e'∉𝒯} Γ^Λ(e,e') ∂_{e'}f_{[e]}(A,B)`, with `f_{[e]}` = `F.interpGrad` and the expectation over
  `Z^Λ` = `F.ZExp`.
The sums run over the free links (`FreeT`), as the note says. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ),
    InterpHyp F m f →
    ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
      (∀ e, inTreeT K.b e → A e = 0) →
      (∀ e e' : FreeT K.b (F.side m),
        DifferentiableAt ℝ (fun X : Lie N => F.interpGrad m hm1 f e.1 (A + atLink e'.1 X) B) 0) ∧
      f A B - F.ZExp m hm1 f B =
        (∑ e : FreeT K.b (F.side m), inner ℝ ((A - F.JL m hm1 B) e.1) (F.interpGrad m hm1 f e.1 A B)) -
          ∑ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m),
            F.GammaL m hm1 e.1 e'.1 * interpDiv F m hm1 f e.1 e'.1 A B

end Interpolation

/-! ## Statement 6.13 -/

namespace Fe

/-- **Statement 6.13** (s:fe, note:1608-1621). For every integer `d ≥ 0` there is `C(d)` (`Cgauss`), and
for every real `D ≥ 6` there is `C(D, d)`, depending only on the construction, `D` and `d` (not on `ν`,
`c₁`, `χ₀`), such that in every setting of Definition 6.6 (with `α = β_m`), for every `ν > 0`, admissible
set `𝒴` (Definition 6.12) and polynomial `f` of degree at most `d` which is local at `𝒴` with rate `ν`,
read as the function `localEval f` of `(A, B)`:
* `f` satisfies the hypothesis of 6.11 (`InterpHyp`: "`f` and its derivatives grow at most
  polynomially");
* for every fine link `e ∉ 𝒯`, with `r_e = fineDist` and `F_e := C (log α)^{(2D+8)d} e^{-ν r_e}`:
  each component `⟨t_a, f_{[e]}⟩` is a local polynomial in the coordinates of `A` (off `𝒯`) and `B`
  `f_{[e]}` is jointly Borel in `(A, B)` and `C^∞` in `A`, and at all fields
  with `A = 0` on `𝒯` and
  `|A|, |B| ≤ 2(log α)^{2D+7}`, `|f_{[e]}| ≤ F_e` and, for every `e' ∉ 𝒯`, the derivative of
  `X ↦ f_{[e]}(A + X 1_{e'}, B)` exists and has operator norm at most `F_e` (the note's bound on the
  supremum `F_e`). The regularity is what 6.14's proof needs to apply 6.10 (`Byparts.FunHyp`) to the
  components `⟨X_a, f_{[e]}⟩`;
* for every coarse field `B` with `|B| ≤ r`: `|E[f(J^ΛB + Z^Λ, B)]| ≤ C(d) (1 + r)^d`, with the
  constant `C(d)` chosen before `D`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ d : ℕ, ∃ Cgauss : ℝ, ∀ (D : ℝ), 6 ≤ D → ∃ C : ℝ, ∀ (ν : ℝ), 0 < ν →
    ∀ (c₁ : ℝ) (χ₀ : ℝ → ℝ) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
      (S : EventSetting F m hm1 c₁ χ₀ D) (𝒴 : Finset (Pt (Torus (F.side (m + 1)))))
      (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ),
      AdmissibleCentres S.o S.RY (F.βs m) 𝒴 → f.totalDegree ≤ d →
      IsLocalAt (F.side_succ hm1) f 𝒴 ν →
      InterpHyp F m (localEval f) ∧
      (∀ e : Link (Torus (F.side m)), ¬ inTreeT K.b e →
        (∀ a : LieIdx N,
          ∃ q : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ,
            ∀ A B, inner ℝ (lieBasis N a) (F.interpGrad m hm1 (localEval f) e A B) =
              localEval q A B) ∧
        Measurable (fun p : Field (Torus (F.side m)) (Lie N) × Field (Torus (F.side (m + 1))) (Lie N) =>
          F.interpGrad m hm1 (localEval f) e p.1 p.2) ∧
        (∀ B, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun A => F.interpGrad m hm1 (localEval f) e A B)) ∧
        ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
          (∀ e'', inTreeT K.b e'' → A e'' = 0) →
          (∀ e'', ‖A e''‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
          (∀ f', ‖B f'‖ ≤ 2 * Real.log (F.βs m) ^ (2 * D + 7)) →
          ‖F.interpGrad m hm1 (localEval f) e A B‖ ≤
              C * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
                Real.exp (-(ν * fineDist (F.side_succ hm1) 𝒴 e)) ∧
          ∀ e' : Link (Torus (F.side m)), ¬ inTreeT K.b e' →
            DifferentiableAt ℝ (fun X : Lie N => F.interpGrad m hm1 (localEval f) e (A + atLink e' X) B) 0 ∧
            ‖fderiv ℝ (fun X : Lie N => F.interpGrad m hm1 (localEval f) e (A + atLink e' X) B) 0‖ ≤
              C * Real.log (F.βs m) ^ ((2 * D + 8) * d) *
                Real.exp (-(ν * fineDist (F.side_succ hm1) 𝒴 e))) ∧
      ∀ (B : Field (Torus (F.side (m + 1))) (Lie N)) (r : ℝ), 0 ≤ r → (∀ f', ‖B f'‖ ≤ r) →
        |F.ZExp m hm1 (localEval f) B| ≤ Cgauss * (1 + r) ^ d

end Fe

/-! ## Statement 6.14 -/

namespace PolyZero

/-- **Statement 6.14, the second claim** (note:1627): for `c₁`, `χ₀`, `D ≥ 6` there is `A₀ ≥ 3` such
that in every setting of Definition 6.6 with `α = β_m ≥ A₀`,
`‖⟨1⟩ - 1‖_{1,𝒰} ≤ exp((log α)^D - (log α)^{D+1})`. -/
def PartOne (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ → ∀ D : ℝ, 6 ≤ D →
    ∃ A₀ : ℝ, 3 ≤ A₀ ∧
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
      A₀ ≤ F.βs m →
      S.norm1U (fun V => S.avg (fun _ _ => (1 : ℝ)) V - 1) ≤
        ENNReal.ofReal (Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1)))

/-- **Statement 6.14, the first claim** (note:1625-1627): for `c₁`, `χ₀`, `D ≥ 6`, `ν > 0`, an integer
`d ≥ 0` and `ε₁ > 0` there is `A₀ ≥ 3`, uniform in `f`, `𝒴`, the cube, the event, the gauge and the
flow, such that in every setting of Definition 6.6 with `α = β_m ≥ A₀`, for every admissible `𝒴` and
every polynomial `f` of degree at most `d` local at `𝒴` with rate `ν`:
`‖⟨f⟩ - E[f(J^ΛB + Z^Λ, B)]‖_{1,𝒰} ≤ α^{-1/2+ε₁}`, where `B = B(V)` and the expectation is over
`Z^Λ` for the given `B` (`F.ZExp`). -/
def PartPoly (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ → ∀ D : ℝ, 6 ≤ D →
    ∀ ν : ℝ, 0 < ν → ∀ d : ℕ, ∀ ε₁ : ℝ, 0 < ε₁ → ∃ A₀ : ℝ, 3 ≤ A₀ ∧
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D)
      (𝒴 : Finset (Pt (Torus (F.side (m + 1)))))
      (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ),
      A₀ ≤ F.βs m → AdmissibleCentres S.o S.RY (F.βs m) 𝒴 → f.totalDegree ≤ d →
      IsLocalAt (F.side_succ hm1) f 𝒴 ν →
      S.norm1U (fun V => S.avg (localEval f) V - F.ZExp m hm1 (localEval f) (S.Bfld V)) ≤
        ENNReal.ofReal (F.βs m ^ (-(1 / 2 : ℝ) + ε₁))

/-- **Statement 6.14** (s:polyzero, note:1623-1643). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := PartPoly N ε K ∧ PartOne N ε K

end PolyZero

/-! ## Statement 6.15 -/

namespace Hessian

/-- `L_1, L_2` of Statement 6.15: `∂_{e_i,X_i}Y^s` in the coarse variable, at `(A, B)`. -/
def scoreL {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (H : HaarChart N)
    (s : ℝ) (e : Link (Torus (F.side (m + 1)))) (X : Lie N)
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)) : ℝ :=
  dirDeriv (fun B' => F.Ys m hm1 H s A B') B ![e] ![X]

/-- `L_{12}` of Statement 6.15: `∂_{e_1,X_1}∂_{e_2,X_2}Y^s` in the coarse variable, at `(A, B)` (two
parameters in the same argument if `e_1 = e_2`). -/
def scoreL2 {K : Construction N ε} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (H : HaarChart N)
    (s : ℝ) (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X₁ X₂ : Lie N)
    (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)) : ℝ :=
  dirDeriv (fun B' => F.Ys m hm1 H s A B') B ![e₁, e₂] ![X₁, X₂]

/-- **Statement 6.15** (s:hessian, note:1645-1672). For `c₁`, `χ₀`, the chart `H` and `D ≥ 6` there is
`A₀ ≥ 3` such that in every setting of Definition 6.6 with `α = β_m ≥ A₀`, `s = α^{-1/2}`, for coarse
links `e_1, e_2` with `|e_i - o| ≤ (log α)^4` and `|X_i| ≤ 1`:
* on `𝒰`, `V(B) = g U_{m+1}` (`S.Vof (S.Bfld V) V = g(V)V`);
* on `𝒰`, where `χ ≠ 0` the fine field `A` lies in the chart domain of `Y^s` (`YsDomain`: `A = 0` on
  `𝒯` and `|sA_e| < r₀`), so the scores `L_i`, `L_{12}` are those of the note;
* on `𝒰`, `h(B') = H_{m+1}(V(B'))` is `C²` at `B' = B` along the slice of `e_1, e_2` (proved in Step 1
  of the note's proof by differentiation under the integral; makes `∂_1∂_2h(B)` a genuine
  derivative);
* `‖∂_1∂_2h(B) - (⟨L_{12}⟩ - ⟨L_1L_2⟩ + ⟨L_1⟩⟨L_2⟩)‖_{1,𝒰} ≤ α² exp((log α)^D - (log α)^{D+1})`.
`⟨·⟩` is `S.avg`; `L_i`, `L_{12}` are taken at `(A, B)` with the chart `H` (they do not depend on it:
the chart enters `Y^s` only through the fine variable). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ χ₀ : ℝ → ℝ, CutoffSpec χ₀ → ∀ H : HaarChart N,
    ∀ D : ℝ, 6 ≤ D → ∃ A₀ : ℝ, 3 ≤ A₀ ∧
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
      A₀ ≤ F.βs m →
      (∀ V ∈ S.𝒰, S.Vof (S.Bfld V) V = gaugeAct (S.g V) V) ∧
      (∀ V ∈ S.𝒰, ∀ U, S.chi U V ≠ 0 → F.YsDomain m H S.s (S.Afld U V)) ∧
      ∀ (e₁ e₂ : Link (Torus (F.side (m + 1)))) (X₁ X₂ : Lie N),
        (pdist e₁.1 S.o : ℝ) ≤ Real.log (F.βs m) ^ 4 → (pdist e₂.1 S.o : ℝ) ≤ Real.log (F.βs m) ^ 4 →
        ‖X₁‖ ≤ 1 → ‖X₂‖ ≤ 1 →
        (∀ V ∈ S.𝒰, ContDiffAt ℝ 2 (fun t : Fin 2 → ℝ =>
          S.hOf (S.Bfld V + ∑ i, t i • atLink (![e₁, e₂] i) (![X₁, X₂] i)) V) 0) ∧
        S.norm1U (fun V =>
          dirDeriv (fun B' => S.hOf B' V) (S.Bfld V) ![e₁, e₂] ![X₁, X₂] -
            (S.avg (scoreL2 F m hm1 H S.s e₁ e₂ X₁ X₂) V -
              S.avg (fun A B => scoreL F m hm1 H S.s e₁ X₁ A B * scoreL F m hm1 H S.s e₂ X₂ A B) V +
              S.avg (scoreL F m hm1 H S.s e₁ X₁) V * S.avg (scoreL F m hm1 H S.s e₂ X₂) V)) ≤
          ENNReal.ofReal (F.βs m ^ 2 *
            Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1)))

end Hessian

/-! ## Statement 7.1 -/

namespace Forms

/-- The properties of part (i) of Statement 7.1 for one kernel with the constants `η₁`, `ν₁`: (e.class)
(with symmetry and translation invariance), the cubic bound `|K̂(k) - K̂₀(k)| ≤ η₁⁻¹|k|³` for real `k`,
invariance under the symmetries of `ℤ⁴` and the Maxwell coefficient one. Invariance under conjugation
by constants is automatic for a real kernel. -/
def ClassI (η₁ ν₁ : ℝ) (Kf : Kern) : Prop :=
  InClass η₁ ν₁ Kf ∧ (∀ k : Dir → ℝ, mnorm (Kf.symbolK k - symbolK0 k) ≤ η₁⁻¹ * kEuc k ^ 3) ∧
    Kf.SymInv ∧ Kf.HasMaxwell 1

/-- **Statement 7.1** (s:forms, note:1726-1751). There are `η₁ ∈ (0,1]` and `ν₁, c₀ > 0`, depending only
on the construction, such that
* (i) `K_m` (`Kseq K.params m`) for every `m ≥ 0`, and `K̃_m` (`F.Kt m hm`) for every flow and defined
  level, have the properties `ClassI η₁ ν₁`;
and for every `ε₁ ∈ (0, 1/4)` there is `C(ε₁)` (one constant for (ii)-(iv)) such that for every flow:
* (ii) if `U_{m+1}` is defined, `‖K̃_{m+1} - (K̃_m)'‖_(4) ≤ C β_m^{-1/2+ε₁}`;
* (iii) if `U_m` is defined, `|(K̃_m - K_m)(e,e')| ≤ C min{β_m^{-1/2+ε₁}, e^{-c₀|e-e'|}}`;
* (iv) if `U_m` is defined, `‖K̃_m - K_m‖_{ν_ε} ≤ C β_m^{-1/2+2ε₁}` with `ν_ε = min{ν₁, c₀ε₁}`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ η₁ ν₁ c₀ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧ 0 < ν₁ ∧ 0 < c₀ ∧
    (∀ m : ℕ, ClassI η₁ ν₁ (Kseq K.params m)) ∧
    (∀ (F : Flow K) (m : ℕ) (hm : F.Def m), ClassI η₁ ν₁ (F.Kt m hm)) ∧
    ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < 1 / 4 → ∃ C : ℝ,
      (∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
        (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params).norm4 ≤
          ENNReal.ofReal (C * F.βs m ^ (-(1 / 2 : ℝ) + ε₁))) ∧
      (∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (e e' : Link ℤ),
        |(F.Kt m hm - Kseq K.params m) e e'| ≤
          C * min (F.βs m ^ (-(1 / 2 : ℝ) + ε₁)) (Real.exp (-(c₀ * ldist e e')))) ∧
      ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
        (F.Kt m hm - Kseq K.params m).wnorm (min ν₁ (c₀ * ε₁)) ≤
          ENNReal.ofReal (C * F.βs m ^ (-(1 / 2 : ℝ) + 2 * ε₁))

end Forms

end YMFlow
