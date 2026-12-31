module

public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Order
public import YMFlow.M1.Defs.Joint
public import YMFlow.M1.Statements.FlowBounds

/-!
# Statements 6.1, 6.3, 6.4, 6.5, 6.8 and 6.9 of the working note for M1

`KForm.Stmt` is 6.1 (s:kform), `PerRule.Stmt` is 6.3 (s:perrule; first written as a sample, moved here
from tests/SixStatements.lean without change), `Data.Stmt` is 6.4 (s:data, parts `PartA`-`PartE`), `Taylor.Stmt` is
6.5 (s:taylor), `SmallFine.Stmt` is 6.8 (s:smallfine), `Jensen.Stmt` is 6.9 (s:jensen). Constants in
the order: `N`, `ε`, the construction `K`, the fixed objects (`c₁` with
`LogRadius`, `χ₀` with `CutoffSpec`, the exponential chart `H : HaarChart N`), the parameters of the
statement, the existential constants (`c`, `C`, the threshold `A₀ ≥ 3` of "for large `α`",
note:163), then the flow, the level and the objects. Nothing here is proved.

The three auxiliary decompositions of M1SD (`Decomp.append`, `torusDecompOf`,
`LocalTerms.coverDecomp`) are in Defs/Common.lean.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Statement 6.1 -/

namespace KForm

/-- **Statement 6.1** (s:kform, note:1304-1313). There are `η₀ ∈ (0,1]` and `ν₀ > 0`, depending only on
the construction, such that for every flow and every defined level `m` (the last defined level
included) the form `K = K̃_m` (`F.Kt m hm`):
* satisfies (e.class) with `η₀`, `ν₀` (`InClass`, which contains symmetry and translation invariance);
* is invariant under the 384 symmetries of `ℤ⁴` fixing the origin (`SymInv`);
* has the Maxwell coefficient one (`HasMaxwell 1`);
* each coefficient of `K̃_m = D²W̃_m(1)` is a real multiple of `⟨·,·⟩`, the multiple being `K(e,e')`:
  `coverForm (F.Wterm m hm) 2 ![e, e'] ![X, X'] = K(e,e')⟨X,X'⟩` (the formal cover sum
  `Σ_{x∈ℤ⁴} Σ_Y a'_Y ∘ θ_x` of the normalized family `F.Wterm` of Statement 2.16).

The bridge between the Lean `Kt` (a point average of the scalar part of the admissible Hessian) and
the note's `K̃_m := D²W̃_m(1)` (note:448) is stated once, in Statement 2.16 (`Normal.Stmt`:
`F.Kt m hm = d.W.kernel`, `coverForm (F.Wterm m hm) 2 = d.W.hessian`, and the absolute convergence of
the coefficients in 2.16(b)); this statement cites it, and its own claim (by the commutant 2.10) is
that the Hessian is scalar.

Two additions, both proved in the note's proof and used by consumers: the uniform cubic
bound `|K̂(k) - K̂₀(k)| ≤ η₀⁻¹|k|³` for real `k` (note:1310, "Part (ii) gives ... `≤ C|k|³`"; needed by
7.1(i) and by the last clause of 4.9(ii)), and the vanishing on gradients (note:1310; needed to apply
Statement 4.6 to `K̃_m`, as 6.16 and 7.1(iii) do). `η₀` is decreased so that the cubic constant is
at most `η₀⁻¹`. Invariance under conjugation by constants is automatic for a real kernel. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ η₀ ν₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < ν₀ ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    InClass η₀ ν₀ (F.Kt m hm) ∧ (F.Kt m hm).SymInv ∧ (F.Kt m hm).HasMaxwell 1 ∧
    (∀ k : Dir → ℝ, mnorm ((F.Kt m hm).symbolK k - symbolK0 k) ≤ η₀⁻¹ * kEuc k ^ 3) ∧
    (F.Kt m hm).VanishesOnGrad ∧
    ∀ (e e' : Link ℤ) (X X' : Lie N), coverForm (F.Wterm m hm) 2 (by norm_num) ![e, e'] ![X, X'] =
      F.Kt m hm e e' * inner ℝ X X'

end KForm

/-! ## Statement 6.3 (s:perrule, note:1339-1342) -/

namespace PerRule

/-- Statement 6.3 (derivatives of a torus sum): for local terms `W` (Definition d.admissible(i)), a
torus of side `L`, links `e_1, …, e_{j+1}` of the torus (repeated links allowed), directions `X_i` and a
fixed link `e'_1` of `ℤ⁴` above `e_1`:
(a) at every torus field `U`, the derivative of `W^Λ` (Definition 2.7, `mixedDeriv`) is the sum over
the lifts `e'_2, …, e'_{j+1}` of the derivatives of the formal cover sum at `per U`, the sums converging
absolutely (`CoverFibreSummable`: on each fibre, and over the lifts);
(b) at the flat field, `D^{j+1}W^Λ(1) = (D^{j+1}W(1))^Λ`: the chart derivative of `W^Λ` in the
directions `X_i` at `e_i` is the absolutely convergent sum over the lifts of the coefficients of the
form `D^{j+1}W(1)` (`coverForm`, each coefficient an absolutely convergent sum).
Moreover `W^Λ` is `C^∞` in the chart at every field (`IsCk ∞`, all links of the torus), so the
derivatives in (a) and (b) are genuine derivatives. -/
def Stmt (N : ℕ) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalTerms N c Cj) (L : ℕ+) (j : ℕ)
    (es : Fin (j + 1) → Link (Torus L)) (Xs : Fin (j + 1) → Lie N) (e₁ : Link ℤ),
    projLink L e₁ = es 0 →
    IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (torusSum (L := L) W.a) Finset.univ ∧
    (∀ U : Field (Torus L) (SU N),
      CoverFibreSummable W.a U es e₁ Xs ∧
      mixedDeriv (torusSum W.a) (fun i => atLink (es i) (Xs i)) U = coverFibreDeriv W.a U es e₁ Xs) ∧
    ((∀ fs : FibreLifts es, CoverFormSummable W.a (j + 1) (fs.links e₁)) ∧
      Summable (fun fs : FibreLifts es =>
        |coverForm W.a (j + 1) (Nat.le_add_left 1 j) (fs.links e₁) Xs|) ∧
      derivX (torusSum W.a) (Finset.univ : Finset (Link (Torus L))) 1 (j + 1)
          (fun i p => atLink (es i) (Xs i) p.1) =
        ∑' fs : FibreLifts es, coverForm W.a (j + 1) (Nat.le_add_left 1 j) (fs.links e₁) Xs)

end PerRule

/-! ## Statement 6.4 -/

namespace Data

/-- **Statement 6.4(a)** (note:1354): if `U_{m+1}` is defined, `α - 2κ_b ≤ β_{m+1} < α` with
`κ_b = κ log b`; and there are `c > 0` and a threshold `A₀ ≥ 3` such that for `α ≥ A₀` the sides of
`Λ_m` and `Λ_{m+1}` are at least `exp(cα)` and `β_{m+1} ≥ α/2`. -/
def PartA (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  (∀ (F : Flow K) (m : ℕ), F.Def (m + 1) →
    F.βs m - 2 * (kappa N * Real.log K.b) ≤ F.βs (m + 1) ∧ F.βs (m + 1) < F.βs m) ∧
  ∃ c A₀ : ℝ, 0 < c ∧ 3 ≤ A₀ ∧ ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) → A₀ ≤ F.βs m →
    Real.exp (c * F.βs m) ≤ ((F.side m : ℕ) : ℝ) ∧
    Real.exp (c * F.βs m) ≤ ((F.side (m + 1) : ℕ) : ℝ) ∧ F.βs m / 2 ≤ F.βs (m + 1)

/-- **Statement 6.4(b)** (note:1355). There is `c > 0` such that for every real `D ≥ 1` there is
`C(D)` with: for every flow and defined level `m` (the last included), `α = β_m`, `s = α^{-1/2}`,
`𝓡(A) = Ē_m(exp(sA))` has six continuous derivatives along every finite-coordinate slice (so the norm
measures genuine derivatives; the terms of `Ē_m` are `C⁶`) and `‖𝓡‖_D ≤ C(D)(log α)^{2D+16}α^{-1-c}`;
if `U_{m+1}` is defined, the same holds for `B ↦ Ē_{m+1}(exp(sB))`, with `β_m` (and the same `s`) in
the norm. -/
def PartB (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    SmoothSlices 6 (fun A : Field (Torus (F.side m)) (Lie N) =>
      F.Ebar m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) ∧
    normD (fun A : Field (Torus (F.side m)) (Lie N) =>
        F.Ebar m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) (F.βs m) D ≤
      ENNReal.ofReal (C * Real.log (F.βs m) ^ (2 * D + 16) * F.βs m ^ (-1 - c)) ∧
    ∀ hm1 : F.Def (m + 1),
      SmoothSlices 6 (fun B : Field (Torus (F.side (m + 1))) (Lie N) =>
        F.Ebar (m + 1) hm1 (expField (F.βs m ^ (-(1 / 2 : ℝ)) • B))) ∧
      normD (fun B : Field (Torus (F.side (m + 1))) (Lie N) =>
          F.Ebar (m + 1) hm1 (expField (F.βs m ^ (-(1 / 2 : ℝ)) • B))) (F.βs m) D ≤
        ENNReal.ofReal (C * Real.log (F.βs m) ^ (2 * D + 16) * F.βs m ^ (-1 - c))

/-- The decomposition `d` of a function `f` on a torus realizes `f` with absolutely convergent sums at
every field, `f` and every term of `d` have six continuous derivatives along every finite-coordinate
slice, and for `1 ≤ j ≤ 6` the derivatives of `f` at every field in every choice of links and
directions are the absolutely convergent sums of the derivatives of the terms (note, 6.4(c), (d): "its
derivatives are the sums of the derivatives of the terms"). The smoothness of
the terms makes the derivatives of the terms genuine: without it, two terms
`|t|` and `-|t|` of one coordinate, whose default derivatives at `0` are `0`, would certify the
derivative `0` of their sum. -/
def TorusTermwise {L : ℕ+} (d : Decomp (Torus L) N) (f : Field (Torus L) (Lie N) → ℝ) : Prop :=
  d.RealizesOn Set.univ f ∧ SmoothSlices 6 f ∧ (∀ i, SmoothSlices 6 (d.term i)) ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ 6 → ∀ (A : Field (Torus L) (Lie N)) (es : Fin j → Link (Torus L))
    (Xs : Fin j → Lie N), d.FormalSummable A es Xs ∧ d.FormalDeriv A es Xs (dirDeriv f A es Xs)

/-- **Statement 6.4(c)** (note:1356). For every pair `c > 0`, `C` (for instance the constants of
Statement 2.17(a)) there are `c' > 0` and `C'` such that for every flow, defined level `m` and family
`(ē_Y)` with the properties `Sbar.Family F m hm c C` of 2.17(a), with `α = β_m` and `s = α^{-1/2}`:
the decompositions into the terms `ē_Y ∘ θ_x` of `𝓡(A) = Ē_m(exp(sA))`, into the terms
`β_m a'_Y ∘ θ_x` (`a' = F.Wterm`) of `β_m W̃_m(exp(sA))` and their union for `S̄_m(exp(sA))` realize
these functions at every field, the functions and the terms are `C⁶` along the slices, the derivatives
of orders `1` to `6` are the sums of the derivatives of the terms (`TorusTermwise`), and the
decompositions satisfy (e.everyfield) with `c'`, `C'`, `β = β_m`.

The coarse assertion of the note ("if `U_{m+1}` is defined, for `B ↦ S̄_{m+1}(exp(β_{m+1}^{-1/2}B))`
with `β_{m+1}`") is this statement at the level `m + 1`, which is defined. -/
def PartC (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c C : ℝ, 0 < c → ∃ c' C' : ℝ, 0 < c' ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
    (e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ), Sbar.Family F m hm c C e →
    TorusTermwise (torusDecompOf (F.side m) e 1 (F.βs m ^ (-(1 / 2 : ℝ))))
        (fun A => F.Ebar m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) ∧
    TorusTermwise (torusDecompOf (F.side m) (F.Wterm m hm) (F.βs m) (F.βs m ^ (-(1 / 2 : ℝ))))
        (fun A => F.βs m * F.Wt m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) ∧
    TorusTermwise ((torusDecompOf (F.side m) e 1 (F.βs m ^ (-(1 / 2 : ℝ)))).append
        (torusDecompOf (F.side m) (F.Wterm m hm) (F.βs m) (F.βs m ^ (-(1 / 2 : ℝ)))))
        (fun A => F.Sbar m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A))) ∧
    EveryFieldAt c' C' (F.βs m) (torusDecompOf (F.side m) e 1 (F.βs m ^ (-(1 / 2 : ℝ)))) ∧
    EveryFieldAt c' C' (F.βs m)
      (torusDecompOf (F.side m) (F.Wterm m hm) (F.βs m) (F.βs m ^ (-(1 / 2 : ℝ)))) ∧
    EveryFieldAt c' C' (F.βs m)
      ((torusDecompOf (F.side m) e 1 (F.βs m ^ (-(1 / 2 : ℝ)))).append
        (torusDecompOf (F.side m) (F.Wterm m hm) (F.βs m) (F.βs m ^ (-(1 / 2 : ℝ)))))

/-- **Statement 6.4(d)** (note:1357-1361), for every family with part (i) of Definition d.admissible
with given constants `c`, `C_j` (`LocalTerms N c Cj`; the note takes those of 2.16), every real
`D ≥ 0` and `0 < λ ≤ 1`, with `C(D)` depending only on `N`, `c`, `C_j`, `D`:
* on every torus, `A ↦ W^Λ(exp(λA))` has six continuous derivatives along every finite-coordinate
  slice (the note's 6.5 uses "its derivatives of order at most six exist"), realized by the
  decomposition `torusDecompOf L W.a 1 λ`, whose terms are `C⁶` along the slices, with the termwise
  derivatives (`TorusTermwise`), and for
  `1 ≤ j + 1 ≤ 6`,
  every field `A`, every link `e₁` and directions `|X_i| ≤ 1`,
  `Σ_{e_2..e_{j+1}} (1 + diam{e_1..e_{j+1}})^D |∂_{e_1}⋯∂_{e_{j+1}}[W^Λ(exp(λA))]| ≤ C(D)λ^{j+1}`;
* on `ℤ⁴`, for the formal sum (`LocalTerms.coverDecomp`): every term is `C⁶` along the slices, the
  termwise derivatives are absolutely summable, and the same bound holds for their sums.
The case `λ = 1` is the first display of the note, the general case its "Consequently". -/
def PartD (N : ℕ) : Prop :=
  ∀ (c : ℝ) (Cj : ℕ → ℝ) (D : ℝ), 0 ≤ D → ∃ C : ℝ, ∀ (W : LocalTerms N c Cj) (lam : ℝ),
    0 < lam → lam ≤ 1 →
    (∀ L : ℕ+, TorusTermwise (torusDecompOf L W.a 1 lam)
        (fun A : Field (Torus L) (Lie N) => W.onTorus (expField (lam • A))) ∧
      ∀ j : ℕ, j < 6 → ∀ (A : Field (Torus L) (Lie N)) (e₁ : Link (Torus L)) (Xs : Fin (j + 1) → Lie N),
        (∀ i, ‖Xs i‖ ≤ 1) →
        ∑ es : Fin j → Link (Torus L),
            ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus L)) : ℝ)) ^ D) *
              ‖dirDeriv (fun A' : Field (Torus L) (Lie N) => W.onTorus (expField (lam • A'))) A
                (Fin.cons e₁ es) Xs‖ₑ ≤
          ENNReal.ofReal (C * lam ^ (j + 1))) ∧
    (∀ i, SmoothSlices 6 ((W.coverDecomp lam).term i)) ∧
    ∀ j : ℕ, j < 6 → ∀ (A : Field ℤ (Lie N)) (e₁ : Link ℤ) (Xs : Fin (j + 1) → Lie N),
      (∀ i, ‖Xs i‖ ≤ 1) →
      (∀ es : Fin j → Link ℤ, (W.coverDecomp lam).FormalSummable A (Fin.cons e₁ es) Xs) ∧
      ∑' es : Fin j → Link ℤ,
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) : ℝ)) ^ D) *
            ‖(W.coverDecomp lam).formalDirDeriv A (Fin.cons e₁ es) Xs‖ₑ ≤
        ENNReal.ofReal (C * lam ^ (j + 1))

/-- **Statement 6.4(d), last clause** (note:1361): for every real `D ≥ 0` there is `C(D)` such that
for every flow and defined level `m`, `s = β_m^{-1/2}`, the sum of `PartD` for
`A ↦ β_m W̃_m(exp(sA))` (`F.Wt`, which differs from the torus sum of the admissible family
`(F.adm m hm).W` by a constant) is at most `C(D) β_m s^{j+1}`. A consequence of `PartD` with the
constants of the construction (expected). -/
def PartDW (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (j : ℕ), j < 6 →
    ∀ (A : Field (Torus (F.side m)) (Lie N)) (e₁ : Link (Torus (F.side m))) (Xs : Fin (j + 1) → Lie N),
      (∀ i, ‖Xs i‖ ≤ 1) →
      ∑ es : Fin j → Link (Torus (F.side m)),
          ENNReal.ofReal
              ((1 + (tupleDiam (Fin.cons e₁ es : Fin (j + 1) → Link (Torus (F.side m))) : ℝ)) ^ D) *
            ‖dirDeriv (fun A' : Field (Torus (F.side m)) (Lie N) =>
                F.βs m * F.Wt m hm (expField (F.βs m ^ (-(1 / 2 : ℝ)) • A'))) A
              (Fin.cons e₁ es) Xs‖ₑ ≤
        ENNReal.ofReal (C * F.βs m * (F.βs m ^ (-(1 / 2 : ℝ))) ^ (j + 1))

/-- **Statement 6.4(e)** (note:1362). There is `C`, depending only on `N`, such that on every
lattice (`ℤ⁴` or a torus), for `1 ≤ j ≤ 6`, a function `G` which is `C^j` in the links
`e_1, …, e_j` (not necessarily distinct; `IsCk` at every field), `0 < λ ≤ 1`, a real field `A` and
`|X_i| ≤ 1`: the slice `t ↦ G(exp(λ(A + Σ t_i X_i 1_{e_i})))` is `C^j` at `0`, and the derivative of
`A ↦ G(exp(λA))` at `A` in the directions `X_i` at the links `e_i` is at most
`C λ^j Σ_{1≤i≤j} ‖D^iG(exp(λA))‖`, with `‖D^iG(U)‖` the norm of the chart derivative on the fields
supported on `{e_1, …, e_j}` with `|Ã_l| ≤ 1` (`derivX`, operator norm for the sup norm).
Difference: the note has `max_i`; the sum is at most `j ≤ 6` times the maximum. -/
def PartE (N : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (R : Type) [CommRing R] [DecidableEq R] (j : ℕ), 1 ≤ j → j ≤ 6 →
    ∀ (G : Field R (SU N) → ℝ) (es : Fin j → Link R) (Xs : Fin j → Lie N),
      IsCk (j : WithTop ℕ∞) G (Finset.univ.image es) → (∀ i, ‖Xs i‖ ≤ 1) →
      ∀ lam : ℝ, 0 < lam → lam ≤ 1 → ∀ A : Field R (Lie N),
        ContDiffAt ℝ j (fun t : Fin j → ℝ =>
          G (expField (lam • (A + ∑ i, t i • atLink (es i) (Xs i))))) 0 ∧
        |dirDeriv (fun A' : Field R (Lie N) => G (expField (lam • A'))) A es Xs| ≤
          C * lam ^ j * ∑ i ∈ Finset.Icc 1 j,
            ‖derivX G (Finset.univ.image es) (expField (lam • A)) i‖

/-- **Statement 6.4** (s:data, note:1350-1390), all parts. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  PartA N ε K ∧ PartB N ε K ∧ PartC N ε K ∧ PartD N ∧ PartDW N ε K ∧ PartE N

end Data

/-! ## Statement 6.5 -/

namespace Taylor

/-- **Statement 6.5** (s:taylor, note:1392-1422). For the exponential chart `H` (Fact 2.5(c), a fixed
object: `r₀ = H.r`, `J_Haar = H.J`) there are `c₂ ∈ (0,1]` and `C`, depending only on the construction
and `H`, such that whenever `U_{m+1}` is defined, for every real `r ≥ 1` and `0 < s ≤ c₂/r` (`s` free),
every fine field `A` vanishing on `𝒯` and coarse field `B` with `|A|, |B| ≤ r`:
* `Y^s` is defined at `(A, B)` (`YsDomain`), it is `C¹` along every slice of free fine links and `C²`
  along every slice of coarse links (so the derivatives below are genuine);
* for every fine link `e ∉ 𝒯`, coarse links `f, f'` and `|X|, |X'| ≤ 1`,
  `|∂_{e,X}(Y^s - Y_0)| + |∂_{f,X}(Y^s - Y_0)| + |∂_{f,X}∂_{f',X'}(Y^s - Y_0)| ≤ C s r²` at `(A, B)`,
  with the directional derivatives of Definition 6.2 (`dirDeriv`; two parameters in the same argument
  if `f = f'`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ H : HaarChart N, ∃ c₂ C : ℝ, 0 < c₂ ∧ c₂ ≤ 1 ∧
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (r s : ℝ), 1 ≤ r → 0 < s → s ≤ c₂ / r →
    ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
      (∀ e, inTreeT K.b e → A e = 0) → (∀ e, ‖A e‖ ≤ r) → (∀ f, ‖B f‖ ≤ r) →
      F.YsDomain m H s A ∧
      (∀ (k : ℕ) (es : Fin k → FreeT K.b (F.side m)) (Xs : Fin k → Lie N),
        ContDiffAt ℝ 1 (fun t : Fin k → ℝ =>
          F.Ys m hm1 H s (A + ∑ i, t i • atLink (es i).1 (Xs i)) B) 0) ∧
      SmoothSlicesAt 2 (fun B' => F.Ys m hm1 H s A B') B ∧
      ∀ e : Link (Torus (F.side m)), ¬ inTreeT K.b e →
      ∀ (f f' : Link (Torus (F.side (m + 1)))) (X X' : Lie N), ‖X‖ ≤ 1 → ‖X'‖ ≤ 1 →
        |dirDeriv (fun A' => F.Ys m hm1 H s A' B - F.Y0 m hm1 A' B) A ![e] ![X]| +
          |dirDeriv (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') B ![f] ![X]| +
          |dirDeriv (fun B' => F.Ys m hm1 H s A B' - F.Y0 m hm1 A B') B ![f, f'] ![X, X']| ≤
        C * s * r ^ 2

end Taylor

/-! ## Statement 6.8 -/

namespace SmallFine

/-- **Statement 6.8** (s:smallfine, note:1497-1516). For the radius `c₁` of Statement 2.8, every
cut-off `χ₀` (the bad event does not use it) and every real `D ≥ 6` there is a threshold `A₀ ≥ 3` such
that in every setting of Definition 6.6 the bad event (a set of pairs `(U_m, U_{m+1})`) is Borel
(Definition 6.6: "All these are Borel functions"; needed by 6.9(a)) and, if `α = β_m ≥ A₀`, has
probability at most `exp(-(log α)^{D+1})` under the joint law of `(U_m, U_{m+1})`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ (χ₀ : ℝ → ℝ) (D : ℝ), 6 ≤ D → ∃ A₀ : ℝ, 3 ≤ A₀ ∧
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
      MeasurableSet S.bad ∧
      (A₀ ≤ F.βs m →
        F.jointLaw m hm1 S.bad ≤ ENNReal.ofReal (Real.exp (-(Real.log (F.βs m) ^ (D + 1)))))

end SmallFine

/-! ## Statement 6.9 -/

namespace Jensen

/-- **Statement 6.9, the identity** (note:1520-1524). In every setting of Definition 6.6, for every
Borel `X` of `((U, ω), V)` with values in `[0, ∞]`: `‖𝓔_{U_{m+1}}[X]‖_{1,𝒰}` (`mean1U` of the
extended integrals `condAvgNN`) is `P[𝒰]⁻¹ E[X(U_m, ω, U_{m+1}) 1_𝒰]` in `[0, ∞]`; and if
`E[X 1_𝒰] < ∞`, then `𝓔_V[X] < ∞` for almost every `V ∈ 𝒰`. (`mean1U` is by definition the norm in
`L¹(P[·|𝒰])`, test `M1SD.mean1U_eq_cond`.) -/
def Identity (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (c₁ : ℝ) (χ₀ : ℝ → ℝ) (D : ℝ) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (S : EventSetting F m hm1 c₁ χ₀ D)
    (X : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m → ℝ≥0∞), Measurable X →
    S.mean1U (fun V => F.condAvgNN m hm1 (fun q => X (q, V)) V) =
        (∫⁻ p in Prod.snd ⁻¹' S.𝒰, X p ∂(F.fullJoint m hm1)) / F.law (m + 1) hm1 S.𝒰 ∧
    ((∫⁻ p in Prod.snd ⁻¹' S.𝒰, X p ∂(F.fullJoint m hm1)) ≠ ⊤ →
      ∀ᵐ V ∂(F.law (m + 1) hm1), V ∈ S.𝒰 → F.condAvgNN m hm1 (fun q => X (q, V)) V ≠ ⊤)

/-- **Statement 6.9(a)** (note:1526): for `c₁`, `χ₀`, `D ≥ 6` there is `A₀ ≥ 3` such that for
`α = β_m ≥ A₀`, `‖𝓔_{U_{m+1}}[1_bad]‖_{1,𝒰} ≤ exp((log α)^D - (log α)^{D+1})`. -/
def PartA (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∀ (χ₀ : ℝ → ℝ) (D : ℝ), 6 ≤ D → ∃ A₀ : ℝ, 3 ≤ A₀ ∧
    ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
      A₀ ≤ F.βs m →
      S.mean1U (fun V => F.condAvgNN m hm1
          (fun q => S.bad.indicator (fun _ => (1 : ℝ≥0∞)) (q.1, V)) V) ≤
        ENNReal.ofReal (Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ (D + 1)))

/-- **Statement 6.9(b)** (note:1527): for every `D' ≥ 1` there is `C(D')` such that in every setting
of Definition 6.6 and for every fine link `e`, with `X = |∇(H_m - S_m)(U_m)_e|` (the gradient of
Definition 2.7, `lieGrad`), `‖𝓔_{U_{m+1}}[X]‖_{1,𝒰} ≤ C(D') exp((log α)^D - (log α)^{D'})`.
Difference: the note says "for large `α`"; the proof (5.10, `P[𝒰] ≥ exp(-(log α)^D)`) needs no
threshold, and `C` is chosen before `c₁`, `χ₀`, `D` (it depends only on the construction and `D'`). -/
def PartB (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D' : ℝ, 1 ≤ D' → ∃ C : ℝ, ∀ (c₁ : ℝ) (χ₀ : ℝ → ℝ) (D : ℝ) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D) (e : Link (Torus (F.side m))),
    S.mean1U (fun V => F.condAvgNN m hm1
        (fun q => ‖lieGrad (fun U => F.energyAt m hm1.prev U - F.S m hm1.prev U) q.1 e‖ₑ) V) ≤
      ENNReal.ofReal (C * Real.exp (Real.log (F.βs m) ^ D - Real.log (F.βs m) ^ D'))

/-- **Statement 6.9** (s:jensen, note:1518-1535). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  Identity N ε K ∧ PartA N ε K ∧ PartB N ε K

end Jensen

end YMFlow
