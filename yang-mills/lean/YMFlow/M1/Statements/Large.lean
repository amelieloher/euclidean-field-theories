module

public import YMFlow.M1.Defs.Common
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Statements 5.1, 5.2, 5.3, 5.5, 5.6, 5.7 and 5.8 of the working note for M1 (large fields)

| Item | Lean |
|---|---|
| 5.1 (s:realise, note:1064-1083) | `Realise.Stmt` = `LocalStmt ∧ SymStmt ∧ InvStmt` |
| 5.2 (s:siterp, note:1085-1104) | `SiteRP.Stmt` |
| 5.3 (s:chessboard, note:1106-1134) | `Chessboard.Stmt` |
| 5.5 (s:ibp, note:1147-1159) | `Ibp.Stmt` |
| 5.6 (s:rows, note:1161-1177) | `Rows.Stmt` |
| 5.7 (s:pointwise, note:1179-1198) | `Pointwise.Stmt` |
| 5.8 (s:cubes, note:1200-1222) | `Cubes.Stmt` (sample of M1DEF3, moved from tests/SixStatements.lean) |

Constants in the order: `N`, `ε`, the construction `K`, the parameters of the
statement, the existential constants (which depend only on the construction, note:159), then the flow,
the level and the objects. These are statements, not theorems: nothing here is proved.

The items `IsBoundedBorel`, `linksWithin`, `PlaqWithin`, `Flow.def_zero` and the law with a fixed
initial field (`Flow.chainFrom`; the version `F.chainFrom j U`) are in
Defs/Common.lean, and `Joint.Given` of 2.14 replaces the preamble `Realise.ChainStmt` of 5.1,
which states the relation between `kernelFrom0` and `chainLaw` once.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Auxiliary definitions -/

/-- The reflection `z_i ↦ 2k - z_i` of the torus of side `L` (note:1087, 1108), as a symmetry in the
sense of `Sym`: no permutation, the coordinate `i` reflected, the shift `2k` in the coordinate `i`. -/
def reflSym (L : ℕ+) (i : Dir) (k : ℤ) : Sym (Torus L) :=
  ⟨1, fun α => decide (α = i), fun α => if α = i then ((2 * k : ℤ) : Torus L) else 0⟩

/-- `Λ_+ = {z : z_i ∈ {k, k+1, …, k + L/2}}` (note:1087; with `k ℓ` in place of `k`, note:1108). -/
def InHalf (L : ℕ+) (i : Dir) (k : ℤ) (z : Pt (Torus L)) : Prop :=
  (z i - (k : Torus L)).val ≤ (L : ℕ) / 2

/-- `Θ_x` of the chessboard estimate (note:1108), for `x` in the torus of side `M = 2m` with the
coordinates `x_i ∈ {0, …, M-1}`: on the axis `i`, `z_i ↦ z_i + x_i ℓ` if `x_i` is even and
`z_i ↦ (x_i + 1) ℓ - z_i` if `x_i` is odd. -/
def chessSym {L : ℕ+} (ℓ : ℕ) {M : ℕ} (x : Dir → Fin M) : Sym (Torus L) :=
  ⟨1, fun α => decide ((x α : ℕ) % 2 = 1), fun α =>
    if (x α : ℕ) % 2 = 1 then ((((x α : ℕ) + 1) * ℓ : ℕ) : Torus L)
    else (((x α : ℕ) * ℓ : ℕ) : Torus L)⟩

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- The symmetry of `Λ_0` of a symmetry `Θ` of `Λ_m` (note:1074): the same signed permutation, the
shift multiplied by `ℓ_m = b^m`, by `m` lifts along the divisible sides (`Sym.lift`). It satisfies
`Θ₀(ℓ_m y) = ℓ_m Θ(y)`; the symmetries of `Λ_0` which map `ℓ_m ℤ⁴` onto itself are exactly these
(their shift `Θ₀(0)` lies in `ℓ_m ℤ⁴`). -/
def symLift0 : (m : ℕ) → F.Def m → Sym (Torus (F.side m)) → Sym (Torus (F.side 0))
  | 0, _, Θ => Θ
  | m + 1, h, Θ => symLift0 m h.prev (Θ.lift (F.side_succ h))

end Flow

/-! ## Statement 5.1 (s:realise) -/

namespace Realise

/-- Statement 5.1(i) (note:1072): `(U_j)_e`, for a link `e` of `Λ_j` with initial point `y`, is a function
of the links of `U_0` and the variables `ζ^{(i)}`, `ω^{(i)}` attached (`chainAgree`, note:1069) to points of
`Λ_0` within distance `(R_0+2)(ℓ_1+⋯+ℓ_j)` of `ℓ_j y`, and `2(ℓ_1+⋯+ℓ_j) ≤ 3ℓ_j`. Distances are those of
the torus `Λ_0`. The note takes `j ≤ m` with `U_m` defined; here `j` is any defined level, which is the
same. -/
def LocalStmt (K : Construction N ε) : Prop :=
  (∀ j : ℕ, 2 * ∑ i ∈ Finset.Icc 1 j, K.b ^ i ≤ 3 * K.b ^ j) ∧
  ∀ (F : Flow K) (j : ℕ) (h : F.Def j) (e : Link (Torus (F.side j))) (x x' : F.chainSpace j),
    F.chainAgree {z | pdist z (F.attachPt j e.1) ≤ (K.R₀ + 2) * ∑ i ∈ Finset.Icc 1 j, K.b ^ i} j x x' →
    F.chainU j h x e = F.chainU j h x' e

/-- Statement 5.1(ii) (note:1074-1076): for a symmetry `Θ` of `Λ_m` and its symmetry `Θ₀ = symLift0 m Θ`
of `Λ_0` (every symmetry of `Λ_0` mapping `ℓ_m ℤ⁴` onto itself is of this form), and every field `U` of
`Λ_0`, the law of `U_m^Θ` given `U_0 = U` is the law of `U_m` given `U_0 = U^{Θ₀}`. -/
def SymStmt (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (Θ : Sym (Torus (F.side m)))
    (U : Field (Torus (F.side 0)) (SU N)),
    (F.kernelFrom0 m hm U).map (fun V => Θ.pull V) = F.kernelFrom0 m hm ((F.symLift0 m hm Θ).pull U)

/-- Statement 5.1(iii) (note:1078): `μ_m` and `H_m` are invariant under `V ↦ V^Θ` for every symmetry `Θ`
of `Λ_m`; `H_m` at every field. -/
def InvStmt (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ) (hm : F.Def m) (Θ : Sym (Torus (F.side m))),
    (F.law m hm).map (fun V => Θ.pull V) = F.law m hm ∧
    ∀ V, F.energyAt m hm (Θ.pull V) = F.energyAt m hm V

/-- **Statement 5.1** (s:realise, l.realise, note:1064-1083): the locality (i), the transport of the law
given `U_0` by symmetries (ii), and the invariance (iii). The realisation given `U_0` of the preamble
(note:1067, 1076) is that of Statement 2.14 (`Joint.Given`: `kernelFrom0 j h U` is the image of
`chainFrom j U` under `U_j`, and `chainLaw` is the mixture of the `chainFrom j U` over Wilson's law);
a separate clause `ChainStmt` would state it a second time. Part (iii) is the
symmetry part of 2.15(b), which the note's proof cites. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  LocalStmt K ∧ SymStmt K ∧ InvStmt K

end Realise

/-! ## Statement 5.2 (s:siterp) -/

namespace SiteRP

/-- **Statement 5.2** (s:siterp, note:1085-1104): for `L ≥ 4` even, every real `β`, every axis `i` and
`k ∈ ℤ`, with `Θ : z_i ↦ 2k - z_i` and `Λ_+ = {z_i ∈ {k, …, k + L/2}}`: for every bounded real Borel
function `F` of the links with both endpoints in `Λ_+`, `F(U) F(U^Θ)` is integrable under Wilson's law
`ν_{β,L}` and `E[F(U) F(U^Θ)] ≥ 0`; and `ν_{β,L}` is invariant under `U ↦ U^Θ` (the signed pull of
Definition 2.7). The integrability is added so that the inequality is not Mathlib's value `0` of a
non-integrable integral; it holds since `F` is bounded and Borel. -/
def Stmt (N : ℕ) : Prop :=
  ∀ (L : ℕ+), 4 ≤ (L : ℕ) → Even (L : ℕ) → ∀ (β : ℝ) (i : Dir) (k : ℤ),
    (∀ F : Field (Torus L) (SU N) → ℝ, IsBoundedBorel F → DependsOn F (linksWithin (InHalf L i k)) →
      Integrable (fun U => F U * F ((reflSym L i k).pull U)) (wilsonLaw (N := N) L β) ∧
      0 ≤ ∫ U, F U * F ((reflSym L i k).pull U) ∂(wilsonLaw (N := N) L β)) ∧
    (wilsonLaw (N := N) L β).map (fun U => (reflSym L i k).pull U) = wilsonLaw (N := N) L β

end SiteRP

/-! ## Statement 5.3 (s:chessboard) -/

namespace Chessboard

/-- The two properties of `ν` assumed in Statement 5.3 for the axis `i` and `k ∈ ℤ` (note:1108), with
`Θ : z_i ↦ 2kℓ - z_i`: invariance of `ν` under `U ↦ U^Θ`, and `E_ν[F'(U) F'(U^Θ)] ≥ 0` for every bounded
real Borel `F'` of the links with both endpoints in `{z_i ∈ {kℓ, …, kℓ + L/2}}`. They are the two
conclusions of Statement 5.2 for `k ℓ` in place of `k`. -/
def Reflective {L : ℕ+} (ℓ : ℕ) (ν : Measure (Field (Torus L) (SU N))) (i : Dir) (k : ℤ) : Prop :=
  ν.map (fun U => (reflSym L i (k * ℓ)).pull U) = ν ∧
  ∀ F' : Field (Torus L) (SU N) → ℝ, IsBoundedBorel F' → DependsOn F' (linksWithin (InHalf L i (k * ℓ))) →
    0 ≤ ∫ U, F' U * F' ((reflSym L i (k * ℓ)).pull U) ∂ν

/-- **Statement 5.3** (s:chessboard, note:1106-1134): let `L = 2mℓ` with `ℓ, m ≥ 1`, and `ν` a Borel
probability measure on the fields of `(ℤ/Lℤ)⁴` with the properties `Reflective` for every axis and every
`k ∈ ℤ`. Then for every bounded real Borel `F ≥ 0` of the links with both endpoints in `{0, …, ℓ}⁴`,
`E_ν[F] ≤ (E_ν[∏_x F(U^{Θ_x})])^{(ℓ/L)^4}`, the product over `x ∈ {0, …, 2m-1}⁴`. -/
def Stmt (N : ℕ) : Prop :=
  ∀ (L : ℕ+) (ℓ m : ℕ), 0 < ℓ → 0 < m → (L : ℕ) = 2 * m * ℓ →
    ∀ ν : Measure (Field (Torus L) (SU N)), IsProbabilityMeasure ν →
    (∀ (i : Dir) (k : ℤ), Reflective ℓ ν i k) →
    ∀ F : Field (Torus L) (SU N) → ℝ, IsBoundedBorel F → (∀ U, 0 ≤ F U) →
      DependsOn F (linksWithin fun z : Pt (Torus L) => ∀ α, (z α).val ≤ ℓ) →
      ∫ U, F U ∂ν ≤
        (∫ U, ∏ x : Dir → Fin (2 * m), F ((chessSym ℓ x).pull U) ∂ν) ^ (((ℓ : ℝ) / (L : ℕ)) ^ 4)

end Chessboard

/-! ## Statement 5.5 (s:ibp) -/

namespace Ibp

/-- **Statement 5.5** (s:ibp, l.ibp, note:1147-1159): let `μ` be a probability measure on the fields of
a torus with density `exp(c - H)` with respect to the product of the Haar measures (`c` a normalising
constant), `H` continuously differentiable (in the exponential chart at every field); `k ≥ 1`,
`0 < η ≤ 1`, `eps > 0` (the note's `ε`), `G` with `k+1` continuous derivatives. If `|∂_A H| ≤ η⁻¹` and
`|∂_{A_1}⋯∂_{A_i} G| ≤ η⁻¹` for `2 ≤ i ≤ k+1` everywhere for all unit fields at any links, and
`‖∂_A G‖_{L²(μ)} ≤ eps` for every unit field `A` at a link, then for `1 ≤ j ≤ k` and all unit fields
`A_1, …, A_j` at any links, `∂_{A_1}⋯∂_{A_j} G` is a.e. strongly measurable and
`‖∂_{A_1}⋯∂_{A_j} G‖_{L²(μ)} ≤ 2η^{-2} eps^{2^{1-j}}`. The measurability is added so that `eLpNorm`
is not a lower integral of a non-measurable function. -/
def Stmt (N : ℕ) : Prop :=
  ∀ (L : ℕ+) (μ : Measure (Field (Torus L) (SU N))) (H G : Field (Torus L) (SU N) → ℝ)
    (k : ℕ) (η eps : ℝ),
    IsProbabilityMeasure μ →
    (∃ c : ℝ, μ = (haarField L).withDensity fun U => ENNReal.ofReal (Real.exp (c - H U))) →
    IsCk 1 H Finset.univ →
    1 ≤ k → 0 < η → η ≤ 1 → 0 < eps →
    IsCk ((k + 1 : ℕ) : WithTop ℕ∞) G Finset.univ →
    (∀ (e : Link (Torus L)) (A : Field (Torus L) (Lie N)), IsUnitFieldAt e A →
      ∀ U, |mixedDeriv H (fun _ : Fin 1 => A) U| ≤ η⁻¹) →
    (∀ i : ℕ, 2 ≤ i → i ≤ k + 1 → ∀ (es : Fin i → Link (Torus L)) (As : Fin i → Field (Torus L) (Lie N)),
      (∀ l, IsUnitFieldAt (es l) (As l)) → ∀ U, |mixedDeriv G As U| ≤ η⁻¹) →
    (∀ (e : Link (Torus L)) (A : Field (Torus L) (Lie N)), IsUnitFieldAt e A →
      eLpNorm (mixedDeriv G (fun _ : Fin 1 => A)) 2 μ ≤ ENNReal.ofReal eps) →
    ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ (es : Fin j → Link (Torus L)) (As : Fin j → Field (Torus L) (Lie N)),
      (∀ l, IsUnitFieldAt (es l) (As l)) →
      AEStronglyMeasurable (mixedDeriv G As) μ ∧
      eLpNorm (mixedDeriv G As) 2 μ ≤
        ENNReal.ofReal (2 * (η ^ 2)⁻¹ * eps ^ ((2 : ℝ) ^ (1 - (j : ℝ))))

end Ibp

/-! ## Statement 5.6 (s:rows) -/

/-- The indices of the terms of `S_m - S_m(1)` (note:1165, 1174): a term of `W` is indexed by the pair
`(x, X)`, `x ∈ Λ`, `X` a finite set of links of `ℤ⁴`; a term of `E` by its set `X` of links of `Λ`. -/
abbrev RowIdx (L : ℕ+) : Type := (Pt (Torus L) × Finset (Link ℤ)) ⊕ Finset (Link (Torus L))

/-- The declared support `X_F` of a term (note:1167): `torusImage x X`, the image of `x + X` in `Λ`, for
a term of `W`; `X` for a term of `E`. -/
def rowSupp {L : ℕ+} : RowIdx L → Finset (Link (Torus L))
  | .inl xX => torusImage xX.1 xX.2
  | .inr X => X

namespace Flow

variable {K : Construction N ε} (F : Flow K)

/-- The terms `F` of `S_m` (note:1165): `α(a_X(θ_x U) - a_X(θ_x 1))` with the normalized family `a_X`
fixed after Statement 2.16 (`F.Wterm m hm`) and `α = β_m`, and `E_X`. -/
def rowTerm (m : ℕ) (hm : F.Def m) :
    RowIdx (F.side m) → Field (Torus (F.side m)) (SU N) → ℝ
  | .inl xX, U => F.βs m * (torusTerm (F.Wterm m hm xX.2) xX.1 U -
      torusTerm (F.Wterm m hm xX.2) xX.1 (1 : Field (Torus (F.side m)) (SU N)))
  | .inr X, U => (F.adm m hm).E X U

end Flow

namespace Rows

/-- **Statement 5.6** (s:rows, (e.rows), note:1161-1177): there is `C` such that for every flow and
every defined level `m ≥ 1`, with `α = β_m`: `S(U) - S(1)` is the (absolutely convergent) sum of the terms
`rowTerm`; each term vanishes at the flat field, depends only on the links of its support `rowSupp`,
and has six continuous derivatives in these links; the image of `x + X` has at most `|X|` links and
diameter at most `d(X)`; every support has `|X_F| ≤ 4(2 diam X_F + 1)^4` (used in the proofs of 5.7 and
5.8, sections/07-large.tex:183, 195); and for every link `e` (e.rows): the sum over the terms with `e ∈ X_F` of
`(1 + diam X_F)^9 (‖DF‖_∞ + ‖D²F‖_∞)` is at most `Cα`, and for every `j ≤ 6` the sum of `‖D^jF‖_∞` is at
most `Cα²`; the norms are those of part (iii) of Definition d.admissible (`supDeriv` in the links of
`X_F`), the sums in `[0, ∞]` over all indices, identical functions with different indices counted
separately (note:1174).

The family is the normalized family `a'_Y = F.Wterm m hm` fixed after Statement 2.16;
by 2.16 its torus sum is `W̃_m = F.Wt m hm` and each `a'_Y` depends only on `Y`. Differences from the
note: (1) the smoothness of the terms is added: without it `supDeriv` would read Mathlib's value `0` of
a derivative which does not exist. (2) The count of the links of a support, used by the consumers, is
added. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m →
    (∀ U : Field (Torus (F.side m)) (SU N),
      HasSum (fun i => F.rowTerm m hm i U) (F.S m hm U - F.S m hm 1)) ∧
    (∀ i, F.rowTerm m hm i 1 = 0) ∧
    (∀ i, DependsOn (F.rowTerm m hm i) (rowSupp i : Set (Link (Torus (F.side m))))) ∧
    (∀ i, IsCk 6 (F.rowTerm m hm i) (rowSupp i)) ∧
    (∀ (x : Pt (Torus (F.side m))) (X : Finset (Link ℤ)),
      (torusImage x X).card ≤ X.card ∧ sdiam (torusImage x X) ≤ dOrigin X) ∧
    (∀ i : RowIdx (F.side m), (rowSupp i).card ≤ 4 * (2 * sdiam (rowSupp i) + 1) ^ 4) ∧
    ∀ e : Link (Torus (F.side m)),
      (∑' i, if e ∈ rowSupp i then
          ENNReal.ofReal ((1 + (sdiam (rowSupp i) : ℝ)) ^ 9) *
            (supDeriv (F.rowTerm m hm i) (rowSupp i) 1 + supDeriv (F.rowTerm m hm i) (rowSupp i) 2)
        else 0) ≤ ENNReal.ofReal (C * F.βs m) ∧
      ∀ j : ℕ, j ≤ 6 →
        (∑' i, if e ∈ rowSupp i then supDeriv (F.rowTerm m hm i) (rowSupp i) j else 0) ≤
          ENNReal.ofReal (C * F.βs m ^ 2)

end Rows

/-! ## Statement 5.7 (s:pointwise) -/

namespace Pointwise

/-- The conclusions of Statement 5.7 for the flow `F` at the level `m ≥ 1` with the constant `C`;
`α = β_m`, `γ = β_{m-1}`, `τ = τ_m`, `H = H_m`, `Υ = S - S(1) - H + H(1)` (`Flow.Upsilon`). -/
def Body {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) (C : ℝ) : Prop :=
  -- note:1186: `α < γ ≤ α + 2κ log b ≤ Cα`, by (e.rough)
  (F.βs m < F.βs (m - 1) ∧ F.βs (m - 1) ≤ F.βs m + 2 * kappa N * Real.log K.b ∧
    F.βs (m - 1) ≤ C * F.βs m) ∧
  -- `Υ` has six continuous derivatives; `H` is smooth (from the proof, note:1197; used by 6.10)
  IsCk 6 (F.Upsilon m hm) Finset.univ ∧
  IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (F.energyAt m hm) Finset.univ ∧
  -- `Υ(U) ≤ Cα² 𝒩_τ(U)`
  (∀ U, F.Upsilon m hm U ≤ C * F.βs m ^ 2 * (plaqCount (F.tau m hm) U : ℝ)) ∧
  -- `d²/ds² Υ(exp(sA)U) ≥ -Cα‖A‖²`, `‖A‖² = Σ_e |A_e|²`, and `s ↦ Υ(exp(sA)U)` is `C²`
  (∀ (U : Field (Torus (F.side m)) (SU N)) (A : Field (Torus (F.side m)) (Lie N)),
    ContDiff ℝ 2 (fun t : ℝ => F.Upsilon m hm (expMul (t • A) U)) ∧
    ∀ s : ℝ, -(C * F.βs m * ∑ e, ‖A e‖ ^ 2) ≤
      iteratedDeriv 2 (fun t : ℝ => F.Upsilon m hm (expMul (t • A) U)) s) ∧
  -- `|∂_{A_1}⋯∂_{A_k} H| + |∂_{A_1}⋯∂_{A_k} Υ| ≤ C α^k`, `1 ≤ k ≤ 6`, unit fields at links
  ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
    ∀ (es : Fin k → Link (Torus (F.side m))) (As : Fin k → Field (Torus (F.side m)) (Lie N)),
      (∀ i, IsUnitFieldAt (es i) (As i)) → ∀ U,
        |mixedDeriv (F.energyAt m hm) As U| + |mixedDeriv (F.Upsilon m hm) As U| ≤ C * F.βs m ^ k

/-- **Statement 5.7** (s:pointwise, l.pointwise, note:1179-1198): there is `C` such that for every flow
and every defined level `m ≥ 1`, `Body F m hm C` holds. Differences from the note: the preamble claim
`α < γ ≤ α + 2κ log b ≤ Cα` (note:1186) is included; the smoothness of `H_m` (shown in the proof,
note:1197, and cited as "Statement 5.7" by 6.10 at note:1553) is added; the constants `C(N,k)` for
`1 ≤ k ≤ 6` are one constant; `s ↦ Υ(exp(sA)U)` being `C²` is stated so that the second derivative is
not Mathlib's value `0`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m → Body F m hm C

end Pointwise

/-! ## Statement 5.8 (s:cubes, note:1200-1222) -/

namespace Cubes

/-- Statement 5.8 (cubes): for `m ≥ 1` and an integer `R ≥ 2` with `R² ≤ L/ℓ_m`, (e.additive)
`|S(U) - S(1) - Σ_Y S_{Y_0}(U^{Θ_Y})| ≤ Cα|Λ_m|/R` for every field `U`, and (e.glue)
`log 𝒵 ≥ |𝒴| log 𝒵_0 - Cα|Λ_m|/R`, with `α = β_m`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m →
    ∀ R : ℕ, 2 ≤ R → R ^ 2 ≤ (F.side m : ℕ) →
    let L := F.side m
    let V := Fintype.card (Pt (Torus L))
    let error := C * F.βs m * (V : ℝ) / R
    (∀ U, |F.S m hm U - F.S m hm 1 -
      ∑ k : CubeIdx L R, F.SY0 m hm R ((cubeSym R k : Sym (Torus L)).pull U)| ≤ error) ∧
    (Fintype.card (CubeIdx L R) : ℝ) * Real.log (F.Z0 m hm R) - error ≤
      Real.log (F.Zfull m hm)

end Cubes

end YMFlow
