module

public import YMFlow.M1.Statements.Large

/-!
# Statements 5.9, 5.10, 5.11 and 5.13 of the working note for M1 (the mean of `Υ`, the smooth energy, the
gauges on cubes)

| Item | Lean |
|---|---|
| 5.9 (s:mean, note:1226-1237) | `Mean.Stmt` |
| 5.10 (s:smoothenergy, note:1239-1248) | `SmoothEnergy.Stmt` = `MixedStmt ∧ CoordStmt ∧ BaseStmt` |
| 5.11 (s:cubegauge, note:1250-1266) | `CubeGauge.Stmt` |
| 5.13 (s:treegauge, note:1284-1297, with Definition 5.12, note:1268-1282) | `TreeGauge.Stmt` = `ZStmt ∧ TStmt ∧ TransferStmt ∧ LoopStmt ∧ LoopTStmt` |

Constants in the same order as in `Large.lean`. These are statements; the proofs are elsewhere.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Statement 5.9 (s:mean) -/

namespace Mean

/-- **Statement 5.9** (s:mean, l.mean, (e.mean), note:1226-1237): for every `D ≥ 1` there is `α₀` such
that for every flow and every defined level `m ≥ 1` with `β_m ≥ α₀`, with `α = β_m`, `τ = τ_m`,
`μ = μ_m`: `Υ` and `𝒩_{τ/2}` are integrable and
`|E_μ[Υ]| + α² E_μ[𝒩_{τ/2}] ≤ |Λ_m| exp(-(log α)^{D+3})`, `|Λ_m| = (L/ℓ_m)^4` the number of points.
The integrability is added so that the bound is not read with Mathlib's value `0` of a non-integrable
integral. `D` is real, as in the note. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ α₀ : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m → α₀ ≤ F.βs m →
    Integrable (F.Upsilon m hm) (F.law m hm) ∧
    Integrable (fun U => (plaqCount (F.tau m hm / 2) U : ℝ)) (F.law m hm) ∧
    |∫ U, F.Upsilon m hm U ∂(F.law m hm)| +
        F.βs m ^ 2 * ∫ U, (plaqCount (F.tau m hm / 2) U : ℝ) ∂(F.law m hm) ≤
      ((F.side m : ℕ) : ℝ) ^ 4 * Real.exp (-(Real.log (F.βs m) ^ (D + 3)))

end Mean

/-! ## Statement 5.10 (s:smoothenergy) -/

namespace SmoothEnergy

/-- `H_m - S_m` at the level `m`. -/
def gap {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) (U : Field (Torus (F.side m)) (SU N)) :
    ℝ :=
  F.energyAt m hm U - F.S m hm U

/-- The right side `C exp(-(log β_m)^D)` of (e.smoothenergy). -/
def bound {K : Construction N ε} (F : Flow K) (m : ℕ) (D C : ℝ) : ℝ :=
  C * Real.exp (-(Real.log (F.βs m) ^ D))

/-- The first and third claims of Statement 5.10 for the flow `F` at the level `m`, with `D` and the
constant `C`: `H_m - S_m` has six continuous derivatives (added: used by 6.16 Step 3(a), which cites
only 5.10, and by the second claim); (e.smoothenergy) for the mixed derivatives of order `1 ≤ j ≤ 5`
with unit fields at given links, in `L^D(μ_m)`, with a.e. strong measurability; and, for unit fields
`A_i(U)` at the links `e_i` which depend measurably on `U`, the derivative
`∂_{A_1(U)}⋯∂_{A_j(U)}(H_m - S_m)(U)` is at every `U` a combination with coefficients of absolute value at
most one of the mixed derivatives in the directions `X_a δ_{e_i}` of any orthonormal basis `(X_a)`, and
satisfies the bound with `C` multiplied by `(dim su(N))^j = (N² - 1)^j` (Fact 2.5(c)). -/
def MixedBody {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) (D C : ℝ) : Prop :=
  IsCk 6 (gap F m hm) Finset.univ ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ 5 →
    ∀ (es : Fin j → Link (Torus (F.side m))) (As : Fin j → Field (Torus (F.side m)) (Lie N)),
      (∀ i, IsUnitFieldAt (es i) (As i)) →
      AEStronglyMeasurable (mixedDeriv (gap F m hm) As) (F.law m hm) ∧
      eLpNorm (mixedDeriv (gap F m hm) As) (ENNReal.ofReal D) (F.law m hm) ≤
        ENNReal.ofReal (bound F m D C)) ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link (Torus (F.side m)))
    (As : Fin j → Field (Torus (F.side m)) (SU N) → Field (Torus (F.side m)) (Lie N)),
    (∀ i U, IsUnitFieldAt (es i) (As i U)) →
    (∀ (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) (U : Field (Torus (F.side m)) (SU N)),
      ∃ coef : (Fin j → LieIdx N) → ℝ, (∀ a, |coef a| ≤ 1) ∧
        mixedDeriv (gap F m hm) (fun i => As i U) U =
          ∑ a, coef a * mixedDeriv (gap F m hm) (fun i => atLink (es i) (b (a i))) U) ∧
    ((∀ i, Measurable (As i)) →
      AEStronglyMeasurable (fun U => mixedDeriv (gap F m hm) (fun i => As i U) U) (F.law m hm) ∧
      eLpNorm (fun U => mixedDeriv (gap F m hm) (fun i => As i U) U) (ENNReal.ofReal D) (F.law m hm) ≤
        ENNReal.ofReal ((Module.finrank ℝ (Lie N) : ℝ) ^ j * bound F m D C))

/-- The second claim of Statement 5.10 for the flow `F` at the level `m`, the orthonormal basis `b`,
`D` and the constant `C`: the coordinate derivative
`U ↦ ∂^j (H_m - S_m)(exp(A)U) / ∂A^{a_1}_{e_1} ⋯ ∂A^{a_j}_{e_j} |_{A=0}`, `1 ≤ j ≤ 5`, the `j`-th derivative
at `A = 0` of `A ↦ (H_m - S_m)(exp(A)U)` on all fields `A` in the directions `X_{a_i} δ_{e_i}`, is a.e.
strongly measurable and satisfies (e.smoothenergy) with `C`. -/
def CoordBody {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m)
    (b : OrthonormalBasis (LieIdx N) ℝ (Lie N)) (D C : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link (Torus (F.side m))) (as : Fin j → LieIdx N),
    AEStronglyMeasurable (fun U => iteratedFDeriv ℝ j
      (fun A : Field (Torus (F.side m)) (Lie N) => gap F m hm (expMul A U)) 0
      (fun i => atLink (es i) (b (as i)))) (F.law m hm) ∧
    eLpNorm (fun U => iteratedFDeriv ℝ j
      (fun A : Field (Torus (F.side m)) (Lie N) => gap F m hm (expMul A U)) 0
      (fun i => atLink (es i) (b (as i)))) (ENNReal.ofReal D) (F.law m hm) ≤
      ENNReal.ofReal (bound F m D C)

/-- Statement 5.10, first and third claims: for every `D ≥ 1` there is `C` with `MixedBody` for every
flow and every defined level. -/
def MixedStmt (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), MixedBody F m hm D C

/-- Statement 5.10, second claim: for every `D ≥ 1` there is another constant `C = C(N, D)` with
`CoordBody` for every orthonormal basis of `su(N)`, every flow and every defined level (the constant
does not depend on the basis). -/
def CoordStmt (K : Construction N ε) : Prop :=
  ∀ D : ℝ, 1 ≤ D → ∃ C : ℝ, ∀ b : OrthonormalBasis (LieIdx N) ℝ (Lie N),
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), CoordBody F m hm b D C

/-- Statement 5.10, the remark of its proof (note:1247) that `H_0 - S_0` is constant. -/
def BaseStmt (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (h : F.Def 0), ∃ c : ℝ, ∀ U, gap F 0 h U = c

/-- **Statement 5.10** (s:smoothenergy, (e.smoothenergy), note:1239-1248): for every `D ≥ 1` there is
`C(N,D)` such that for every flow and every `m` for which `U_m` is defined, every mixed derivative of
order `1 ≤ j ≤ 5` of `H_m - S_m` with unit fields at given links has `L^D(μ_m)` norm at most
`C exp(-(log β_m)^D)`; the coordinate derivatives in every orthonormal basis satisfy the same bound
with another constant `C(N, D)`; for `U`-dependent unit fields, the derivative is a combination with
coefficients bounded by one of the basis derivatives (for arbitrary choices) and, if the fields depend
measurably on `U`, satisfies the bound times `(N²-1)^j`. Differences from the note: the six continuous
derivatives of `H_m - S_m` are stated (used by 6.16, which does not cite 5.7); measurability is stated;
the constancy of `H_0 - S_0` (proof, note:1247) is included. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  MixedStmt K ∧ CoordStmt K ∧ BaseStmt K

end SmoothEnergy

/-! ## Statement 5.11 (s:cubegauge) -/

namespace CubeGauge

/-- The cube `Ỹ = z + {0, …, d-1}⁴` of a torus, with the corner `z` and the side `d` (the number of its
points on an axis: Statement 6.8 uses `Ỹ = {bo + z : |z_α| ≤ r}` with the side `d = 2r + 1`,
note:1511). -/
def InCornerCube {L : ℕ+} (z : Pt (Torus L)) (d : ℕ) (x : Pt (Torus L)) : Prop :=
  ∀ α, (x α - z α).val < d

/-- **Statement 5.11** (s:cubegauge, l.cubegauge, note:1250-1266): there is `C > 0` such that for every
pair of tori of sides `L_f = b L_c`, every cube `Ỹ` of the fine torus with corner `z` and side `d`,
`1 ≤ d`, `2d < L_f`, there is a gauge transformation `g̃(U)`, a continuous function of the fine field
`U`, such that for every `δ ≥ 0` and every `U` with `|U(p)| ≤ δ` for all plaquettes with vertices in `Ỹ`:
(i) `|(g̃U)_f| ≤ 3dδ` for every link `f` internal to `Ỹ`; (ii) if `Cdδ ≤ 1` and `e` is a coarse link from
`y` to `y'` such that `Ỹ` contains all points within distance `(R_0+2)b` of `by`, then `Q_e(U,ω)` and
`Q_e(g̃U, ω)` do not depend on `ω`, `Q_e(g̃U, ω) = g̃(by) Q_e(U,ω) g̃(by')⁻¹` and `|Q_e(g̃U, ω)| ≤ Cdδ`.
Difference from the note: `g̃` is chosen before `δ` (the construction in the proof does not use `δ`),
which is stronger; `C > 0` is stated. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Lc Lf : ℕ+) (h : (Lf : ℕ) = K.b * Lc) (z : Pt (Torus Lf)) (d : ℕ),
    1 ≤ d → 2 * d < (Lf : ℕ) →
    ∃ gt : Field (Torus Lf) (SU N) → Gauge (Torus Lf) N, Continuous gt ∧
      ∀ (δ : ℝ) (U : Field (Torus Lf) (SU N)), 0 ≤ δ →
        (∀ p : Plaq (Torus Lf), PlaqWithin (InCornerCube z d) p → absSU (hol U p) ≤ δ) →
        (∀ f ∈ linksWithin (InCornerCube z d), absSU (gaugeAct (gt U) U f) ≤ 3 * d * δ) ∧
        (C * d * δ ≤ 1 → ∀ e : Link (Torus Lc),
          (∀ x : Pt (Torus Lf), pdist x (coarsePt h e.1) ≤ (K.R₀ + 2) * K.b → InCornerCube z d x) →
          (∀ ω ω' : Ω Lc, K.Q h U ω e = K.Q h U ω' e) ∧
          (∀ ω ω' : Ω Lc, K.Q h (gaugeAct (gt U) U) ω e = K.Q h (gaugeAct (gt U) U) ω' e) ∧
          ∀ ω : Ω Lc,
            K.Q h (gaugeAct (gt U) U) ω e =
                gt U (coarsePt h e.1) * K.Q h U ω e * (gt U (coarsePt h e.tgt))⁻¹ ∧
              absSU (K.Q h (gaugeAct (gt U) U) ω e) ≤ C * d * δ)

end CubeGauge

/-! ## Statement 5.13 (s:treegauge), with the claims of Definition 5.12 -/

namespace TreeGauge

/-- Statement 5.13 on `ℤ⁴`, for the cube `Y` with centre `o` and integer radius `R ≥ 1` (note:1271-1294):
a gauge transformation `g` changes `U[o, o+z]` into `g(o) U[o, o+z] g(o+z)⁻¹` (every `z`); on a link
`e` of `Y` (both endpoints in `Y`), `(g_U U)_e` is the holonomy `U[o,x] U_e U[o,x']⁻¹` of the loop of `e`
(Definition 5.12, note:1277); on the links of `Y`, `g_{gU} gU` is the conjugate of `g_U U` by `g(o)`; and
(e.treegauge): `|(g_U U)_e| ≤ 3R δ` for every link `e` of `Y` if `|U(p)| ≤ δ` for every plaquette with
vertices in `Y`. -/
def ZStmt (N : ℕ) : Prop :=
  ∀ (o : Pt ℤ) (R : ℕ), 1 ≤ R →
    (∀ (g : Gauge ℤ N) (U : Field ℤ (SU N)) (z : Pt ℤ),
      pathProd (gaugeAct g U) o z = g o * pathProd U o z * (g (o + z))⁻¹) ∧
    (∀ (U : Field ℤ (SU N)) (e : Link ℤ), InCube o R e.1 → InCube o R e.tgt →
      gaugeAct (treeGaugeZ o R U) U e = loopHol U o (e.1 - o) e.2) ∧
    (∀ (g : Gauge ℤ N) (U : Field ℤ (SU N)) (e : Link ℤ), InCube o R e.1 → InCube o R e.tgt →
      gaugeAct (treeGaugeZ o R (gaugeAct g U)) (gaugeAct g U) e =
        g o * gaugeAct (treeGaugeZ o R U) U e * (g o)⁻¹) ∧
    ∀ (U : Field ℤ (SU N)) (δ : ℝ),
      (∀ p : Plaq ℤ, PlaqWithin (InCube o R) p → absSU (hol U p) ≤ δ) →
      ∀ e : Link ℤ, InCube o R e.1 → InCube o R e.tgt →
        absSU (gaugeAct (treeGaugeZ o R U) U e) ≤ 3 * R * δ

/-- Statement 5.13 on a torus of side `L > 4R`, for the cube `Y = {o + z : |z_α| ≤ R}` (`InCubeT`) with
centre `o` and integer radius `R ≥ 1` and its tree gauge `torusTreeGauge o R` (note:1281, 1294): the
covariance of path products and of loop holonomies (every `z`); on a link `e` of `Y`, `(g_U U)_e` is the
holonomy of the loop of `e`, with `z` the representative of `e.1 - o` of least absolute value; the
covariance of `g_U U` on the links of `Y`; and (e.treegauge), both for `g_U U` on the links of `Y` and for
the loop holonomies `loopHol U o z i` of the links `(o + z, i)` with `|z_α|, |z_α + δ_{αi}| ≤ R` (the form
read by `Bfield`, Statement 8.4). -/
def TStmt (N : ℕ) : Prop :=
  ∀ (L : ℕ+) (o : Pt (Torus L)) (R : ℕ), 1 ≤ R → 4 * R < (L : ℕ) →
    (∀ (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) (z : Pt ℤ),
      pathProd (gaugeAct g U) o z = g o * pathProd U o z * (g (o + proj L z))⁻¹) ∧
    (∀ (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) (z : Pt ℤ) (i : Dir),
      loopHol (gaugeAct g U) o z i = g o * loopHol U o z i * (g o)⁻¹) ∧
    (∀ (U : Field (Torus L) (SU N)) (e : Link (Torus L)), LinkOfCubeT o R e →
      gaugeAct (torusTreeGauge o R U) U e = loopHol U o (fun α => (e.1 α - o α).valMinAbs) e.2) ∧
    (∀ (g : Gauge (Torus L) N) (U : Field (Torus L) (SU N)) (e : Link (Torus L)), LinkOfCubeT o R e →
      gaugeAct (torusTreeGauge o R (gaugeAct g U)) (gaugeAct g U) e =
        g o * gaugeAct (torusTreeGauge o R U) U e * (g o)⁻¹) ∧
    ∀ (U : Field (Torus L) (SU N)) (δ : ℝ),
      (∀ p : Plaq (Torus L), PlaqWithin (InCubeT o R) p → absSU (hol U p) ≤ δ) →
      (∀ e : Link (Torus L), LinkOfCubeT o R e →
        absSU (gaugeAct (torusTreeGauge o R U) U e) ≤ 3 * R * δ) ∧
      ∀ (z : Pt ℤ) (i : Dir), InCube 0 R z → InCube 0 R (z + unit i) →
        absSU (loopHol U o z i) ≤ 3 * R * δ

/-- The claim of Definition 5.12 used in Step 2 of 8.7 (note:1871, "the loops of the links of `Y` consist
of links of `Y`"): for the box of `ℤ⁴` with centre `o` and radius `R`, if a field `V` of `ℤ⁴` agrees with
the periodic extension of a torus field `U` on the links with both endpoints in the box, then the loop
holonomies of the links `(o + z, i)` of the box agree: `U[π o, ·]`-loops on the torus equal the
`V[o, ·]`-loops on `ℤ⁴`. -/
def TransferStmt (N : ℕ) : Prop :=
  ∀ (L : ℕ+) (o : Pt ℤ) (R : ℕ) (U : Field (Torus L) (SU N)) (V : Field ℤ (SU N)),
    (∀ f : Link ℤ, InCube o R f.1 → InCube o R f.tgt → V f = U (projLink L f)) →
    ∀ (z : Pt ℤ) (i : Dir), InCube 0 R z → InCube 0 R (z + unit i) →
      loopHol U (proj L o) z i = loopHol V o z i

/-- The loops of the links of a cube (Statement 5.13 of the corrected note, the working note for M1:1294;
used for Statement 8.3, Steps 2 and 3): for the cube of `ℤ⁴` with
centre `o` and integer radius `R ≥ 1` and its link `e = (o + z, i)` (both end points in the cube), the
loop of `e` is the ordered product, with signs, of a list of at most `8R + 1` links, and of at most
`8r + 9` links if `|z_α| ≤ r` for every `α`; they are links of the cube, with both end points within
distance `r + 1` of `o`. The list does not depend on the group or on the field: for every group `G` and
every `U : Link ℤ → G`, `loopHol U o z i` is the product of `U f` (sign `true`) or `(U f)⁻¹` (sign
`false`) along it. So `𝒲_0(A)_e` (`W0`, the additive group) is the sum of `±A_f` along the list, and
`(g_V V)_e` is the ordered product of `exp(±sA_f)` for `V = exp(sA)`. -/
def LoopStmt : Prop :=
  ∀ (o : Pt ℤ) (R : ℕ), 1 ≤ R → ∀ (z : Pt ℤ) (i : Dir), InCube 0 R z → InCube 0 R (z + unit i) →
    ∃ l : List (Link ℤ × Bool), l.length ≤ 8 * R + 1 ∧
      (∀ r : ℕ, InCube 0 r z → l.length ≤ 8 * r + 9) ∧
      (∀ f ∈ l, InCube o R f.1.1 ∧ InCube o R f.1.tgt ∧
        ∀ r : ℕ, InCube 0 r z → InCube o (r + 1) f.1.1 ∧ InCube o (r + 1) f.1.tgt) ∧
      ∀ (G : Type) [Group G] (U : Link ℤ → G),
        loopHol U o z i = (l.map fun f => if f.2 then U f.1 else (U f.1)⁻¹).prod

/-- The loops of the links of a cube of a torus (the torus half of the corrected 5.13):
on a torus of side `L > 4R`, for the cube with centre `o` and integer radius `R ≥ 1` and its
link `e`, at distance `r = |e.1 - o|` from `o`, there is a list of at most `min(8r + 9, 8R + 1)` signed
links of the cube, with both end points within distance `r + 1` of `o`, such that for every field `U`
the value `(g_U U)_e` is the ordered product of `U_f` (sign `true`) or `U_f⁻¹` (sign `false`) along it.
So two fields which agree on the links of the cube have the same `g_U U` on the links of the cube. -/
def LoopTStmt (N : ℕ) : Prop :=
  ∀ (L : ℕ+) (o : Pt (Torus L)) (R : ℕ), 1 ≤ R → 4 * R < (L : ℕ) →
    ∀ e : Link (Torus L), LinkOfCubeT o R e →
      ∃ l : List (Link (Torus L) × Bool),
        let r := pdist e.1 o
        l.length ≤ min (8 * r + 9) (8 * R + 1) ∧
        (∀ a ∈ l, LinkOfCubeT o R a.1 ∧ LinkOfCubeT o (r + 1) a.1) ∧
        ∀ U : Field (Torus L) (SU N), gaugeAct (torusTreeGauge o R U) U e =
          (l.map fun a => if a.2 then U a.1 else (U a.1)⁻¹).prod

/-- **Statement 5.13** (s:treegauge, covariance and (e.treegauge), note:1284-1297), with the claims of
Definition 5.12 (d.tree, note:1268-1282) which its consumers 6.16, 8.3, 8.4 and 8.7 use: the loop
holonomy form of `g_U U`, the locality of the loops, and their links on `ℤ⁴` (`LoopStmt`) and on the
torus (`LoopTStmt`), the corrected 5.13. -/
def Stmt (N : ℕ) : Prop := ZStmt N ∧ TStmt N ∧ TransferStmt N ∧ LoopStmt ∧ LoopTStmt N

end TreeGauge

end YMFlow
