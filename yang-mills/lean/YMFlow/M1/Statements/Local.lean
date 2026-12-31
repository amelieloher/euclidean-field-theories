module

public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Gauge
public import YMFlow.M1.Defs.Cstar
public import YMFlow.M1.Statements.Step

/-!
# Statements 8.2, 8.3, 8.4, 8.5, 8.8 and 8.9 of the working note for M1

`PolyLocal.Stmt` is 8.2 (s:polylocal; first written as a sample, moved here from
tests/SixStatements.lean without change), `TreePoly.Stmt` is 8.3 (s:treepoly), `Bmoments.Stmt`
is 8.4 (s:bmoments), `ManySteps.Stmt` is 8.5 (s:manysteps), `LocalFn.Stmt` is 8.8 (s:localfn), `Plaquette.Stmt` is 8.9 (s:plaquette). Constants in
a fixed order. The standing hypotheses of Section 8 (note:1756) are explicit: a value
`c_*` (for 8.4, which precedes Definition 8.6, every `c_* ∈ (0,1]`; for 8.8 and 8.9 a value of
Definition 8.6, `IsCstar`), a threshold `β̄₁` with the conclusions of Statement 3.1 (`LevelsHold`),
`β ≥ β̄₁`, a multiple `L` of `L₂` and a flow `(n, L/bⁿ, β)` (`IsLevelFlow`). Nothing here is proved.

Auxiliary definitions: `boxRestrict` (`1_Y B`), `SmallPlaqT` (the event of small plaquettes of 8.4,
through `PlaqWithin` of Defs/Common, the same object as in 5.11 and 5.13), `supNormE` (`|B|` in
`[0,∞]`), `gaussLeading` (`E[P_k(A_M)]`). The plaquette objects `expM`, `covM`, `plaqJ`, `plaqFn`
and `gammaM` are in Defs/Common, shared with 4.18 and 9.1. A first version of `gammaM` was
the double sum `Σ_e Σ_e' (curl* 1_p)(e) C(e,e') (curl* 1_{p+je_4})(e')`; the shared one is the same
sum over the four links of each plaquette with the signs of `curl` (`curlCov`), the object of 4.18.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Auxiliary definitions -/

/-- `1_Y B`: the field `B` on the links of the box `Y = {x ∈ ℤ⁴ : |x_α| ≤ R}` (both endpoints in `Y`,
`InBox`) and `0` on the other links (note, 8.3). -/
def boxRestrict (R : ℕ) (B : Field ℤ (Lie N)) : Field ℤ (Lie N) := by
  classical
  exact fun e => if InBox R e then B e else 0

/-- The event of Statement 8.4 (note:1824): `|U(p)| ≤ t` for every plaquette with vertices in the cube
of centre `0` and radius `R` (`PlaqWithin`: both endpoints of its four links in the cube). -/
def SmallPlaqT {L : ℕ+} (R : ℕ) (t : ℝ) (U : Field (Torus L) (SU N)) : Prop :=
  ∀ p : Plaq (Torus L), PlaqWithin (InCubeT 0 R) p → absSU (hol U p) ≤ t

/-- `|B| = sup_e |B_e|` in `[0, ∞]` (note, 8.4: "`|B_{m'}| = max_e |B_{m'}(U_{m'})_e|`"). -/
def supNormE (B : Field ℤ (Lie N)) : ℝ≥0∞ := ⨆ e, ‖B e‖ₑ

/-- `E[P_k(A_M)]` with `P_k = D^kG(1)/k!` and `A_M` the centred Gaussian field with the covariance
kernel of `C_{K_M}` (note, 8.8; the formula of `formGaussExp`): `G` a function of the links of `X`. -/
def gaussLeading (p : BlockParams) (M k : ℕ) (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) : ℝ :=
  formGaussExp (derivForm G X k) 0 (covKernel (Kseq p M).transInv) / (k.factorial : ℝ)

/-! ## Statement 8.2 (s:polylocal, note:1769) -/

namespace PolyLocal

/-- Statement 8.2 (local polynomials): in the setting of Definition 6.6 at the level `m` (`U_{m+1}`
defined) with a cube which contains the coarse point `0` and whose centre satisfies
`|o| ≤ (log α)^4`, `α = β_m`: `0` is an admissible centre; for a finite set `X` of links of `ℤ⁴` outside
the tree, mapped injectively to the fine torus, and a polynomial `P` of degree at most `d` with
`‖P‖°_ν ≤ 1` whose forms vanish when one of their links is not in `X`, the reduction of `X` avoids the
tree of `Λ_m`, and `f = (N²-1)^{-d} P`, read as a polynomial in the fine field, is local at `{0}` with
rate `ν`, has degree at most `d`, and at every fine field `A` which vanishes on the tree (and every
coarse field `B`) has the value `(N²-1)^{-d} P(per A)` (`localEval`; the degree and the value are used
by 8.7 when it passes `f` to 6.14). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (ν : ℝ), 0 ≤ ν → ∀ (d : ℕ) (F : Flow K) (m : ℕ) (hm : F.Def (m + 1))
    (c₁ : ℝ), LogRadius N c₁ → ∀ (χ₀ : ℝ → ℝ), CutoffSpec χ₀ →
    ∀ (D : ℝ) (S : EventSetting F m hm c₁ χ₀ D),
      InCubeT S.o S.RY 0 → (pdist 0 S.o : ℝ) ≤ Real.log (F.βs m) ^ 4 →
      ∀ (X : Finset (Link ℤ)), (∀ e ∈ X, ¬ inTree K.b e) →
        Set.InjOn (projLink (F.side m)) (X : Set (Link ℤ)) →
        ∀ P : Poly N d, P.wnorm ν ≤ 1 →
          (∀ l es, (∃ i : Fin l, es i ∉ X) → P.coef l es = 0) →
          AdmissibleCentres S.o S.RY (F.βs m) {0} ∧
          (∀ e ∈ X, ¬ inTreeT K.b (projLink (F.side m) e)) ∧
          let f := ((N ^ 2 - 1 : ℝ) ^ d)⁻¹ • P.toLocal K.b (F.side (m + 1)) (F.side m) X
          IsLocalAt (F.side_succ hm) f {0} ν ∧ f.totalDegree ≤ d ∧
          ∀ (A : Field (Torus (F.side m)) (Lie N)) (B : Field (Torus (F.side (m + 1))) (Lie N)),
            (∀ e, inTreeT K.b e → A e = 0) →
            localEval f A B = ((N ^ 2 - 1 : ℝ) ^ d)⁻¹ * P.eval (periodic (F.side m) A)

end PolyLocal

/-! ## Statement 8.3 -/

namespace TreePoly

/-- **Statement 8.3** (s:treepoly, note:1780-1816). For `N ≥ 2` (the note's standing assumption; for
`N = 0` every `|V|` is `√2` and the first claim fails) and the radius `c₁` of Statement 2.8 there is
`c_W ∈ (0,1]`, depending only on `N` and `c₁`, such that for every `ν > 0` and integer `d ≥ 0` there is
`C`, depending on `N`, `d`, `ν` and `c₁`, with (the note fixes `c₁` in Statement 2.8, depending only
on `N`, and every consumer applies this statement to that one radius, so there `C = C(N,d,ν)`
): for integers `R ≥ 1`, reals `r_A ≥ 1`, polynomials `P` of degree at most `d` with
`‖P‖°_ν < ∞` vanishing on gradients, fields `A` on `ℤ⁴` with finite support and `|A_e| ≤ r_A`, and
`0 < s ≤ c_W/(R r_A)`, with `V = exp(sA)`:
* `|(g_V V)_e| < c₁` for every link `e` of `Y` (the loop holonomy `loopHol V 0`);
* `|P(1_Y 𝒲^s(A)) - P(A)| ≤ C ‖P‖°_ν ((R r_A)^{d+1} s + r_A^d e^{-νR/2})` (`𝒲^s` = `Wlog s c₁`). -/
def Stmt (N : ℕ) : Prop :=
  2 ≤ N → ∀ c₁ : ℝ, LogRadius N c₁ → ∃ cW : ℝ, 0 < cW ∧ cW ≤ 1 ∧
    ∀ ν : ℝ, 0 < ν → ∀ d : ℕ, ∃ C : ℝ, ∀ (R : ℕ) (rA : ℝ), 1 ≤ R → 1 ≤ rA →
    ∀ P : Poly N d, P.wnorm ν ≠ ⊤ → P.VanishesOnGrad →
    ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → (∀ e, ‖A e‖ ≤ rA) →
    ∀ s : ℝ, 0 < s → s ≤ cW / (R * rA) →
      (∀ e, InBox R e → absSU (loopHol (expField (s • A)) 0 e.1 e.2) < c₁) ∧
      |P.eval (boxRestrict R (Wlog s c₁ A)) - P.eval A| ≤
        C * (P.wnorm ν).toReal * (((R : ℝ) * rA) ^ (d + 1) * s + rA ^ d * Real.exp (-(ν * R / 2)))

end TreePoly

/-! ## Statement 8.4 -/

namespace Bmoments

/-- **Statement 8.4** (s:bmoments, note:1818-1827), with the standing hypotheses of Section 8 for every
`c_* ∈ (0,1]` (8.4 precedes Definition 8.6, note:1756). For the radius `c₁` there are `c > 0`, a
threshold `A₀ ≥ 3`, `C₀` and `C(p)` (`Cp`), depending only on the construction and `c₁`, chosen before
`c_*`, `β̄₁` and `X₀` (as in `Backstep.Stmt`), such that for every `M ≤ m' ≤ M + i_*`, with
`R_Y = ⌈(log β_M)^6⌉`, `B_{m'}(U) = Bfield β_{m'} c₁ X₀ R_Y U` and `t = β_{m'}^{-1/2}(log β_{m'})²`, if
`β_M ≥ A₀` (the note's scope: the cube is defined for large `β_M`):
* `U ↦ B_{m'}(U)` is Borel, and `|B_{m'}(U)_e| ≤ C₀ β_{m'}^{1/2}` for all `U`, `e`;
* the side of `Λ_{m'}` exceeds `4bR_Y`; `P[|B_{m'}| > (log β_M)^9] ≤ exp(-c(log β_M)^4)`;
  `E[(1 + |B_{m'}|)^p] ≤ C(p)(log β_M)^{9p}` for every real `p ≥ 1`; the event `SmallPlaqT R_Y t` has
  probability at least `1 - exp(-c(log β_M)^4)` (and is Borel; it is closed); and on it (for every
  field, not only almost surely, as 8.7 Step 1 uses it) `|B_{m'}| ≤ (log β_M)^9`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ c₁ : ℝ, LogRadius N c₁ → ∃ (c A₀ C₀ : ℝ) (Cp : ℝ → ℝ), 0 < c ∧ 3 ≤ A₀ ∧
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 → ∀ βbar1 : ℝ, LevelsHold K cstar βbar1 →
    ∀ X₀ : Lie N, ‖X₀‖ = 1 →
    ∀ β : ℝ, βbar1 ≤ β → ∀ L : ℕ+, (K.sideM1 β : ℕ) ∣ (L : ℕ) →
    ∀ F : Flow K, F.IsLevelFlow β L →
    ∀ m' : ℕ, K.levelM β ≤ m' → m' ≤ K.levelM β + levelIstar cstar β → ∀ hm : F.Def m',
      A₀ ≤ F.βs (K.levelM β) →
        Measurable (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) :
          Field (Torus (F.side m')) (SU N) → Field ℤ (Lie N)) ∧
        (∀ (U : Field (Torus (F.side m')) (SU N)) (e : Link ℤ),
          ‖Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U e‖ ≤ C₀ * Real.sqrt (F.βs m')) ∧
        4 * K.b * Backstep.radiusY F β < (F.side m' : ℕ) ∧
        F.law m' hm {U | ENNReal.ofReal (Real.log (F.βs (K.levelM β)) ^ 9) <
            supNormE (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U)} ≤
          ENNReal.ofReal (Real.exp (-(c * Real.log (F.βs (K.levelM β)) ^ 4))) ∧
        (∀ p : ℝ, 1 ≤ p →
          ∫⁻ U, (1 + supNormE (Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U)) ^ p ∂(F.law m' hm) ≤
            ENNReal.ofReal (Cp p * Real.log (F.βs (K.levelM β)) ^ (9 * p))) ∧
        MeasurableSet {U : Field (Torus (F.side m')) (SU N) | SmallPlaqT (Backstep.radiusY F β)
            (F.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m') ^ 2) U} ∧
        ENNReal.ofReal (1 - Real.exp (-(c * Real.log (F.βs (K.levelM β)) ^ 4))) ≤
          F.law m' hm {U | SmallPlaqT (Backstep.radiusY F β)
            (F.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m') ^ 2) U} ∧
        ∀ U : Field (Torus (F.side m')) (SU N),
          SmallPlaqT (Backstep.radiusY F β) (F.βs m' ^ (-(1 / 2 : ℝ)) * Real.log (F.βs m') ^ 2) U →
          ∀ e : Link ℤ, ‖Bfield (F.βs m') c₁ X₀ (Backstep.radiusY F β) U e‖ ≤
            Real.log (F.βs (K.levelM β)) ^ 9

end Bmoments

/-! ## Statement 8.5 -/

namespace ManySteps

/-- **Statement 8.5** (s:manysteps, note:1829-1845). For `ν > 0` and an integer `d ≥ 0` there is a
rate `c > 0` with the conclusions `ManyStepsConst` (there are `ν' > 0` and `C` such that for all
`m', i ≥ 0` and every `P` of degree at most `d` with `‖P‖°_ν ≤ 1` vanishing on gradients, `𝒥_{m',i}P`
is, on the fields of polynomial growth, a polynomial `Q` of degree at most `d` vanishing on gradients
with `|Q(0)| ≤ C`, `‖Q - Q(0)‖°_{ν'} ≤ Ce^{-ci}`, and `𝒥_{m'+i,i'}Q = 𝒥_{m',i+i'}P`); moreover, for
such `P` and every `B` of polynomial growth, the expectation `E[P(J_{m',i}B + Z_{m',i})]` is
absolutely convergent (`GaussPolyAbsConv`, note:1844 and source (3)), so that `Jexp` is the
expectation of the note and not a `tsum` default. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ManyStepsConst N K.params d ν c ∧
    ∀ (m' i : ℕ) (P : Poly N d), P.wnorm ν ≤ 1 → P.VanishesOnGrad →
      ∀ B : Field ℤ (Lie N), GrowsPoly B →
        GaussPolyAbsConv P ((Jmulti K.params m' i).act B) (scalarCov (covMulti K.params m' i))

end ManySteps

/-! ## Statement 8.8 -/

namespace LocalFn

/-- **Statement 8.8** (s:localfn, note:1920-1949), with the standing hypotheses of Section 8 (a value
`c_*` of Definition 8.6 and `β̄₁` with the conclusions of 3.1). For a smooth gauge invariant `G` of
the links of a finite set `X` of `ℤ⁴`, `k ∈ {2, 4}`, `G(1) = 0` and `D^jG(1) = 0` for `1 ≤ j < k`,
there are `β̄_G` and `C_G` such that for `β ≥ β̄_G`, every multiple `L` of `L₂` and the flow
`(n, L/bⁿ, β)`: `|β_M^{k/2} E_M[G] - E[P_k(A_M)]| ≤ C_G β_M^{-1/3}`, with `E_M[G] = E[G(Ũ_M)]`
(`expM`) and `E[P_k(A_M)]` = `gaussLeading` (`P_k = D^kG(1)/k!`, covariance kernel of `C_{K_M}`). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ cstar : ℝ, IsCstar N K.params cstar → ∀ βbar1 : ℝ, LevelsHold K cstar βbar1 →
  ∀ (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (k : ℕ), (k = 2 ∨ k = 4) →
    DependsOn G (X : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) G X → GaugeInv G → G 1 = 0 →
    (∀ j : ℕ, 1 ≤ j → j < k → derivForm G X j = 0) →
    ∃ βbarG CG : ℝ, ∀ β : ℝ, βbarG ≤ β → ∀ L : ℕ+, (K.sideM1 β : ℕ) ∣ (L : ℕ) →
      ∀ F : Flow K, F.IsLevelFlow β L → ∀ hM : F.Def (K.levelM β),
        |F.βs (K.levelM β) ^ (k / 2) * expM F (K.levelM β) hM G -
            gaussLeading K.params (K.levelM β) k G X| ≤
          CG * F.βs (K.levelM β) ^ (-(1 / 3 : ℝ))

end LocalFn

/-! ## Statement 8.9 -/

namespace Plaquette

/-- **Statement 8.9, the covariance** (note:1953-1956): with the standing hypotheses of Section 8, for
every integer `R ≥ 1` (fixed before the threshold) there are `β̄_R` and `C_R` such that for `β ≥ β̄_R`,
every multiple `L` of `L₂` and the flow `(n, L/bⁿ, β)`:
`|β_M² cov_M[F_0, F_R] - (N² - 1)/2 · γ_M(R)²| ≤ C_R β_M^{-1/3}`. -/
def PartCov (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ cstar : ℝ, IsCstar N K.params cstar → ∀ βbar1 : ℝ, LevelsHold K cstar βbar1 →
  ∀ R : ℕ, 1 ≤ R → ∃ βbarR CR : ℝ, ∀ β : ℝ, βbarR ≤ β → ∀ L : ℕ+, (K.sideM1 β : ℕ) ∣ (L : ℕ) →
    ∀ F : Flow K, F.IsLevelFlow β L → ∀ hM : F.Def (K.levelM β),
      |F.βs (K.levelM β) ^ 2 * covM F (K.levelM β) hM (plaqFn 0) (plaqFn R) -
          ((N : ℝ) ^ 2 - 1) / 2 * gammaM K.params (K.levelM β) R ^ 2| ≤
        CR * F.βs (K.levelM β) ^ (-(1 / 3 : ℝ))

/-- **Statement 8.9, the last claim** (note:1957): there is `C`, depending only on the construction,
with `0 < γ_m(0) ≤ C` for every integer `m ≥ 0`. -/
def PartGamma (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, 0 < gammaM K.params m 0 ∧ gammaM K.params m 0 ≤ C

/-- **Statement 8.9** (s:plaquette, note:1951-1970). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop := PartCov N ε K ∧ PartGamma N ε K

end Plaquette

end YMFlow
