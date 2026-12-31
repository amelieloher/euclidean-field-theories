module

public import YMFlow.M1.Defs.Common

/-!
# Statements 2.9-2.13, 2.19 and 3.1 of the working note for M1

`Mixed.Stmt` is 2.9 (s:mixed), `Commutant.Stmt` 2.10 (s:commutant), `Weak.Stmt` 2.11 (s:weak),
`Base.Stmt` 2.12 (s:base), `Side.Stmt` 2.13 (s:side), `DerivNorm.Stmt` 2.19 (s:derivnorm) and
`Levels.Stmt` 3.1 (s:levels). Constants in the order: `N`, `ε`, the construction `K`,
the parameters of the statement, the existential constants, then the flow, the level and the
objects. These are statements, not theorems: nothing here is proved.

`Lowest.Stmt` is 2.20 (s:lowest; written by M1DC/M1DEF3, moved here from lean/tests/SixStatements.lean by
M1INT). The conjugation `adSU` of 2.10 is defined in Defs/Common.lean (M1INT).

New definitions (each with a doc string): `Mixed.logProd` (the map
`t ↦ log(exp(t_k X_k)⋯exp(t_1 X_1))` of 2.9), `DerivNorm.weight` (the sum `Σ_X exp(ν d(X)) ‖a_X‖_{C^l}`
of 2.19).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Statement 2.10 (s:commutant) -/

namespace Commutant

/-- Statement 2.10 (s:commutant, note:326-335): (1) a real linear `L : 𝔰𝔲(N) → 𝔰𝔲(N)` which commutes
with every `Ad_V` is `λ id` with real `λ`; (2) a real bilinear form `B` on `𝔰𝔲(N)` invariant under
conjugation is `λ⟨X, Y⟩`; (3) the only `X` with `V X V⁻¹ = X` for all `V` is `0`; (4) every linear
functional invariant under conjugation is `0`. Difference from the note: no hypothesis `N ≥ 2`; for
`N ≤ 1` the Lie algebra is `0` and the four claims are trivial. -/
def Stmt (N : ℕ) : Prop :=
  (∀ L : Lie N →ₗ[ℝ] Lie N, (∀ (V : SU N) (X : Lie N), L (adSU V X) = adSU V (L X)) →
    ∃ c : ℝ, L = c • LinearMap.id) ∧
  (∀ B : Lie N →ₗ[ℝ] Lie N →ₗ[ℝ] ℝ,
    (∀ (V : SU N) (X Y : Lie N), B (adSU V X) (adSU V Y) = B X Y) →
    ∃ c : ℝ, ∀ X Y : Lie N, B X Y = c * inner ℝ X Y) ∧
  (∀ X : Lie N, (∀ V : SU N, adSU V X = X) → X = 0) ∧
  (∀ f : Lie N →ₗ[ℝ] ℝ, (∀ (V : SU N) (X : Lie N), f (adSU V X) = f X) → f = 0)

end Commutant

/-! ## Statement 2.9 (s:mixed) -/

namespace Mixed

/-- The map `t ↦ log(exp(t_k X_k)⋯exp(t_1 X_1))` of the last claim of Statement 2.9, `t ∈ ℝ^k`
(the maximum norm of `Fin k → ℝ`); the factor of `X_1` acts first. The logarithm is the Core's
`logSU` (the logarithm series projected to `𝔰𝔲(N)`), which near the identity is the `C^∞` local
inverse of `exp` (`LogRadius`). -/
def logProd {k : ℕ} (Xs : Fin k → Lie N) (t : Fin k → ℝ) : Lie N :=
  logSU ((List.ofFn fun i : Fin k => expSU (t (Fin.rev i) • Xs (Fin.rev i))).prod)

/-- Statement 2.9, first claim, with the constant `C = C(N, j)`: for a `C^j` function `G` of the links of
a finite set `X`, unit fields `A_i` at links `e_i` and a field `U`, every bound `M` on
`|D^iG(U)[Ã_1, …, Ã_i]|`, `1 ≤ i ≤ j`, over the directions `Ã_l : X → 𝔰𝔲(N)` with `|Ã_l| ≤ 1` which
vanish outside `{e_1, …, e_j}`, gives `|∂_{A_1}⋯∂_{A_j}G(U)| ≤ C M`. The note's maximum of suprema is
written as "every bound `M`", so that no real supremum (which is `0` when unbounded) appears. The
lattice is any commutative ring `R` (the torus `Λ_m` and `ℤ⁴` are used). -/
def Bound (N j : ℕ) (C : ℝ) : Prop :=
  ∀ (R : Type) [CommRing R] [DecidableEq R] (X : Finset (Link R)) (G : Field R (SU N) → ℝ),
    DependsOn G (X : Set (Link R)) → IsCk (j : WithTop ℕ∞) G X →
    ∀ (es : Fin j → Link R) (As : Fin j → Field R (Lie N)), (∀ i, IsUnitFieldAt (es i) (As i)) →
    ∀ (U : Field R (SU N)) (M : ℝ),
      (∀ i : ℕ, 1 ≤ i → i ≤ j → ∀ At : Fin i → X → Lie N, (∀ l e, ‖At l e‖ ≤ 1) →
        (∀ l (e : X), (e : Link R) ∉ Set.range es → At l e = 0) → |derivX G X U i At| ≤ M) →
      |mixedDeriv G As U| ≤ C * M

/-- Statement 2.9, second claim: if the links `e_1, …, e_j` are distinct, then
`∂_{A_1}⋯∂_{A_j}G(U) = D^jG(U)[A_1, …, A_j]` (the chart derivative along `X`, applied to the
restrictions of the `A_i` to `X`). -/
def Distinct (N j : ℕ) : Prop :=
  ∀ (R : Type) [CommRing R] [DecidableEq R] (X : Finset (Link R)) (G : Field R (SU N) → ℝ),
    DependsOn G (X : Set (Link R)) → IsCk (j : WithTop ℕ∞) G X →
    ∀ (es : Fin j → Link R) (As : Fin j → Field R (Lie N)), (∀ i, IsUnitFieldAt (es i) (As i)) →
    Function.Injective es →
    ∀ U : Field R (SU N), mixedDeriv G As U = derivX G X U j fun i (e : X) => As i e

/-- Statement 2.9, last claim, with the constant `C = C(N, j)`: for `1 ≤ k ≤ j` and `X_1, …, X_k ∈ 𝔰𝔲(N)`
with `|X_i| ≤ 1`, the map `logProd Xs` is `C^∞` at `0`, its derivative at `0` is
`t ↦ Σ_i t_i X_i`, and its derivatives of order at most `j` at `0` have norm at most `C`. -/
def LogProd (N j : ℕ) (C : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ j → ∀ Xs : Fin k → Lie N, (∀ i, ‖Xs i‖ ≤ 1) →
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (logProd Xs) 0 ∧
    HasFDerivAt (logProd Xs)
      (∑ i, (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (Xs i)) 0 ∧
    ∀ i ≤ j, ‖iteratedFDeriv ℝ i (logProd Xs) 0‖ ≤ C

/-- Statement 2.9 (s:mixed, note:311-324): for every `j ≥ 1` there is `C(N, j) > 0` with the three
claims `Bound`, `Distinct`, `LogProd`. Differences from the note: the supremum of the first claim is
written as "every bound `M`" (no default value); the set of links of `G` is a named finite set `X`
(`DependsOn`), and the directions `Ã_l` are fields on `X`; the claim on distinct links is stated for
`C^j` functions (the note's standing hypothesis). The three claims share one constant, as in the
note (`C(N,j)`). -/
def Stmt (N : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, 0 < C ∧ Bound N j C ∧ Distinct N j ∧ LogProd N j C

end Mixed


/-! ## Statement 2.11 (s:weak) -/

namespace Weak

/-- Statement 2.11 (s:weak, note:339-348): for every flow and every `m` such that `U_{m+1}` is
defined, `β_{m+1} < β_m ≤ β_{m+1} + 2κ_b`, `κ_b = κ log b`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) →
    F.βs (m + 1) < F.βs m ∧ F.βs m ≤ F.βs (m + 1) + 2 * (kappa N * Real.log K.b)

end Weak

/-! ## Statement 2.12 (s:base) -/

namespace Base

/-- Statement 2.12 (s:base, note:350-359): `β_* ≥ 6 + (1 - 2ε)κ_b`; in every flow `β_0 ≥ 3`, Wilson's
energy `H_0` is admissible with coefficient `β_0` and the constants of the construction, and
`β_m ≥ 3` for every defined level `m`. (With the structure `Flow`, the data of the level `0` are a
field of the flow; the clause is kept because the note states it and Statement 5.4 cites it.) -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  6 + (1 - 2 * ε) * (kappa N * Real.log K.b) ≤ K.βstar ∧
  ∀ F : Flow K, 3 ≤ F.βs 0 ∧
    (∀ h0 : F.Def 0, IsAdmissible K.c K.C K.Cj (F.βs 0) (F.energyAt 0 h0)) ∧
    ∀ m : ℕ, F.Def m → 3 ≤ F.βs m

end Base

/-! ## Statement 2.13 (s:side) -/

namespace Side

/-- Statement 2.13 (s:side, note:361-366): if `U_m` is defined, then `β_m ≤ 2h_m + 2κ_b` and
`L/ℓ_m ≥ b^{n-m} ≥ exp((β_m/2 - β_* - κ_b)/κ)`; `L/ℓ_m` is the side `F.side m = b^{n-m} L'`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ (F : Flow K) (m : ℕ), F.Def m →
    F.βs m ≤ 2 * hseq N K.b K.βstar F.n m + 2 * (kappa N * Real.log K.b) ∧
    (K.b : ℝ) ^ (F.n - m) ≤ ((F.side m : ℕ) : ℝ) ∧
    Real.exp ((F.βs m / 2 - K.βstar - kappa N * Real.log K.b) / kappa N) ≤ (K.b : ℝ) ^ (F.n - m)

end Side

/-! ## Statement 2.19 (s:derivnorm) -/

namespace DerivNorm

/-- `Σ_X exp(ν d(X)) ‖a_X‖_{C^l}` (note, Statement 2.19), in `ℝ≥0∞`; `d(X)` is the diameter of
`X ∪ {0}` (`dOrigin`). -/
def weight (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (ν : ℝ) (l : ℕ) : ℝ≥0∞ :=
  ∑' X : Finset (Link ℤ), ENNReal.ofReal (Real.exp (ν * dOrigin X)) * cNorm (a X) X l

/-- Statement 2.19 (s:derivnorm, note:520-525), (e.derivnorm). (1) For every `l ≥ 1` and `ν > 0` there
is `C(l, ν) > 0` such that for every family `(a_X)` of `C^l` functions, `a_X` a function of the links
of `X`, with `Σ_X exp(ν d(X)) ‖a_X‖_{C^l} < ∞`, the sum `D^lW(1)` of the forms of the terms
`a_X ∘ θ_x` converges absolutely at every tuple of links (`CoverFormSummable`) and
`‖D^lW(1)‖_{ν/2} ≤ C(l,ν) Σ_X exp(ν d(X)) ‖a_X‖_{C^l}`. (2) If moreover every `a_X` is gauge
invariant and `C^1`, then `D^1W(1) = 0`, and, when `Σ_X ‖a_X‖_{C^1} < ∞`, the torus sum
`W^Λ = Σ_{x∈Λ} Σ_X a_X ∘ θ_x` on every torus has the derivative `0` at the flat field (`HasFDerivAt`,
so that the value is not Mathlib's default). Differences from the note: the note's "local action"
(part (i) of Definition d.admissible, `a_X(1) = 0`, invariance of `W`) is replaced by what the proof
uses: dependence on `X` and `C^l` for (1), in addition gauge invariance for (2); the torus claim
assumes only `Σ_X ‖a_X‖_{C^1} < ∞` (implied by the weighted sum). -/
def Stmt (N : ℕ) : Prop :=
  (∀ (l : ℕ) (hl : 1 ≤ l) (ν : ℝ), 0 < ν → ∃ C : ℝ, 0 < C ∧
    ∀ a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ,
      (∀ X, DependsOn (a X) (X : Set (Link ℤ))) → (∀ X, IsCk (l : WithTop ℕ∞) (a X) X) →
      weight a ν l ≠ ⊤ →
      (∀ es, CoverFormSummable a l es) ∧
        (coverForm a l hl).wnorm (ν / 2) ≤ ENNReal.ofReal C * weight a ν l) ∧
  ∀ a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ,
    (∀ X, DependsOn (a X) (X : Set (Link ℤ))) → (∀ X, IsCk 1 (a X) X) → (∀ X, GaugeInv (a X)) →
    coverForm a 1 le_rfl = 0 ∧
    ((∑' X : Finset (Link ℤ), cNorm (a X) X 1) ≠ ⊤ →
      ∀ L : ℕ+, HasFDerivAt (chart (torusSum a (L := L)) Finset.univ 1)
        (0 : (↥(Finset.univ : Finset (Link (Torus L))) → Lie N) →L[ℝ] ℝ) 0)

end DerivNorm

/-! ## Statement 2.20 (s:lowest) -/

namespace Lowest

/-- Statement 2.20 (s:lowest, note:527-536; the lowest Taylor form of a gauge invariant function): for a
smooth gauge invariant function `F` of the links of a finite set `X`, `D¹F(1) = 0`, and if `D^jF(1) = 0`
for `1 ≤ j < k` then `D^kF(1)` vanishes on gradients (`Form.VanishesOnGrad`, in any argument: the form
is symmetric). Smooth is `C^∞`, `((⊤ : ℕ∞) : WithTop ℕ∞)`, not analytic. (Written by M1DC/M1DEF3;
moved from lean/tests/SixStatements.lean.) -/
def Stmt (N : ℕ) : Prop :=
  ∀ (X : Finset (Link ℤ)) (F : Field ℤ (SU N) → ℝ),
    DependsOn F (X : Set (Link ℤ)) → IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) F X → GaugeInv F →
    derivForm F X 1 = 0 ∧
    ∀ k : ℕ, 1 ≤ k → (∀ j, 1 ≤ j → j < k → derivForm F X j = 0) →
      (derivForm F X k).VanishesOnGrad

end Lowest

/-! ## Statement 3.1 (s:levels) -/

namespace Levels

/-- Statement 3.1 (s:levels, note:547-577): for every `c_* ∈ (0, 1]` there is `β̄₁ ≥ β_*` with the
conclusions (i)-(v) (`LevelsHold`, which also contains `β̄₁ ≥ β_*`), and,
as the note says ("the flow `(n, L/bⁿ, β)`"), for every `β ≥ β̄₁` and every multiple `L` of `L₂` this
flow exists (a flow with `n` steps, `L' = L/bⁿ` and `β_0 = β`). `LevelsHold` quantifies over every
flow with these parameters, which is the note's flow because every flow with these parameters
satisfies (e.rough). -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 → ∃ βbar1 : ℝ, LevelsHold K cstar βbar1 ∧
    ∀ β : ℝ, βbar1 ≤ β → ∀ L : ℕ+, (K.sideM1 β : ℕ) ∣ (L : ℕ) → ∃ F : Flow K, F.IsLevelFlow β L

end Levels

end YMFlow
