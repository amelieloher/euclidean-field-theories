module

public import YMFlow.M1.Defs.Derivs
public import YMFlow.M1.Defs.FlowData

/-!
# Families of functions over the flows: the bound (e.everyfield) and order `u`

the working note for M1, Definition 2.18(a),(c). A family assigns to every flow and every level
in a domain (`U_m` defined, or `U_{m+1}` defined) a function of the Lie fields on a lattice (`ℤ⁴`,
`Λ_m` or `Λ_{m+1}`), and for (e.everyfield) a decomposition into terms. The definitions take the
functions themselves, with `next : Bool` selecting `Λ_m` or `Λ_{m+1}`. Formal sums
on `ℤ⁴` (whose values need not converge) have their own predicates, `IsOrderUZ` and `EveryFieldZ`,
which use only termwise derivatives.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

/-- **Order `u`** (note, Definition 2.18(c)) for functions `𝓡_m` of the Lie fields of `ℤ⁴` whose values
are defined (for formal cover sums use `IsOrderUZ`), one for every flow and every defined level:
`u ≥ 0`, and for all real `D ≥ 1` and `ε₁ > 0` there is `C(D, ε₁)`, chosen before the flow, such
that at every field of the ball `|A| ≤ (log β_m)^D` the function has three continuous derivatives
along the finite-coordinate slices (so the norm (e.norm) measures genuine derivatives:
smoothness only where 2.18(c) uses the derivatives), and `‖𝓡_m‖_D ≤ C β_m^{-u+ε₁}` (
the norm is that of the actual function, on the actual level). -/
def IsOrderU (K : Construction N ε) (u : ℝ)
    (f : ∀ (F : Flow K) (m : ℕ), F.Def m → Field ℤ (Lie N) → ℝ) : Prop :=
  0 ≤ u ∧ ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    (∀ A : Field ℤ (Lie N), (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) → SmoothSlicesAt 3 (f F m hm) A) ∧
    normD (f F m hm) (F.βs m) D ≤ ENNReal.ofReal (C * F.βs m ^ (-u + ε₁))

/-- Order `u` for functions on the tori: with `next = false`, functions on `Λ_m` for every defined
level `m`; with `next = true`, functions on `Λ_{m+1}` for every `m` with `U_{m+1}` defined. In both
cases the norm is taken with `β_m` (note, Definition 2.18(b),(c)), and the smoothness is asked at the
fields of the ball `|A| ≤ (log β_m)^D` only, as in `IsOrderU`. -/
def IsOrderUT (K : Construction N ε) (u : ℝ) (next : Bool)
    (f : ∀ (F : Flow K) (m : ℕ), F.Def (m + next.toNat) →
      Field (Torus (F.side (m + next.toNat))) (Lie N) → ℝ) : Prop :=
  0 ≤ u ∧ ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def (m + next.toNat)),
    (∀ A : Field (Torus (F.side (m + next.toNat))) (Lie N),
      (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) → SmoothSlicesAt 3 (f F m hm) A) ∧
    normD (f F m hm) (F.βs m) D ≤ ENNReal.ofReal (C * F.βs m ^ (-u + ε₁))

/-- Order `u` for **formal sums on `ℤ⁴`** given by decompositions (note, Definition 2.18(b),(c) for
functions on `ℤ⁴` which are formal cover sums, like `Ē_m` of Statement 2.17): `u ≥ 0`, and
for all real `D ≥ 1` and `ε₁ > 0` there is `C(D, ε₁)`, chosen before the flow, such that at every field
of the ball `|A| ≤ (log β_m)^D` every term has three continuous derivatives along the slices and the
termwise derivatives of orders `1, 2, 3` are absolutely summable (`Decomp.FormalSummable`), and the norm
of the termwise derivatives is `‖𝓡_m‖_D ≤ C β_m^{-u+ε₁}` (`Decomp.formalNormD`). -/
def IsOrderUZ (K : Construction N ε) (u : ℝ) (d : ∀ (F : Flow K) (m : ℕ), F.Def m → Decomp ℤ N) :
    Prop :=
  0 ≤ u ∧ ∀ D : ℝ, 1 ≤ D → ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    (∀ A : Field ℤ (Lie N), (∀ e, ‖A e‖ ≤ Real.log (F.βs m) ^ D) →
      (∀ i, SmoothSlicesAt 3 ((d F m hm).term i) A) ∧
      ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
        (d F m hm).FormalSummable A es Xs) ∧
    (d F m hm).formalNormD (F.βs m) D ≤ ENNReal.ofReal (C * F.βs m ^ (-u + ε₁))

/-- The bound (e.everyfield) (note, Definition 2.18(a)) for functions on the tori (`next` as in
`IsOrderUT`) with fixed decompositions: each decomposition realizes its function at every field
(absolutely summable terms with the right sum, `Decomp.RealizesOn`), and there are `c > 0` and `C`,
chosen before the flow, such that each decomposition satisfies (e.everyfield) with `β = β_m`. -/
def EveryFieldT (K : Construction N ε) (next : Bool)
    (f : ∀ (F : Flow K) (m : ℕ), F.Def (m + next.toNat) →
      Field (Torus (F.side (m + next.toNat))) (Lie N) → ℝ)
    (d : ∀ (F : Flow K) (m : ℕ), F.Def (m + next.toNat) → Decomp (Torus (F.side (m + next.toNat))) N) :
    Prop :=
  (∀ F m hm, (d F m hm).RealizesOn Set.univ (f F m hm)) ∧
  ∃ c C : ℝ, 0 < c ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def (m + next.toNat)),
    EveryFieldAt c C (F.βs m) (d F m hm)

/-- The bound (e.everyfield) for decompositions of functions of the fields of `ℤ⁴` (formal cover sums,
whose values need not converge; their derivatives are the termwise sums, `Decomp.FormalDeriv`), at
every flow and defined level. -/
def EveryFieldZ (K : Construction N ε) (d : ∀ (F : Flow K) (m : ℕ), F.Def m → Decomp ℤ N) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), EveryFieldAt c C (F.βs m) (d F m hm)

end YMFlow
