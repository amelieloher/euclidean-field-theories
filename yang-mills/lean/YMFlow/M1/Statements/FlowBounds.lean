module

public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Defs.Derivs

/-!
# Statements 2.17, 5.4 and 6.16 of the working note for M1 (tests of the definitions)

`Sbar.Stmt` is Statement 2.17 (s:sbar, note:451-468), `Tail.Stmt` is Statement 5.4 (s:tail,
note:1136-1143), `Kcompare.Stmt` is Statement 6.16 (s:kcompare, note:1675-1681). Constants in the
order: `N`, `ε`, the construction `K`, the parameters of the statement (`v`,
`ε₁`), the existential constants, then the flow, the level and the objects. By the convention of the
note (note:159), the constants `c`, `C` depend only on the construction, never on the flow or the
level. These are statements, not theorems: nothing here is proved.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow

variable {N : ℕ} {ε : ℝ}

namespace Sbar

/-- The properties of the family `(ē_Y)` of Statement 2.17(a) for the flow `F` at the level `m`, with
the constants `c`, `C`, `α = β_m`. -/
def Family {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) (c C : ℝ)
    (e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) : Prop :=
  let α := F.βs m
  -- `Ē_m` is the torus sum of the family
  (∀ U, F.Ebar m hm U = ∑ x : Pt (Torus (F.side m)), ∑' Y, torusTerm (e Y) x U) ∧
  -- indexed by the sets `Y` with `diam(Y ∪ {0}) ≤ (log α)^5 + 2` (the other terms vanish)
  (∀ Y, Real.log α ^ 5 + 2 < (dOrigin Y : ℝ) → e Y = 0) ∧
  -- gauge invariant, six continuous derivatives, depending only on `Y`, vanishing at the flat field
  (∀ Y, GaugeInv (e Y) ∧ IsCk 6 (e Y) Y ∧ DependsOn (e Y) (Y : Set (Link ℤ)) ∧ e Y 1 = 0) ∧
  -- invariant as a family under the symmetries of `ℤ⁴` which fix the origin
  (∀ (σ : PointSym) Y V, e (σ.imageSet Y) V = e Y ((σ.toSym : Sym ℤ).pull V)) ∧
  -- the second derivative at the flat field vanishes on pairs of fields affine on `Y`
  (∀ (Y : Finset (Link ℤ)) (A A' : Y → Lie N), IsAffineZ A → IsAffineZ A' → derivX (e Y) Y 1 2 ![A, A'] = 0) ∧
  -- the bound on `ℤ⁴`
  (∀ (f : Link ℤ) (j : ℕ), j ≤ 6 →
    (∑' (x : Pt ℤ) (Y : Finset (Link ℤ)), if (f.1 - x, f.2) ∈ Y then
      ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * F.tau m hm ^ j) * supDeriv (e Y) Y j
      else 0) ≤ ENNReal.ofReal (C * α ^ (-1 - c))) ∧
  -- the same bound on the torus for the terms `ē_Y ∘ θ_x`
  (∀ (f : Link (Torus (F.side m))) (j : ℕ), j ≤ 6 →
    (∑ x : Pt (Torus (F.side m)), ∑' Y : Finset (Link ℤ), if f ∈ torusImage x Y then
      ENNReal.ofReal (Real.exp (c * sdiam Y / Real.log α ^ 2) * F.tau m hm ^ j) *
        supDeriv (torusTerm (e Y) x) (torusImage x Y) j
      else 0) ≤ ENNReal.ofReal (C * α ^ (-1 - c)))

/-- Statement 2.17 (s:sbar): (a) there are `c > 0` and `C` such that for every flow and defined level
`m`, `Ē_m` is the torus sum of a family `(ē_Y)` with the properties `Family`; (b) for every `v > 0`
there is `C(v)` such that every derivative of order `1 ≤ j ≤ 6` of `S_m - S̄_m` with respect to given
links, at every field of `Λ_m`, is at most `C(v) β_m^{-v}`. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  (∃ c C : ℝ, 0 < c ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    ∃ e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ, Family F m hm c C e) ∧
  ∀ v : ℝ, 0 < v → ∃ Cv : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
    (U : Field (Torus (F.side m)) (SU N)) (j : ℕ), 1 ≤ j → j ≤ 6 →
    ∀ (es : Fin j → Link (Torus (F.side m))) (As : Fin j → Field (Torus (F.side m)) (Lie N)),
      (∀ i, IsUnitFieldAt (es i) (As i)) →
      |mixedDeriv (fun V => F.S m hm V - F.Sbar m hm V) As U| ≤ Cv * F.βs m ^ (-v)

end Sbar

namespace Tail

/-- The bound (e.tail) for a measure `μ` on the fields of a torus, the coefficient `β`, the threshold
`τ` and the constants `c`, `C`: `μ[|U(p)| > t] ≤ β^C exp(-c β min{t², τ t})` for every plaquette `p`
and `t > 0`. -/
def Bound {L : ℕ+} (μ : MeasureTheory.Measure (Field (Torus L) (SU N))) (β τ c C : ℝ) : Prop :=
  ∀ (p : Plaq (Torus L)) (t : ℝ), 0 < t →
    μ {U | t < absSU (hol U p)} ≤ ENNReal.ofReal (β ^ C * Real.exp (-(c * β * min (t ^ 2) (τ * t))))

/-- (e.tail) for the flow `F` at the level `m`: the bound for the law of `U_m`, `β_m` and `τ_m`. -/
def Body {K : Construction N ε} (F : Flow K) (m : ℕ) (hm : F.Def m) (c C : ℝ) : Prop :=
  Bound (F.law m hm) (F.βs m) (F.tau m hm) c C

/-- Statement 5.4 (s:tail): there are `c > 0` and `C` such that (e.tail) holds for every flow and
every level `m` at which `U_m` is defined. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), Body F m hm c C

end Tail

namespace Kcompare

/-- Statement 6.16 (s:kcompare): for every `ε₁ > 0` there is `C(ε₁)` such that for every flow and
every `m` for which `U_{m+1}` is defined, `‖K̃_{m+1} - (K̃_m)'‖_(4) ≤ C(ε₁) β_m^{-1/2+ε₁}`, with the
step `K ↦ K'` of Definition 4.1 for the block parameters of the construction. -/
def Stmt (N : ℕ) (ε : ℝ) (K : Construction N ε) : Prop :=
  ∀ ε₁ : ℝ, 0 < ε₁ → ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)),
    (F.Kt (m + 1) hm1 - (F.Kt m hm1.prev).prime K.params).norm4 ≤
      ENNReal.ofReal (C * F.βs m ^ (-(1 / 2 : ℝ) + ε₁))

end Kcompare

end YMFlow
