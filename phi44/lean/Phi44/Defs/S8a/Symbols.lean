module

public import Phi44.Defs.S7.Reference
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The symbols of the reference as functions of a real momentum (paper lines 594–605, 660–671, 790, 1667, 1704)

"For `q ∈ [-π, π]⁴` we use `p_k`, `f_k` and the symbols `A_k(q)`, `𝒟(q)` and `ĵ` of Section 7, so that
`Ĉ_m(q) = τ_m + ∑_k f_k²/A_k` and `𝒟 = A_0 Ĉ_m(q)`." (line 1704). "Section 7 also defines this chain on `ℤ⁴`, for `t ≥ 0`, where
(e.alias) holds for all `q ∈ [-π, π]⁴`, with `q ≠ 0` if `t = 0`." (line 1667)

The formulas of line 596 define functions of a real momentum `q`; at the momenta of a torus they are the symbols of the torus
matrices (`GaussianReference.alias.Stmt`), and for all `q ∈ [-π, π]⁴` the symbols on `ℤ⁴`. Lemma 8.2 bounds these
functions, so one statement covers the torus and `ℤ⁴`. With `ℓ = b^m` and an alias index `k : Fin 4 → Fin ℓ`:

* `refSymbol b m ν t q = Ĉ_m(ν, t)(q) = τ_m + ∑_k f_k(q)²/A_k(q)` (`e.alias`, line 601), with `aliasF`, `aliasA`;
* `refSymbolD b m ν t q = 𝒟(q) = τ_m A_0 + f_0² + ∑_{k ≠ 0} f_k² A_0/A_k` (line 667). Where `A_0 ≠ 0` this is `A_0(q) Ĉ_m(q)`
  (line 605; `refSymbolD_eq`). The only point of the domain with `A_0 = 0` is `q = 0`, `t = 0`; there `A_0 Ĉ_m` is `0 · ∞`,
  and the
  paper uses `𝒟` through the expansion of line 667 (lines 667–671, 1729), which is smooth there with the value `1`
  (`refSymbolD_zero`). Proposition 8.12 differentiates it at this point (line 2140);
* `jhatSymbol b m ν t q k = ĵ(q + 2πk) = f_k(q) A_0(q)/(A_k(q) 𝒟(q))` (line 605; `jhatSymbol_eq`), where "the factor `A_0` cancels
  for `k = 0`" (line 671): `ĵ(q) = f_0(q)/𝒟(q)`. It is smooth at `q = 0`, `t = 0` too, with the value `1` for `k = 0`;
* `refCovZ4 b m ν x = C_m^∞(0, x)`, the covariance at level `m` on `ℤ⁴` at mass zero (line 1715): the kernel whose symbol is
  `Ĉ_m(ν, 0)`, `(2π)⁻⁴ ∫_{[-π,π]⁴} Ĉ_m(ν, 0)(q) cos(q·x) dq` (the symbol is even, so the kernel is this cosine transform). The
  paper defines the chain on `ℤ⁴` at mass zero as a limit (line 790) and states that its symbol is (e.alias); we define it by
  its symbol, and `ReferenceZ4.limit.Stmt` (`S7`) states that it is the limit. The integrand is singular only at `q = 0`
  (`A_0(0) = 0`, a division by zero, value irrelevant on a null set); its integrability is part of `ReferenceSymbols.Stmt`.
* `torusLift x`: the shortest representative in `ℤ⁴` of a site of the torus (coordinates `valMinAbs`), at which
  `C_m^∞(0, x)` is evaluated for a site `x` of the torus in `e.longline`.

**Periodicity.** For odd `b`, `refSymbol` is `2π`-periodic in every coordinate (`refSymbol_periodic`): a shift of `q_j` by `2π`
permutes the aliases and changes momenta `p_k` by multiples of `2π`, and for odd `ℓ` the factors of `f_k` are `2π`-periodic
(`aliasFactor` takes the limit `1`, not a junk value, at the points of `2πℤ`). So the bounds of Lemma 8.2, stated on `[-π, π]⁴`,
hold for `Ĉ_m` at the momenta in `[0, 2π)⁴` of a torus (`torusMomentum`, `aliasMomentum`; lines 1987–1993). `𝒟` and the single
numbers `ĵ(q + 2πk)` depend on the choice of the alias `k = 0` and are not periodic in `q`; a shift of `q` by `2π` permutes the
family `k ↦ ĵ(q + 2πk) = f_k/(A_k Ĉ_m)`, so the sums over `k` are periodic.
-/

@[expose] public section

open MeasureTheory

namespace Phi44

variable (b : ℕ) [NeZero b] (m : ℕ)

/-- `Ĉ_m(ν, t)(q) = τ_m + ∑_k f_k(q)²/A_k(q)` for a real momentum `q` (`e.alias`, paper line 601). -/
noncomputable def refSymbol (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  tau b m + ∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k

/-- `𝒟(q) = τ_m A_0(q) + f_0(q)² + ∑_{k ≠ 0} f_k(q)² A_0(q)/A_k(q)` (paper line 667), which is `A_0(q) Ĉ_m(q)` (line 605) wherever
`A_0(q) ≠ 0` (`refSymbolD_eq`) and extends it smoothly to `q = 0`, `t = 0`. -/
noncomputable def refSymbolD (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  tau b m * aliasA (b ^ m) ν t q 0 + aliasF (b ^ m) q 0 ^ 2 +
    ∑ k ∈ Finset.univ.erase (0 : Fin 4 → Fin (b ^ m)),
      aliasF (b ^ m) q k ^ 2 * aliasA (b ^ m) ν t q 0 / aliasA (b ^ m) ν t q k

/-- `ĵ(q + 2πk) = f_k(q) A_0(q)/(A_k(q) 𝒟(q))` (paper line 605), with the factor `A_0` cancelled for `k = 0` (line 671). -/
noncomputable def jhatSymbol (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin (b ^ m)) : ℝ :=
  if k = 0 then aliasF (b ^ m) q 0 / refSymbolD b m ν t q
  else aliasF (b ^ m) q k * aliasA (b ^ m) ν t q 0 / (aliasA (b ^ m) ν t q k * refSymbolD b m ν t q)

/-- The box `[-π, π]⁴` of momenta. -/
def momentumBox : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi

/-- `C_m^∞(0, x)`, the covariance at level `m` on `ℤ⁴` at mass zero and stiffness `ν`: the kernel with symbol `Ĉ_m(ν, 0)`
(paper lines 790, 1667, 1715). -/
noncomputable def refCovZ4 (ν : ℝ) (x : Site) : ℝ :=
  (2 * Real.pi)⁻¹ ^ 4 * ∫ q in momentumBox, refSymbol b m ν 0 q * Real.cos (∑ j, q j * (x j : ℝ))

/-- The shortest representative in `ℤ⁴` of a site of the torus of side `N` (coordinates `valMinAbs`). -/
def torusLift {N : ℕ} (x : TorusSite N) : Site := fun j => ZMod.valMinAbs (x j)

/-! ### Checks of the definitions -/

/-- `𝒟 = A_0 Ĉ_m` (paper line 605) wherever `A_0 ≠ 0`. -/
theorem refSymbolD_eq (ν t : ℝ) (q : Fin 4 → ℝ) (h : aliasA (b ^ m) ν t q 0 ≠ 0) :
    refSymbolD b m ν t q = aliasA (b ^ m) ν t q 0 * refSymbol b m ν t q := by
  rw [refSymbol, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4 → Fin (b ^ m))), refSymbolD, mul_add, mul_add,
    Finset.mul_sum, mul_div_cancel₀ _ h, mul_comm (tau b m), add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `ĵ(q + 2πk) = f_k A_0/(A_k 𝒟)` (paper line 605) wherever `A_0 ≠ 0`. -/
theorem jhatSymbol_eq (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin (b ^ m)) (h : aliasA (b ^ m) ν t q 0 ≠ 0) :
    jhatSymbol b m ν t q k =
      aliasF (b ^ m) q k * aliasA (b ^ m) ν t q 0 / (aliasA (b ^ m) ν t q k * refSymbolD b m ν t q) := by
  unfold jhatSymbol
  split_ifs with hk
  · rw [hk, mul_comm (aliasF _ _ _), mul_div_mul_left _ _ h]
  · rfl

/-- At `q = 0` and mass zero, where `A_0 = 0`, `𝒟` has the value `1` of its smooth extension. -/
theorem refSymbolD_zero (ν : ℝ) : refSymbolD b m ν 0 0 = 1 := by
  have hA : aliasA (b ^ m) ν 0 0 0 = 0 := by simp [aliasA, omegaSymbol, aliasMomentum]
  have hf : aliasF (b ^ m) 0 0 = 1 := by simp [aliasF, aliasFactor, aliasMomentum]
  simp [refSymbolD, hA, hf]

omit [NeZero b] in
/-- For odd `ℓ` the factor of `f_k` is `2π`-periodic. -/
theorem aliasFactor_add_two_pi {ℓ : ℕ} (hℓ : Odd ℓ) (p : ℝ) : aliasFactor ℓ (p + 2 * Real.pi) = aliasFactor ℓ p := by
  have h1 : (p + 2 * Real.pi) / 2 = p / 2 + Real.pi := by ring
  have h2 : (ℓ : ℝ) * (p + 2 * Real.pi) / 2 = ℓ * p / 2 + ℓ * Real.pi := by ring
  unfold aliasFactor
  rw [h1, h2, Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_nat_mul_pi, Real.cos_add_nat_mul_pi, hℓ.neg_one_pow]
  simp [neg_div_neg_eq]

/-- `Ĉ_m(ν, t)` is `2π`-periodic in every coordinate of the momentum, for odd `b` (module docstring). -/
theorem refSymbol_periodic (hb : Odd b) (ν t : ℝ) (q : Fin 4 → ℝ) (j : Fin 4) :
    refSymbol b m ν t (Function.update q j (q j + 2 * Real.pi)) = refSymbol b m ν t q := by
  have hℓ : Odd (b ^ m) := hb.pow
  have hℓ0 : ((b ^ m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (b ^ m)
  -- the alias `k + e_j` of `q` and the alias `k` of `q + 2π e_j` differ by `0` or `2π`
  have key : ∀ (k : Fin 4 → Fin (b ^ m)) (i : Fin 4),
      aliasMomentum (b ^ m) (Function.update q j (q j + 2 * Real.pi)) k i =
          aliasMomentum (b ^ m) q (k + Pi.single j 1) i ∨
        aliasMomentum (b ^ m) (Function.update q j (q j + 2 * Real.pi)) k i =
          aliasMomentum (b ^ m) q (k + Pi.single j 1) i + 2 * Real.pi := by
    intro k i
    by_cases hi : i = j
    · subst hi
      have hk := (k i).isLt
      have hval : ((k i + 1 : Fin (b ^ m)) : ℕ) = if (k i : ℕ) + 1 = b ^ m then 0 else (k i : ℕ) + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      simp only [aliasMomentum, Function.update_self, Pi.add_apply, Pi.single_eq_same, hval]
      split_ifs with h
      · right
        have h' : ((k i : ℕ) : ℝ) = ((b ^ m : ℕ) : ℝ) - 1 := by
          have h'' : ((k i : ℕ) : ℝ) + 1 = ((b ^ m : ℕ) : ℝ) := by exact_mod_cast h
          linarith
        rw [h']; field_simp; push_cast; ring
      · left; push_cast; ring
    · left; simp [aliasMomentum, hi]
  have hF : ∀ k, aliasF (b ^ m) (Function.update q j (q j + 2 * Real.pi)) k = aliasF (b ^ m) q (k + Pi.single j 1) :=
    fun k => Finset.prod_congr rfl fun i _ => by
      rcases key k i with h | h <;> rw [h]
      exact aliasFactor_add_two_pi hℓ _
  have hω : ∀ k, omegaSymbol (aliasMomentum (b ^ m) (Function.update q j (q j + 2 * Real.pi)) k) =
      omegaSymbol (aliasMomentum (b ^ m) q (k + Pi.single j 1)) :=
    fun k => Finset.sum_congr rfl fun i _ => by
      rcases key k i with h | h <;> rw [h]
      rw [Real.cos_add_two_pi]
  unfold refSymbol
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight (Pi.single j 1)) _ _ fun k => by
    simp only [Equiv.coe_addRight, hF k, aliasA, hω k]

end Phi44
