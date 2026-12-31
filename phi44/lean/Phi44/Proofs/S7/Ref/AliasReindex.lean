module

public import Phi44.Proofs.S7.Ref.ClearedSymbol
public import Phi44.Defs.Fnd.Defs
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Reindexing aliases in complex momentum

The signed indices in paper line 654 and the nonnegative indices in line 594
both enumerate the same classes modulo the block side. Adding a coarse
period permutes those classes.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs

/-- The signed alias indices represent the fine-frequency residue classes
exactly once for odd block side. -/
@[expose] public def centeredAliasEquiv (s : ℕ) [NeZero s] (hs : Odd s) :
    {k : Site // k ∈ centredBlock s} ≃ TorusSite s where
  toFun k j := (k.val j : ZMod s)
  invFun a := ⟨fun j => (a j).valMinAbs, by
    apply Fintype.mem_piFinset.mpr
    intro j
    have ha := ZMod.valMinAbs_mem_Ioc (a j)
    obtain ⟨k, hk⟩ := hs
    have hlo := ha.1
    have hhi := ha.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [show (2 : ℤ) * |(a j).valMinAbs| = |(a j).valMinAbs * 2| by
      rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2), mul_comm], abs_lt]
    exact ⟨hlo, by omega⟩⟩
  left_inv k := by
    apply Subtype.ext
    funext j
    apply (ZMod.valMinAbs_spec _ _).mpr
    have hj := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp k.property j)).2
    rw [show (2 : ℤ) * |k.val j| = |k.val j * 2| by
      rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2), mul_comm], abs_lt] at hj
    exact ⟨rfl, hj.1, hj.2.le⟩
  right_inv a := by
    funext j
    exact ZMod.coe_valMinAbs (a j)

/-- The equivalence sends each signed index to its coordinatewise residue. -/
public theorem centeredAliasEquiv_apply {s : ℕ} [NeZero s] (hs : Odd s)
    (k : {k : Site // k ∈ centredBlock s}) (j : Fin 4) :
    centeredAliasEquiv s hs k j = (k.val j : ZMod s) := rfl

/-- Coordinatewise integer residue represented by the nonnegative lift. -/
public theorem liftSite_cast_eq {s : ℕ} [NeZero s] (a : TorusSite s) (j : Fin 4) :
    (liftSite a j : ZMod s) = a j := by
  simp [liftSite]

/-- Fine momenta of aliases with the same residue differ by a full period. -/
public theorem complexAliasMomentum_congr_period {s : ℕ} [NeZero s] (q : Fin 4 → ℂ)
    {k l : Site} (h : ∀ j, (k j : ZMod s) = (l j : ZMod s)) (j : Fin 4) :
    ∃ n : ℤ, complexAliasMomentum s q l j =
      complexAliasMomentum s q k j + (n : ℂ) * (2 * Real.pi) := by
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ s).mp (h j)
  refine ⟨n, ?_⟩
  have hln : (l j : ℤ) = k j + (s : ℤ) * n := by linarith only [hn]
  simp only [complexAliasMomentum, hln]
  push_cast
  field_simp
  ring

/-- At fixed coarse momentum, changing the fine alias by a multiple of the
block side leaves the smoothing multiplier, block factor, and denominator invariant. -/
public theorem complexAlias_congr {s : ℕ} [NeZero s] (q : Fin 4 → ℂ) (ν t : ℂ)
    {k l : Site} (h : ∀ j, (k j : ZMod s) = (l j : ZMod s)) :
    complexAliasSmoothing s q k = complexAliasSmoothing s q l ∧
    complexAliasWeight s q k = complexAliasWeight s q l ∧
    complexAliasDenominator s ν t q k = complexAliasDenominator s ν t q l := by
  have he (j : Fin 4) := complexAliasMomentum_congr_period q h j
  have hw : complexScaledOmega s q k = complexScaledOmega s q l := by
    unfold complexScaledOmega
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨n, hn⟩ := he j
    have hsine (a : ℂ) : (4 : ℂ) * ((s : ℂ) * sin (a / 2)) ^ 2 =
        (s : ℂ) ^ 2 * (2 * (1 - cos a)) := by
      have hh := Complex.cos_two_mul (a / 2)
      rw [show 2 * (a / 2) = a by ring] at hh
      linear_combination ((s : ℂ) ^ 2 * 2) * hh +
        ((s : ℂ) ^ 2 * 4) * Complex.sin_sq_add_cos_sq (a / 2)
    rw [hsine, hsine, hn, Complex.cos_add_int_mul_two_pi]
  refine ⟨by rw [complexAliasSmoothing, complexAliasSmoothing, hw], ?_,
    by rw [complexAliasDenominator, complexAliasDenominator, hw]⟩
  unfold complexAliasWeight
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨n, hn⟩ := he j
  rw [hn, complexAliasFactor_add_period]

/-- Translating the coarse momentum translates the alias index. -/
public theorem complexAliasMomentum_translate (s : ℕ) (q : Fin 4 → ℂ) (n k : Site) :
    complexAliasMomentum s (fun j => q j + (n j : ℂ) * (2 * Real.pi)) k =
      complexAliasMomentum s q (k + n) := by
  funext j
  simp only [complexAliasMomentum, Pi.add_apply, Int.cast_add]
  congr 1
  ring

/-- Translating the coarse momentum by integer periods translates the alias
labels before taking their residues modulo the block side. -/
public theorem complexAlias_translate (s : ℕ) (q : Fin 4 → ℂ) (ν t : ℂ) (n k : Site) :
    let q' : Fin 4 → ℂ := fun j => q j + (n j : ℂ) * (2 * Real.pi)
    complexAliasSmoothing s q' k = complexAliasSmoothing s q (k + n) ∧
    complexAliasWeight s q' k = complexAliasWeight s q (k + n) ∧
    complexAliasDenominator s ν t q' k = complexAliasDenominator s ν t q (k + n) := by
  intro q'
  have he : complexAliasMomentum s q' k = complexAliasMomentum s q (k + n) :=
    complexAliasMomentum_translate s q n k
  have hw : complexScaledOmega s q' k = complexScaledOmega s q (k + n) := by
    simp only [complexScaledOmega, he]
  exact ⟨by simp only [complexAliasSmoothing, hw], by simp only [complexAliasWeight, he],
    by simp only [complexAliasDenominator, hw]⟩

end Phi44.Proofs
