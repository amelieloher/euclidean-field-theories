module

public import Phi44.Defs.S8a.Symbols
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.S7.Ref.AliasReindex
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Alias mass and the separation of the noncentral denominators

The weights satisfy Parseval's identity. Centered representatives give
the lower bound for noncentral aliases used in paper line 1756.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Phi44.Proofs.Z4Totals

private theorem omega_nonneg (p : Fin 4 → ℝ) : 0 ≤ omegaSymbol p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (p j)))

private theorem omega_le_sixteen (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p j)]
    _ = _ := by norm_num

private theorem charSum_fin (s : ℕ) [NeZero s] (u v : Fin s) :
    (∑ k : Fin s, Complex.exp (2 * Real.pi * I * (((u : ℕ) : ℤ) - (v : ℕ)) * (k : ℕ) / s)) =
      if u = v then (s : ℂ) else 0 := by
  let d : ℤ := (u : ℕ) - (v : ℕ)
  let a := (d : ZMod s)
  have he (k : Fin s) : (ZMod.finEquiv s) k = ((k : ℕ) : ZMod s) := by
    cases s with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) k)).symm
  have hh (k : Fin s) :
      Complex.exp (2 * Real.pi * I * (((u : ℕ) : ℤ) - (v : ℕ)) * (k : ℕ) / s) =
        ZMod.stdAddChar (a * (ZMod.finEquiv s) k) := by
    rw [he]
    change _ = ZMod.stdAddChar ((d : ZMod s) * ((k : ℕ) : ZMod s))
    have hc : ((d * (k : ℕ) : ℤ) : ZMod s) = (d : ZMod s) * ((k : ℕ) : ZMod s) := by
      push_cast
      rfl
    rw [← hc, ZMod.stdAddChar_coe]
    push_cast [d]
    congr 1
    ring
  simp_rw [hh]
  have hsum : (∑ k : Fin s, ZMod.stdAddChar (a * (ZMod.finEquiv s) k)) =
      ∑ j : ZMod s, ZMod.stdAddChar (a * j) :=
    (ZMod.finEquiv s).toEquiv.sum_comp (fun j => ZMod.stdAddChar (a * j))
  rw [hsum]
  have ha : a = 0 ↔ u = v := by
    constructor
    · intro h
      have hd : (s : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d s).mp h
      have hlt : d.natAbs < (s : ℤ).natAbs := by
        have hu := u.isLt
        have hv := v.isLt
        dsimp [d]
        omega
      have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt
      exact Fin.ext (by dsimp [d] at hz; omega)
    · rintro rfl
      simp [a, d]
  by_cases h : u = v
  · simp [(ha.mpr h), h, ZMod.card]
  · rw [ite_eq_right h]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar s (fun h' => h (ha.mp h')))

private theorem aliasFactor_sq_sum (s : ℕ) [NeZero s] (hs : Odd s) (q : ℝ) :
    ∑ k : Fin s, aliasFactor s ((q + 2 * Real.pi * (k : ℕ)) / s) ^ 2 = 1 := by
  let p (k : Fin s) : ℝ := (q + 2 * Real.pi * (k : ℕ)) / s
  let r : ℤ := ((s : ℤ) - 1) / 2
  let A (k u : Fin s) : ℂ := exp (((u : ℕ) - (r : ℂ)) * (p k : ℂ) * I)
  have hA (k : Fin s) : referenceChainCenteredFactor s (p k : ℂ) = (s : ℂ)⁻¹ * ∑ u, A k u := by
    unfold referenceChainCenteredFactor
    rw [← Fin.sum_univ_eq_sum_range]
  have hconj (k u : Fin s) : conj (A k u) = exp (-(((u : ℕ) - (r : ℂ)) * (p k : ℂ) * I)) := by
    dsimp only [A]
    rw [← Complex.exp_conj]
    simp only [map_mul, map_sub, map_natCast, map_intCast, conj_ofReal, conj_I, mul_neg]
  have hpair (k u v : Fin s) :
      A k u * conj (A k v) =
        exp ((((u : ℕ) : ℂ) - (v : ℕ)) * q / s * I) *
          exp (2 * Real.pi * I * (((u : ℕ) : ℤ) - (v : ℕ)) * (k : ℕ) / s) := by
    rw [hconj]
    dsimp only [A]
    rw [← exp_add, ← exp_add]
    dsimp [p]
    push_cast
    congr 1
    ring
  apply Complex.ofReal_injective
  push_cast
  change (∑ k : Fin s, (aliasFactor s (p k) : ℂ) ^ 2) = 1
  have hterm (k) : (aliasFactor s (p k) : ℂ) ^ 2 =
      (s : ℂ)⁻¹ ^ 2 * ∑ u, ∑ v, A k u * conj (A k v) := by
    have hh := referenceChainCenteredFactor_ofReal s hs (p k)
    calc
      _ = referenceChainCenteredFactor s (p k : ℂ) * conj (referenceChainCenteredFactor s (p k : ℂ)) := by
        rw [hh, Complex.conj_ofReal, sq]
      _ = _ := by
        rw [hA, map_mul, map_inv₀, map_natCast, map_sum, mul_mul_mul_comm, ← sq,
          Fintype.sum_mul_sum]
  simp_rw [hterm]
  rw [← mul_sum]
  have hsum : (∑ k : Fin s, ∑ u : Fin s, ∑ v : Fin s, A k u * conj (A k v)) = (s : ℂ) ^ 2 := by
    rw [sum_comm]
    calc
      _ = ∑ u : Fin s, (s : ℂ) := by
        apply sum_congr rfl
        intro u _
        rw [sum_comm]
        simp_rw [hpair, ← mul_sum, charSum_fin]
        simp [mul_ite, mul_zero, sum_ite_eq]
      _ = _ := by simp [sq]
  rw [hsum, ← mul_pow, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s)), one_pow]

public theorem aliasF_sq_sum (s : ℕ) [NeZero s] (hs : Odd s) (q : Fin 4 → ℝ) :
    ∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 = 1 := by
  simp only [aliasF, ← Finset.prod_pow, aliasMomentum]
  calc
    _ = ∏ j : Fin 4, ∑ k : Fin s, aliasFactor s ((q j + 2 * Real.pi * (k : ℕ)) / s) ^ 2 :=
      Fintype.prod_sum _ |>.symm
    _ = _ := by simp only [aliasFactor_sq_sum s hs, prod_const_one]

/-- Reindex the aliases by the centered block. -/
private def signedIndex (s : ℕ) [NeZero s] (hs : Odd s) :
    (Fin 4 → Fin s) ≃ {k : Site // k ∈ centredBlock s} :=
  (Equiv.piCongrRight fun _ : Fin 4 => (ZMod.finEquiv s).toEquiv).trans
    (centeredAliasEquiv s hs).symm

private theorem signedIndex_residue {s : ℕ} [NeZero s] (hs : Odd s)
    (k : Fin 4 → Fin s) (j : Fin 4) :
    ((signedIndex s hs k).val j : ZMod s) = (k j : ℕ) := by
  have he := congrFun ((centeredAliasEquiv s hs).apply_symm_apply
    ((Equiv.piCongrRight fun _ : Fin 4 => (ZMod.finEquiv s).toEquiv) k)) j
  rw [centeredAliasEquiv_apply] at he
  apply he.trans
  change ZMod.finEquiv s (k j) = _
  cases s with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ s =>
    change k j = _
    exact (Fin.cast_val_eq_self (k j)).symm

private theorem signedIndex_zero {s : ℕ} [NeZero s] (hs : Odd s) :
    (signedIndex s hs 0).val = 0 := by
  funext j
  change (((ZMod.finEquiv s) (0 : Fin s)).valMinAbs : ℤ) = 0
  rw [map_zero, ZMod.valMinAbs_zero]

private theorem signedIndex_bound {s : ℕ} [NeZero s] (hs : Odd s)
    (k : Fin 4 → Fin s) (j : Fin 4) :
    2 * ((signedIndex s hs k).val j).natAbs + 1 ≤ s := by
  have hj := (Fintype.mem_piFinset.mp (signedIndex s hs k).property) j
  have h := (Finset.mem_filter.mp hj).2
  rw [Int.abs_eq_natAbs] at h
  omega

private theorem signedIndex_nonzero {s : ℕ} [NeZero s] (hs : Odd s)
    {k : Fin 4 → Fin s} (hk : k ≠ 0) : (signedIndex s hs k).val ≠ 0 :=
  fun h => hk ((signedIndex s hs).injective (Subtype.ext (h.trans (signedIndex_zero hs).symm)))

private theorem smoothing_pos (p : Fin 4 → ℝ) : 0 < 1 - omegaSymbol p / 64 := by
  linarith only [omega_le_sixteen p]

private theorem signed_complexDenom {s : ℕ} [NeZero s] (hs : Odd s)
    (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    complexAliasDenominator s ν t (fun j => (q j : ℂ)) (signedIndex s hs k).val =
      (((1 - omegaSymbol (aliasMomentum s q k) / 64) * aliasA s ν t q k : ℝ) : ℂ) := by
  let a : Site := fun j => ((k j : ℕ) : ℤ)
  have he := complexAlias_congr (fun j => (q j : ℂ)) ν t
    (k := (signedIndex s hs k).val) (l := a) (fun j => by
      simpa only [a, Int.cast_natCast] using signedIndex_residue hs k j)
  rw [he.2.2, complexAliasDenominator, complexScaledOmega_ofReal]
  have hm : (fun j => (q j + (a j : ℝ) * (2 * Real.pi)) / s) = aliasMomentum s q k := by
    funext j
    rw [aliasMomentum]
    simp only [a, Int.cast_natCast, mul_comm (((k j : ℕ) : ℝ))]
  rw [hm]
  simp only [← ofReal_natCast, ← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_div,
    ← ofReal_sub, ← ofReal_add]
  apply congrArg Complex.ofReal
  let w := omegaSymbol (aliasMomentum s q k)
  change (ν - t / (64 * (s : ℝ) ^ 2)) * ((s : ℝ) ^ 2 * w) + t =
    (1 - w / 64) * (ν * (s : ℝ) ^ 2 * w / (1 - w / 64) + t)
  rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ (smoothing_pos _).ne']
  have hs₀ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  field_simp [hs₀]
  ring

private theorem noncentral_alias_lower {s : ℕ} [NeZero s] (hs : Odd s) {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {k : Fin 4 → Fin s} (hk : k ≠ 0) :
    ∑ j, ((signedIndex s hs k).val j : ℝ) ^ 2 ≤ aliasA s ν t q k := by
  let x := signedIndex s hs k
  have h := complexAliasDenominator_re_ge (q := fun j => (q j : ℂ))
    (ν := (ν : ℂ)) (t := (t : ℂ)) (fun j => abs_le.mpr (hq j (Set.mem_univ _)))
    (fun j => by norm_num) (signedIndex_bound hs k) (signedIndex_nonzero hs hk)
    hν ht (by norm_num) (by norm_num)
  rw [signed_complexDenom hs ν t q k, ofReal_re] at h
  have ha : 0 ≤ aliasA s ν t q k := by
    unfold aliasA
    exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hν.1]) (sq_nonneg _)) (omega_nonneg _))
      (smoothing_pos _).le) ht.1
  exact h.trans (mul_le_of_le_one_left ha (by linarith only [omega_nonneg (aliasMomentum s q k)]))

private theorem signed_sq_ge_one {k : Site} (hk : k ≠ 0) :
    1 ≤ ∑ j, (k j : ℝ) ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1)
    (show (1 : ℝ) ≤ |(k j : ℝ)| by exact_mod_cast Int.one_le_abs hj) 2
  rw [one_pow, sq_abs] at h
  exact h.trans (Finset.single_le_sum (f := fun i => (k i : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ _))


public theorem noncentral_alias_ge_one {s : ℕ} [NeZero s] (hs : Odd s) {q : Fin 4 → ℝ}
    (hq : q ∈ momentumBox) {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {k : Fin 4 → Fin s} (hk : k ≠ 0) :
    1 ≤ aliasA s ν t q k :=
  (signed_sq_ge_one (signedIndex_nonzero hs hk)).trans (noncentral_alias_lower hs hq hν ht hk)

end Phi44.Proofs.Z4Totals
