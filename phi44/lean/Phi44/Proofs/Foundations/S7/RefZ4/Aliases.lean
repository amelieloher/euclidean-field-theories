module

public import Phi44.Defs.S7.ReferenceZ4
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Consecutive alias decompositions on the momentum box

The nested aliases realize the successive compressions of paper lines
641–645 and the alias formula of line 601.
-/

open Finset Complex
open scoped ComplexConjugate

namespace Phi44.Proofs

/-- Entire extension of one factor of the alias weight, for an odd block width. -/
@[expose] public noncomputable def referenceChainCenteredFactor (s : ℕ) (z : ℂ) : ℂ :=
  (s : ℂ)⁻¹ * ∑ u ∈ range s,
    exp (((u : ℂ) - (((s : ℤ) - 1) / 2 : ℤ)) * z * I)

private theorem centeredFactor_exp_sub (s : ℕ) [NeZero s] (hs : Odd s) (z : ℂ) :
    (exp (z / 2 * I) - exp (-(z / 2) * I)) * ((s : ℂ) * referenceChainCenteredFactor s z) =
      exp ((s : ℂ) * z / 2 * I) - exp (-((s : ℂ) * z / 2) * I) := by
  let r : ℤ := ((s : ℤ) - 1) / 2
  have hr : (s : ℂ) = 2 * (r : ℂ) + 1 := by
    have hr' : (s : ℤ) = 2 * r + 1 := by
      obtain ⟨k, hk⟩ := hs
      dsimp [r]
      omega
    exact_mod_cast hr'
  have hexp (u : ℕ) : exp (((u : ℂ) - (r : ℂ)) * z * I) =
      exp (-(r : ℂ) * z * I) * exp (z * I) ^ u := by
    rw [← Complex.exp_nat_mul, ← exp_add]
    congr 1
    ring
  have hdiff : exp (z / 2 * I) - exp (-(z / 2) * I) =
      exp (-(z / 2) * I) * (exp (z * I) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]
    congr 2
    ring
  have hs' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  unfold referenceChainCenteredFactor
  rw [← mul_assoc (s : ℂ), mul_inv_cancel₀ hs', one_mul]
  change _ * (∑ u ∈ range s, exp (((u : ℂ) - (r : ℂ)) * z * I)) = _
  simp_rw [hexp]
  rw [← mul_sum, hdiff]
  calc
    _ = (exp (-(z / 2) * I) * exp (-(r : ℂ) * z * I)) *
        ((exp (z * I) - 1) * ∑ u ∈ range s, exp (z * I) ^ u) := by ring
    _ = _ := by
      rw [mul_geom_sum, ← Complex.exp_nat_mul, ← exp_add, mul_sub, ← exp_add, mul_one]
      congr 2 <;> linear_combination (z * I / 2) * hr

/-- The factor agrees with the sine quotient wherever its denominator is nonzero. -/
private theorem centeredFactor_eq_sin_div (s : ℕ) [NeZero s] (hs : Odd s) {z : ℂ}
    (hz : sin (z / 2) ≠ 0) :
    referenceChainCenteredFactor s z = sin ((s : ℂ) * z / 2) / ((s : ℂ) * sin (z / 2)) := by
  have hx := centeredFactor_exp_sub s hs z
  have hsin (w : ℂ) : exp (w * I) - exp (-w * I) = (2 * I) * sin w := by
    calc
      _ = ((exp (-w * I) - exp (w * I)) * I) * I := by
        rw [mul_assoc, I_mul_I, mul_neg_one, neg_sub]
      _ = _ := by rw [← two_sin]; ring
  rw [hsin, hsin] at hx
  have hs' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  apply (eq_div_iff (mul_ne_zero hs' hz)).mpr
  apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 by simp [I_ne_zero])
  linear_combination hx

/-- The centered offsets are integers, so the extension has period `2π`. -/
public theorem referenceChainCenteredFactor_add_period (s : ℕ) (z : ℂ) (n : ℤ) :
    referenceChainCenteredFactor s (z + n * (2 * Real.pi)) = referenceChainCenteredFactor s z := by
  unfold referenceChainCenteredFactor
  congr 1
  refine sum_congr rfl fun u _ => ?_
  let k := (u : ℤ) - (((s : ℤ) - 1) / 2)
  change exp (((u : ℂ) - (((s : ℤ) - 1) / 2 : ℤ)) * (z + n * (2 * Real.pi)) * I) = _
  have hk : (k : ℂ) = (u : ℂ) - (((s : ℤ) - 1) / 2 : ℤ) := by simp [k]
  rw [← hk, mul_add, add_mul, exp_add,
    show (k : ℂ) * ((n : ℂ) * (2 * Real.pi)) * I = ((k * n : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring,
    exp_int_mul_two_pi_mul_I, mul_one]

/-- On the real line the entire extension agrees with the alias
factor, including its values where the denominator vanishes. -/
public theorem referenceChainCenteredFactor_ofReal (s : ℕ) [NeZero s] (hs : Odd s) (p : ℝ) :
    referenceChainCenteredFactor s (p : ℂ) = (aliasFactor s p : ℂ) := by
  by_cases hp : Real.sin (p / 2) = 0
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hp
    have hp' : p = (n : ℝ) * (2 * Real.pi) := by linarith only [hn]
    have hcomp : (p : ℂ) = 0 + (n : ℂ) * (2 * Real.pi) := by rw [hp']; push_cast; ring
    rw [hcomp, referenceChainCenteredFactor_add_period]
    have hs0 : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    have hzero : referenceChainCenteredFactor s 0 = 1 := by
      simp only [referenceChainCenteredFactor, mul_zero, zero_mul, exp_zero, sum_const, card_range, nsmul_eq_mul,
        mul_one, inv_mul_cancel₀ hs0]
    rw [hzero, aliasFactor, ite_eq_left hp]
    have hcos : Real.cos (s * p / 2) = Real.cos (p / 2) := by
      obtain ⟨l, hl⟩ := hs
      have he : (s : ℝ) * p / 2 = p / 2 + ((l * n : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hp', hl]
        push_cast
        ring
      rw [he, Real.cos_add_int_mul_two_pi]
    rw [hcos, div_self (Real.sin_eq_zero_iff_cos_eq.mp hp |>.elim
      (fun h => h ▸ one_ne_zero) (fun h => h ▸ neg_ne_zero.mpr one_ne_zero)), ofReal_one]
  · have hc : sin ((p : ℂ) / 2) ≠ 0 := by
      rw [← ofReal_ofNat, ← ofReal_div, ← ofReal_sin]
      exact ofReal_ne_zero.mpr hp
    rw [centeredFactor_eq_sin_div s hs hc, aliasFactor, ite_eq_right hp]
    push_cast
    rfl

private theorem centeredFactor_mul (a b : ℕ) [NeZero a] [NeZero b] (ha : Odd a)
    (hb : Odd b) (p : ℂ) :
    referenceChainCenteredFactor (a * b) p = referenceChainCenteredFactor a p * referenceChainCenteredFactor b ((a : ℂ) * p) := by
  let r : ℤ := ((a : ℤ) - 1) / 2
  let u : ℤ := ((b : ℤ) - 1) / 2
  have ha' : (a : ℤ) = 2 * r + 1 := by obtain ⟨_, h⟩ := ha; dsimp [r]; omega
  have hb' : (b : ℤ) = 2 * u + 1 := by obtain ⟨_, h⟩ := hb; dsimp [u]; omega
  have hc : (((a * b : ℕ) : ℤ) - 1) / 2 = r + a * u := by
    have hh : ((a * b : ℕ) : ℤ) = 2 * (r + a * u) + 1 := by
      push_cast
      nth_rw 1 [hb']
      nlinarith only [ha']
    omega
  unfold referenceChainCenteredFactor
  rw [hc, Nat.cast_mul, mul_inv, mul_mul_mul_comm]
  congr 1
  simp only [← Fin.sum_univ_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
  symm
  let F (z : Fin b × Fin a) :=
    exp (((z.2 : ℕ) - (r : ℂ)) * p * I) * exp (((z.1 : ℕ) - (u : ℂ)) * (a * p) * I)
  calc
    _ = ∑ z : Fin b × Fin a, F z := by rw [Fintype.sum_prod_type]
    _ = ∑ z : Fin (b * a), exp (((z : ℕ) - (((r + a * u : ℤ) : ℂ))) * p * I) := by
      refine Fintype.sum_equiv finProdFinEquiv _ _ fun z => ?_
      dsimp only [F]
      rw [← exp_add]
      congr 1
      simp only [finProdFinEquiv_apply_val]
      push_cast
      ring
    _ = _ := Fintype.sum_equiv (finCongr (Nat.mul_comm b a)) _ _ fun _ => rfl

private theorem aliasFactor_mul (a b : ℕ) [NeZero a] [NeZero b] (ha : Odd a)
    (hb : Odd b) (p : ℝ) :
    aliasFactor (a * b) p = aliasFactor a p * aliasFactor b ((a : ℝ) * p) := by
  apply Complex.ofReal_injective
  push_cast
  rw [← referenceChainCenteredFactor_ofReal _ (ha.mul hb), ← referenceChainCenteredFactor_ofReal _ ha,
    ← referenceChainCenteredFactor_ofReal _ hb, ofReal_mul, ofReal_natCast, centeredFactor_mul a b ha hb]

@[expose] public def referenceChainAliasPairEquiv (a b : ℕ) :
    ((Fin 4 → Fin b) × (Fin 4 → Fin a)) ≃ (Fin 4 → Fin (a * b)) where
  toFun p j := finProdFinEquiv (p.2 j, p.1 j)
  invFun v := (fun j => (finProdFinEquiv.symm (v j)).2,
    fun j => (finProdFinEquiv.symm (v j)).1)
  left_inv p := by simp
  right_inv v := by
    funext j
    exact finProdFinEquiv.apply_symm_apply (v j)

private theorem referenceChainAliasPairEquiv_val (a b : ℕ) (k : Fin 4 → Fin b) (l : Fin 4 → Fin a) (j : Fin 4) :
    (referenceChainAliasPairEquiv a b (k, l) j : ℕ) = (k j : ℕ) + b * (l j : ℕ) := rfl

private theorem aliasMomentum_nested (a b : ℕ) [NeZero a] [NeZero b] (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin b) (l : Fin 4 → Fin a) :
    aliasMomentum (a * b) q (referenceChainAliasPairEquiv a b (k, l)) =
      aliasMomentum a (aliasMomentum b q k) l := by
  funext j
  simp only [aliasMomentum, referenceChainAliasPairEquiv_val, Nat.cast_add, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne a), Nat.cast_ne_zero.mpr (NeZero.ne b)]
  ring

private theorem aliasF_nested (a b : ℕ) [NeZero a] [NeZero b] (ha : Odd a) (hb : Odd b)
    (q : Fin 4 → ℝ) (k : Fin 4 → Fin b) (l : Fin 4 → Fin a) :
    aliasF (a * b) q (referenceChainAliasPairEquiv a b (k, l)) =
      aliasF a (aliasMomentum b q k) l * aliasF b q k := by
  rw [aliasF, aliasF, aliasF, ← Finset.prod_mul_distrib]
  rw [aliasMomentum_nested]
  apply Finset.prod_congr rfl
  intro j _
  rw [aliasFactor_mul a b ha hb]
  congr 1
  have h : (a : ℝ) * aliasMomentum a (aliasMomentum b q k) l j =
      aliasMomentum b q k j + (l j : ℕ) * (2 * Real.pi) := by
    unfold aliasMomentum
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne a)]
  rw [h]
  apply Complex.ofReal_injective
  rw [← referenceChainCenteredFactor_ofReal _ hb, ← referenceChainCenteredFactor_ofReal _ hb]
  push_cast
  exact referenceChainCenteredFactor_add_period b _ (l j : ℕ)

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

private theorem aliasF_sq_sum (s : ℕ) [NeZero s] (hs : Odd s) (q : Fin 4 → ℝ) :
    ∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 = 1 := by
  simp only [aliasF, ← Finset.prod_pow, aliasMomentum]
  calc
    _ = ∏ j : Fin 4, ∑ k : Fin s, aliasFactor s ((q j + 2 * Real.pi * (k : ℕ)) / s) ^ 2 :=
      Fintype.prod_sum _ |>.symm
    _ = _ := by simp only [aliasFactor_sq_sum s hs, prod_const_one]

private theorem tau_step_z4 (b m : ℕ) : tau b (m + 1) = tau b m / (b : ℝ) ^ 2 + 1 := by
  unfold tau
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ, Finset.sum_mul, div_eq_mul_inv]

private theorem aliasA_nested (a b : ℕ) [NeZero a] [NeZero b] (ν t : ℝ) (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin b) (l : Fin 4 → Fin a) :
    aliasA (a * b) ν ((b : ℝ) ^ 2 * t) q (referenceChainAliasPairEquiv a b (k, l)) =
      (b : ℝ) ^ 2 * aliasA a ν t (aliasMomentum b q k) l := by
  unfold aliasA
  rw [aliasMomentum_nested, Nat.cast_mul]
  ring

/-- The covariance recursion of lines 608 and 1665, evaluated on real momenta. -/
public theorem referenceChain_linkDenom (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) (ν t : ℝ)
    (q : Fin 4 → ℝ) :
    linkDenom b m ν t q = (b : ℝ) ^ 2 * refSymbol b (m + 1) ν ((b : ℝ) ^ 2 * t) q := by
  let a := b ^ m
  have ha : Odd a := hb.pow
  have hb₀ : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b))
  have hsum (ν' t' : ℝ) :
      (∑ l : Fin 4 → Fin (b ^ (m + 1)), aliasF (b ^ (m + 1)) q l ^ 2 /
            aliasA (b ^ (m + 1)) ν' t' q l) =
        ∑ k : Fin 4 → Fin b, ∑ l : Fin 4 → Fin a,
          aliasF (a * b) q (referenceChainAliasPairEquiv a b (k, l)) ^ 2 /
            aliasA (a * b) ν' t' q (referenceChainAliasPairEquiv a b (k, l)) := by
    rw [pow_succ]
    let F (z : Fin 4 → Fin (a * b)) := aliasF (a * b) q z ^ 2 / aliasA (a * b) ν' t' q z
    calc
      _ = ∑ kl, F (referenceChainAliasPairEquiv a b kl) := ((referenceChainAliasPairEquiv a b).sum_comp F).symm
      _ = _ := Fintype.sum_prod_type _
  unfold linkDenom refSymbol
  rw [tau_step_z4, hsum, mul_add, mul_add, mul_one]
  rw [mul_div_cancel₀ _ hb₀]
  have hscale :
      (b : ℝ) ^ 2 * (∑ k : Fin 4 → Fin b, ∑ l : Fin 4 → Fin a,
        aliasF (a * b) q (referenceChainAliasPairEquiv a b (k, l)) ^ 2 /
          aliasA (a * b) ν ((b : ℝ) ^ 2 * t) q (referenceChainAliasPairEquiv a b (k, l))) =
      ∑ k : Fin 4 → Fin b, aliasF b q k ^ 2 *
        ∑ l : Fin 4 → Fin a, aliasF a (aliasMomentum b q k) l ^ 2 /
          aliasA a ν t (aliasMomentum b q k) l := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [aliasF_nested a b ha hb, aliasA_nested a b, ← mul_div_assoc, mul_div_mul_left _ _ hb₀]
    ring
  rw [hscale]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, aliasF_sq_sum b hb, one_mul]
  ac_rfl

/-- Woodbury's covariance correction in a single fiber of aliases. The
identity uses the covariance recursion and is valid wherever its denominator
is nonzero, including almost every momentum at mass zero. -/
public theorem referenceChain_gammaSymbol_sub (b : ℕ) [NeZero b] (hb : Odd b)
    (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) (k k' : Fin 4 → Fin b)
    (hD : linkDenom b m ν t q ≠ 0) :
    (if k = k' then refSymbol b m ν t (aliasMomentum b q k) else 0) -
        gammaSymbol b m ν t q k k' =
      (b : ℝ) ^ 2 * (linkSymbol b m ν t q k *
        refSymbol b (m + 1) ν ((b : ℝ) ^ 2 * t) q * linkSymbol b m ν t q k') := by
  rw [gammaSymbol, sub_sub_cancel, linkSymbol, linkSymbol]
  have hrel := referenceChain_linkDenom b hb m ν t q
  field_simp [hD]
  linear_combination
    (aliasF b q k * aliasF b q k' * refSymbol b m ν t (aliasMomentum b q k) *
      refSymbol b m ν t (aliasMomentum b q k')) * hrel

private theorem fold_pow (b i m : ℕ) (hi : i ≤ m) :
    b ^ (m - i) * b = b ^ (m + 1 - i) := by
  rw [← pow_succ, show m - i + 1 = m + 1 - i by omega]

/-- Aliases for the map from level `i` to level `m+1` are indexed by
an alias for the last step and then one for the map from `i` to `m`. -/
@[expose] public def referenceChainFoldAliases (b i m : ℕ) (hi : i ≤ m) :
    ((Fin 4 → Fin b) × (Fin 4 → Fin (b ^ (m - i)))) ≃ (Fin 4 → Fin (b ^ (m + 1 - i))) :=
  (referenceChainAliasPairEquiv (b ^ (m - i)) b).trans (Equiv.piCongrRight fun _ => finCongr (by rw [← pow_succ, show m - i + 1 = m + 1 - i by omega]))

/-- The direct and nested aliases have the same momentum. -/
public theorem referenceChain_nestedMomentum (b : ℕ) [NeZero b] (i m : ℕ) (hi : i ≤ m)
    (q : Fin 4 → ℝ) (k : Fin 4 → Fin b) (l : Fin 4 → Fin (b ^ (m - i))) :
    aliasMomentum (b ^ (m + 1 - i)) q (referenceChainFoldAliases b i m hi (k, l)) =
      aliasMomentum (b ^ (m - i)) (aliasMomentum b q k) l := by
  have H (s s' : ℕ) (h : s = s') (L : Fin 4 → Fin s) :
      aliasMomentum s' q (fun j => (L j).cast h) = aliasMomentum s q L := by
    subst s'
    rfl
  change aliasMomentum _ q (fun j => ((referenceChainAliasPairEquiv (b ^ (m - i)) b (k, l)) j).cast
    (fold_pow b i m hi)) = _
  rw [H, aliasMomentum_nested]

/-- The pointwise multiplication of the symbols behind the composition
of the level-to-level conditional means (paper lines 608 and 675).
The factor `b²` accounts for the two different normalizations of the last link. -/
public theorem referenceChain_nestedMeanSymbol (b : ℕ) [NeZero b] (hb : Odd b)
    (i m : ℕ) (hi : i ≤ m) (ν t : ℝ) (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin b) (l : Fin 4 → Fin (b ^ (m - i)))
    (hmid : refSymbol b m ν t (aliasMomentum b q k) ≠ 0) :
    condMeanSymbol b i (m + 1) ν ((b : ℝ) ^ 2 * t) q
      (referenceChainFoldAliases b i m hi (k, l)) =
      (b : ℝ) ^ 2 * (condMeanSymbol b i m ν t (aliasMomentum b q k) l * linkSymbol b m ν t q k) := by
  let a := b ^ (m - i)
  have hF : aliasF (b ^ (m + 1 - i)) q (referenceChainFoldAliases b i m hi (k, l)) =
      aliasF a (aliasMomentum b q k) l * aliasF b q k := by
    have H (s s' : ℕ) (h : s = s') (L : Fin 4 → Fin s) :
        aliasF s' q (fun j => (L j).cast h) = aliasF s q L := by
      subst s'
      rfl
    change aliasF _ q (fun j => ((referenceChainAliasPairEquiv a b (k, l)) j).cast
      (fold_pow b i m hi)) = _
    rw [H, aliasF_nested a b hb.pow hb]
  have hb₀ : (b : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne b))
  have hm : (b : ℝ) ^ 2 * t / ((b : ℝ) ^ (m + 1 - i)) ^ 2 =
      t / ((b : ℝ) ^ (m - i)) ^ 2 := by
    rw [show m + 1 - i = m - i + 1 by omega, pow_succ (b : ℝ) (m - i), mul_pow,
      mul_comm (((b : ℝ) ^ (m - i)) ^ 2), mul_div_mul_left _ _ hb₀]
  rw [condMeanSymbol, hm, hF, referenceChain_nestedMomentum, condMeanSymbol, linkSymbol,
    referenceChain_linkDenom b hb]
  generalize refSymbol b i ν (t / ((b : ℝ) ^ (m - i)) ^ 2)
    (aliasMomentum (b ^ (m - i)) (aliasMomentum b q k) l) = C
  generalize refSymbol b (m + 1) ν ((b : ℝ) ^ 2 * t) q = D
  generalize hE : refSymbol b m ν t (aliasMomentum b q k) = E at hmid ⊢
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  field_simp [hmid, hb₀, Nat.cast_ne_zero.mpr (NeZero.ne b)]
  dsimp only [a]
  ring

end Phi44.Proofs
