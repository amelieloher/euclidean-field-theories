module

public import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Clearing the covariance poles

The common denominator of the alias sum in line 601 gives a periodic
numerator and denominator. For the one-step conditional mean (line 608),
the corresponding common denominator removes the individual covariance poles.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs

private abbrev ChainMomentum := Fin 4 → ℂ

private noncomputable def chainAlias (s : ℕ) (q : ChainMomentum)
    (k : Fin 4 → Fin s) : ChainMomentum :=
  fun i => (q i + 2 * Real.pi * (k i : ℕ)) / s

private noncomputable def chainFilter (s : ℕ) (p : ChainMomentum) : ℂ :=
  ∏ i, referenceChainCenteredFactor s (p i)

private noncomputable def chainOmega (p : ChainMomentum) : ℂ :=
  ∑ j, 2 * (1 - cos (p j))

private noncomputable def chainSmoothing (p : ChainMomentum) : ℂ :=
  1 - chainOmega p / 64

private noncomputable def chainEnergy (s : ℕ) (ν t : ℝ) (p : ChainMomentum) : ℂ :=
  (ν : ℂ) * (s : ℂ) ^ 2 * chainOmega p + (t : ℂ) * chainSmoothing p

private noncomputable def exceptProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ)
    (i : ι) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, f j

private theorem exceptProduct_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℂ) (i : ι) :
    exceptProduct f i = ∏ j, if j = i then 1 else f j := by
  rw [exceptProduct, ← Finset.filter_ne', Finset.prod_filter]
  simp only [ite_not]

private theorem exceptProduct_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : ι ≃ ι') (f : ι' → ℂ) (i : ι) :
    exceptProduct (f ∘ e) i = exceptProduct f (e i) := by
  rw [exceptProduct_ite, exceptProduct_ite]
  exact Fintype.prod_equiv e _ _ fun k => by simp

private def shiftAlias (s : ℕ) [NeZero s] (j : Fin 4) :
    (Fin 4 → Fin s) ≃ (Fin 4 → Fin s) :=
  Equiv.addRight (Pi.single j 1)

private theorem chainAlias_shift {s : ℕ} [NeZero s] (q : ChainMomentum) (j : Fin 4)
    (k : Fin 4 → Fin s) :
    ∃ v : Site, chainAlias s (Function.update q j (q j + 2 * Real.pi)) k =
      fun i => chainAlias s q (shiftAlias s j k) i + (v i : ℂ) * (2 * Real.pi) := by
  classical
  have hs : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  let v : Site := Pi.single j (if (k j : ℕ) + 1 = s then 1 else 0)
  refine ⟨v, funext fun i => ?_⟩
  by_cases hi : i = j
  · subst i
    have hval : ((k j + 1 : Fin s) : ℕ) = if (k j : ℕ) + 1 = s then 0 else (k j : ℕ) + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · have hk := (k j).isLt
        exact Nat.mod_eq_of_lt (by omega)
    simp only [v, chainAlias, shiftAlias, Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same,
      Function.update_self, hval]
    split_ifs with hk
    · have hcast : ((k j : ℕ) : ℂ) = s - 1 := by
        have hcast' : ((k j : ℕ) : ℂ) + 1 = s := by exact_mod_cast hk
        exact eq_sub_of_add_eq hcast'
      rw [hcast]
      field_simp [hs]
      push_cast
      ring
    · push_cast
      ring
  · simp [v, chainAlias, shiftAlias, hi]

private theorem chainFilter_translate (s : ℕ) (p : ChainMomentum) (v : Site) :
    chainFilter s (fun i => p i + (v i : ℂ) * (2 * Real.pi)) = chainFilter s p := by
  unfold chainFilter
  exact Finset.prod_congr rfl fun i _ => referenceChainCenteredFactor_add_period s _ (v i)

private theorem chainOmega_translate (p : ChainMomentum) (v : Site) :
    chainOmega (fun i => p i + (v i : ℂ) * (2 * Real.pi)) = chainOmega p := by
  unfold chainOmega
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.cos_add_int_mul_two_pi]

private theorem chainEnergy_translate (s : ℕ) (ν t : ℝ) (p : ChainMomentum) (v : Site) :
    chainEnergy s ν t (fun i => p i + (v i : ℂ) * (2 * Real.pi)) = chainEnergy s ν t p := by
  unfold chainEnergy chainSmoothing
  rw [chainOmega_translate]

private noncomputable def poles (s : ℕ) (ν t : ℝ) (q : ChainMomentum) : ℂ :=
  ∏ k : Fin 4 → Fin s, chainEnergy s ν t (chainAlias s q k)

private noncomputable def numerator (s : ℕ) (τ ν t : ℝ) (q : ChainMomentum) : ℂ :=
  (τ : ℂ) * poles s ν t q + ∑ k : Fin 4 → Fin s,
    chainFilter s (chainAlias s q k) ^ 2 * chainSmoothing (chainAlias s q k) *
      exceptProduct (fun l => chainEnergy s ν t (chainAlias s q l)) k

private theorem poles_periodic (s : ℕ) [NeZero s] (ν t : ℝ) (q : ChainMomentum) (j : Fin 4) :
    poles s ν t (Function.update q j (q j + 2 * Real.pi)) = poles s ν t q := by
  unfold poles
  exact Fintype.prod_equiv (shiftAlias s j) _ _ fun k => by
    obtain ⟨v, hv⟩ := chainAlias_shift q j k
    rw [hv, chainEnergy_translate]

private theorem numerator_periodic (s : ℕ) [NeZero s] (τ ν t : ℝ) (q : ChainMomentum) (j : Fin 4) :
    numerator s τ ν t (Function.update q j (q j + 2 * Real.pi)) = numerator s τ ν t q := by
  unfold numerator
  rw [poles_periodic]
  congr 1
  refine Fintype.sum_equiv (shiftAlias s j) _ _ fun k => ?_
  have henergy (l : Fin 4 → Fin s) : chainEnergy s ν t
      (chainAlias s (Function.update q j (q j + 2 * Real.pi)) l) =
        chainEnergy s ν t (chainAlias s q (shiftAlias s j l)) := by
    obtain ⟨v, hv⟩ := chainAlias_shift q j l
    rw [hv, chainEnergy_translate]
  obtain ⟨v, hv⟩ := chainAlias_shift q j k
  rw [show (fun l => chainEnergy s ν t
    (chainAlias s (Function.update q j (q j + 2 * Real.pi)) l)) =
      (fun l => chainEnergy s ν t (chainAlias s q l)) ∘ shiftAlias s j from funext henergy,
    exceptProduct_equiv, hv, chainFilter_translate]
  unfold chainSmoothing
  rw [chainOmega_translate]

private theorem translate_of_periodic (F : ChainMomentum → ℂ)
    (hF : ∀ q j, F (Function.update q j (q j + 2 * Real.pi)) = F q)
    (p : ChainMomentum) (v : Site) :
    F (fun i => p i + (v i : ℂ) * (2 * Real.pi)) = F p := by
  classical
  have hcoord (q : ChainMomentum) (j : Fin 4) :
      Function.Periodic (fun w => F (Function.update q j w)) (2 * Real.pi : ℂ) := by
    intro w
    simpa only [Function.update_idem, Function.update_self] using hF (Function.update q j w) j
  have h (s : Finset (Fin 4)) :
      F (fun j => if j ∈ s then p j + (v j : ℂ) * (2 * Real.pi) else p j) = F p := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]
    | insert j s hj ih =>
      rw [← ih]
      convert (hcoord (fun k => if k ∈ s then p k + (v k : ℂ) * (2 * Real.pi) else p k) j).int_mul
        (v j) (p j) using 2
      · funext k
        by_cases hk : k = j
        · subst k
          simp
        · simp [Finset.mem_insert, hk]
      · funext k
        by_cases hk : k = j
        · subst k
          simp [hj]
        · simp [Function.update_of_ne hk]
  simpa only [Finset.mem_univ, ite_true] using h Finset.univ

@[fun_prop] private theorem chainAlias_diff (s : ℕ) (k : Fin 4 → Fin s) :
    Differentiable ℂ (fun q => chainAlias s q k) := by
  unfold chainAlias
  fun_prop

@[fun_prop] private theorem chainFilter_diff (s : ℕ) : Differentiable ℂ (chainFilter s) := by
  unfold chainFilter referenceChainCenteredFactor
  fun_prop

@[fun_prop] private theorem chainEnergy_diff (s : ℕ) (ν t : ℝ) : Differentiable ℂ (chainEnergy s ν t) := by
  unfold chainEnergy chainSmoothing chainOmega
  fun_prop

@[fun_prop] private theorem poles_diff (s : ℕ) (ν t : ℝ) : Differentiable ℂ (poles s ν t) := by
  unfold poles
  fun_prop

@[fun_prop] private theorem numerator_diff (s : ℕ) (τ ν t : ℝ) :
    Differentiable ℂ (numerator s τ ν t) := by
  unfold numerator chainSmoothing chainOmega exceptProduct
  fun_prop

private noncomputable def linkPoles (b m : ℕ) (ν t : ℝ) (q : ChainMomentum)
    (k : Fin 4 → Fin b) : ℂ :=
  poles (b ^ m) ν t (chainAlias b q k)

private noncomputable def linkCoefficient (b m : ℕ) (ν t : ℝ) (q : ChainMomentum)
    (k : Fin 4 → Fin b) : ℂ :=
  chainFilter b (chainAlias b q k) * numerator (b ^ m) (tau b m) ν t (chainAlias b q k) *
    exceptProduct (linkPoles b m ν t q) k

private noncomputable def clearedLinkDenom (b m : ℕ) (ν t : ℝ) (q : ChainMomentum) : ℂ :=
  (b : ℂ) ^ 2 * ∏ k, linkPoles b m ν t q k +
    ∑ k, chainFilter b (chainAlias b q k) * linkCoefficient b m ν t q k

private noncomputable def linkPhase (p : ChainMomentum) (x : Site) : ℂ :=
  exp ((∑ j, p j * (x j : ℂ)) * I)

private noncomputable def clearedLinkNumerator (b m : ℕ) (ν t : ℝ) (x : Site) (q : ChainMomentum) : ℂ :=
  (b : ℂ)⁻¹ * ∑ k, linkCoefficient b m ν t q k * linkPhase (chainAlias b q k) x

private theorem linkPoles_periodic (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (q : ChainMomentum)
    (j : Fin 4) (k : Fin 4 → Fin b) :
    linkPoles b m ν t (Function.update q j (q j + 2 * Real.pi)) k =
      linkPoles b m ν t q (shiftAlias b j k) := by
  obtain ⟨v, hv⟩ := chainAlias_shift q j k
  unfold linkPoles
  rw [hv, translate_of_periodic _ (poles_periodic (b ^ m) ν t)]

private theorem linkCoefficient_periodic (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (q : ChainMomentum)
    (j : Fin 4) (k : Fin 4 → Fin b) :
    linkCoefficient b m ν t (Function.update q j (q j + 2 * Real.pi)) k =
      linkCoefficient b m ν t q (shiftAlias b j k) := by
  obtain ⟨v, hv⟩ := chainAlias_shift q j k
  unfold linkCoefficient
  rw [show linkPoles b m ν t (Function.update q j (q j + 2 * Real.pi)) =
    linkPoles b m ν t q ∘ shiftAlias b j from funext (linkPoles_periodic b m ν t q j),
    exceptProduct_equiv, hv, chainFilter_translate,
    translate_of_periodic _ (numerator_periodic (b ^ m) (tau b m) ν t)]

private theorem clearedLinkDenom_periodic (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ)
    (q : ChainMomentum) (j : Fin 4) :
    clearedLinkDenom b m ν t (Function.update q j (q j + 2 * Real.pi)) =
      clearedLinkDenom b m ν t q := by
  have hp := Fintype.prod_equiv (shiftAlias b j) _ _ (linkPoles_periodic b m ν t q j)
  unfold clearedLinkDenom
  rw [hp]
  congr 1
  refine Fintype.sum_equiv (shiftAlias b j) _ _ fun k => ?_
  obtain ⟨v, hv⟩ := chainAlias_shift q j k
  rw [linkCoefficient_periodic, hv, chainFilter_translate]

private theorem linkPhase_translate (p : ChainMomentum) (x v : Site) :
    linkPhase (fun j => p j + (v j : ℂ) * (2 * Real.pi)) x = linkPhase p x := by
  unfold linkPhase
  have h : (∑ j, (p j + (v j : ℂ) * (2 * Real.pi)) * (x j : ℂ)) * I =
      (∑ j, p j * (x j : ℂ)) * I + ((∑ j, v j * x j : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  -- Keep the integer frequency intact for the periodicity of the exponential.
  calc
    _ = exp ((∑ j, p j * (x j : ℂ)) * I +
          ((∑ j, v j * x j : ℤ) : ℂ) * (2 * Real.pi * I)) := congrArg exp h
    _ = _ := by rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]

private theorem clearedLinkNumerator_periodic (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (x : Site)
    (q : ChainMomentum) (j : Fin 4) :
    clearedLinkNumerator b m ν t x (Function.update q j (q j + 2 * Real.pi)) =
      clearedLinkNumerator b m ν t x q := by
  unfold clearedLinkNumerator
  congr 1
  refine Fintype.sum_equiv (shiftAlias b j) _ _ fun k => ?_
  obtain ⟨v, hv⟩ := chainAlias_shift q j k
  rw [linkCoefficient_periodic, hv, linkPhase_translate]

@[fun_prop] private theorem linkPoles_diff (b m : ℕ) (ν t : ℝ) (k : Fin 4 → Fin b) :
    Differentiable ℂ (fun q => linkPoles b m ν t q k) := by
  unfold linkPoles
  fun_prop

@[fun_prop] private theorem linkCoefficient_diff (b m : ℕ) (ν t : ℝ) (k : Fin 4 → Fin b) :
    Differentiable ℂ (fun q => linkCoefficient b m ν t q k) := by
  unfold linkCoefficient exceptProduct
  fun_prop

@[fun_prop] private theorem clearedLinkDenom_diff (b m : ℕ) (ν t : ℝ) :
    Differentiable ℂ (clearedLinkDenom b m ν t) := by
  unfold clearedLinkDenom
  fun_prop

@[fun_prop] private theorem clearedLinkNumerator_diff (b m : ℕ) (ν t : ℝ) (x : Site) :
    Differentiable ℂ (clearedLinkNumerator b m ν t x) := by
  unfold clearedLinkNumerator linkPhase
  fun_prop

private def embedReal (p : Fin 4 → ℝ) : ChainMomentum := fun j => p j

private noncomputable def realSmoothing (p : Fin 4 → ℝ) : ℝ := 1 - omegaSymbol p / 64

private noncomputable def realEnergy (s : ℕ) (ν t : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  ν * (s : ℝ) ^ 2 * omegaSymbol p + t * realSmoothing p

private noncomputable def realPoles (s : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  ∏ k : Fin 4 → Fin s, realEnergy s ν t (aliasMomentum s q k)

private noncomputable def realNumerator (s : ℕ) (τ ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  τ * realPoles s ν t q + ∑ k : Fin 4 → Fin s,
    aliasF s q k ^ 2 * realSmoothing (aliasMomentum s q k) *
      ∏ l ∈ Finset.univ.erase k, realEnergy s ν t (aliasMomentum s q l)

private theorem chainAlias_real (s : ℕ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    chainAlias s (embedReal q) k = embedReal (aliasMomentum s q k) := by
  funext j
  simp only [chainAlias, embedReal, aliasMomentum]
  push_cast
  rfl

private theorem chainSmoothing_real (p : Fin 4 → ℝ) :
    chainSmoothing (embedReal p) = (realSmoothing p : ℂ) := by
  simp only [chainSmoothing, chainOmega, realSmoothing, omegaSymbol, embedReal]
  push_cast
  rfl

private theorem chainEnergy_real (s : ℕ) (ν t : ℝ) (p : Fin 4 → ℝ) :
    chainEnergy s ν t (embedReal p) = (realEnergy s ν t p : ℂ) := by
  have he : chainOmega (embedReal p) = (omegaSymbol p : ℂ) := by
    simp only [chainOmega, omegaSymbol, embedReal]
    push_cast
    rfl
  rw [chainEnergy, chainSmoothing_real, he, realEnergy]
  push_cast
  rfl

private theorem chainFilter_alias_real (s : ℕ) [NeZero s] (hs : Odd s) (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) :
    chainFilter s (chainAlias s (embedReal q) k) = (aliasF s q k : ℂ) := by
  rw [chainFilter, chainAlias_real]
  simp only [embedReal, referenceChainCenteredFactor_ofReal s hs, aliasF, ofReal_prod]

private theorem poles_real (s : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) :
    poles s ν t (embedReal q) = (realPoles s ν t q : ℂ) := by
  simp only [poles, chainAlias_real, chainEnergy_real, realPoles, ofReal_prod]

private theorem numerator_real (s : ℕ) [NeZero s] (hs : Odd s) (τ ν t : ℝ) (q : Fin 4 → ℝ) :
    numerator s τ ν t (embedReal q) = (realNumerator s τ ν t q : ℂ) := by
  simp only [numerator, realNumerator, poles_real, ofReal_add, ofReal_mul, ofReal_sum,
    ofReal_pow, ofReal_prod, exceptProduct, chainFilter_alias_real s hs]
  simp only [chainAlias_real, chainEnergy_real, chainSmoothing_real]

private theorem realSmoothing_pos (p : Fin 4 → ℝ) : 0 < realSmoothing p := by
  have h : omegaSymbol p ≤ 16 := calc
    _ ≤ ∑ j : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p j)]
    _ = _ := by norm_num
  unfold realSmoothing
  linarith only [h]

private theorem realEnergy_nonneg (s : ℕ) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (p : Fin 4 → ℝ) :
    0 ≤ realEnergy s ν t p := by
  have hω : 0 ≤ omegaSymbol p := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hB := (realSmoothing_pos p).le
  unfold realEnergy
  positivity

private theorem alias_zero_iff (s : ℕ) [NeZero s] {q : Fin 4 → ℝ} (hq : q ∈ momentumBox)
    (k : Fin 4 → Fin s) :
    aliasMomentum s q k = 0 ↔ q = 0 ∧ k = 0 := by
  constructor
  · intro h
    have hc (j) : q j + 2 * Real.pi * (k j : ℕ) = 0 := by
      have hh := congrFun h j
      simp only [aliasMomentum, Pi.zero_apply] at hh
      exact (div_eq_zero_iff.mp hh).resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne s))
    have hk (j) : (k j : ℕ) = 0 := by
      by_contra hn
      have hkr : (1 : ℝ) ≤ (k j : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hl := (hq j (Set.mem_univ _)).1
      nlinarith only [hc j, hl, mul_nonneg (show 0 ≤ (k j : ℕ) - (1 : ℝ) by linarith)
        Real.pi_pos.le, Real.pi_pos]
    refine ⟨funext fun j => ?_, funext fun j => Fin.ext (hk j)⟩
    simpa only [hk j, Nat.cast_zero, mul_zero, add_zero, Pi.zero_apply] using hc j
  · rintro ⟨rfl, rfl⟩
    ext j
    simp [aliasMomentum]

private theorem alias_bounds (s : ℕ) [NeZero s] {q : Fin 4 → ℝ} (hq : q ∈ momentumBox)
    (k : Fin 4 → Fin s) (j : Fin 4) :
    -(2 * Real.pi) < aliasMomentum s q k j ∧ aliasMomentum s q k j < 2 * Real.pi := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs₁ : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have hk : ((k j : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast (k j).isLt
  have ha := hq j (Set.mem_univ _)
  simp only [aliasMomentum, lt_div_iff₀ hs, div_lt_iff₀ hs]
  constructor
  · nlinarith only [ha.1, Real.pi_pos, mul_nonneg (sub_nonneg.mpr hs₁) Real.pi_pos.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (k j : ℕ)) Real.pi_pos.le]
  · nlinarith only [ha.2, Real.pi_pos, mul_nonneg (sub_nonneg.mpr hk) Real.pi_pos.le]

private theorem realEnergy_alias_pos (s : ℕ) [NeZero s] {ν t : ℝ} (hν : 0 < ν)
    (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (k : Fin 4 → Fin s)
    (hne : t ≠ 0 ∨ q ≠ 0 ∨ k ≠ 0) : 0 < realEnergy s ν t (aliasMomentum s q k) := by
  let p := aliasMomentum s q k
  rcases hne with ht₀ | hqk
  · have hω : 0 ≤ omegaSymbol p := Finset.sum_nonneg fun j _ =>
      mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
    exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hν.le (sq_nonneg _)) hω)
      (mul_pos (lt_of_le_of_ne ht ht₀.symm) (realSmoothing_pos p))
  · have hp : p ≠ 0 := by
      intro hz
      have he := (alias_zero_iff s hq k).mp hz
      exact hqk.elim (fun h => h he.1) (fun h => h he.2)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
    have href := alias_bounds s hq k j
    have hc : Real.cos (p j) < 1 := lt_of_le_of_ne (Real.cos_le_one _) fun he =>
      hj ((Real.cos_eq_one_iff_of_lt_of_lt href.1 href.2).mp he)
    have hω : 0 < omegaSymbol p :=
      (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hc)).trans_le
        (Finset.single_le_sum (f := fun i => 2 * (1 - Real.cos (p i)))
          (fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
          (Finset.mem_univ j))
    exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos hν (pow_pos (Nat.cast_pos.mpr (NeZero.pos s)) _)) hω)
      (mul_nonneg ht (realSmoothing_pos p).le)

private theorem realPoles_pos (s : ℕ) [NeZero s] {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t)
    {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (hne : t ≠ 0 ∨ q ≠ 0) : 0 < realPoles s ν t q := by
  exact Finset.prod_pos fun k _ => realEnergy_alias_pos s hν ht hq k (hne.imp_right Or.inl)

private theorem realNumerator_nonneg (s : ℕ) {τ ν t : ℝ} (hτ : 0 ≤ τ) (hν : 0 ≤ ν) (ht : 0 ≤ t)
    (q : Fin 4 → ℝ) : 0 ≤ realNumerator s τ ν t q := by
  have ha (k : Fin 4 → Fin s) := realEnergy_nonneg s hν ht (aliasMomentum s q k)
  exact add_nonneg (mul_nonneg hτ (Finset.prod_nonneg fun _ _ => ha _))
    (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (realSmoothing_pos _).le)
        (Finset.prod_nonneg fun _ _ => ha _))

private theorem realNumerator_origin_pos (s : ℕ) [NeZero s] {τ ν : ℝ} (hτ : 0 ≤ τ) (hν : 0 < ν) :
    0 < realNumerator s τ ν 0 0 := by
  let α : Fin 4 → Fin s := 0
  have hq : (0 : Fin 4 → ℝ) ∈ momentumBox := fun _ _ =>
    ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩
  have hprod : 0 < ∏ l ∈ Finset.univ.erase α, realEnergy s ν 0 (aliasMomentum s 0 l) :=
    Finset.prod_pos fun l hl => realEnergy_alias_pos s hν le_rfl hq l
      (Or.inr (Or.inr (Finset.ne_of_mem_erase hl)))
  have hF : aliasF s 0 α = 1 := by simp [α, aliasF, aliasMomentum, aliasFactor]
  have hmain := mul_pos
    (mul_pos (show 0 < aliasF s 0 α ^ 2 by simp [hF]) (realSmoothing_pos (aliasMomentum s 0 α))) hprod
  unfold realNumerator
  refine add_pos_of_nonneg_of_pos (mul_nonneg hτ
    (Finset.prod_nonneg fun _ _ => realEnergy_nonneg s hν.le le_rfl _)) ?_
  exact hmain.trans_le (Finset.single_le_sum
    (f := fun k => aliasF s 0 k ^ 2 * realSmoothing (aliasMomentum s 0 k) *
      ∏ l ∈ Finset.univ.erase k, realEnergy s ν 0 (aliasMomentum s 0 l))
    (fun _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (realSmoothing_pos _).le)
      (Finset.prod_nonneg fun _ _ => realEnergy_nonneg s hν.le le_rfl _)) (Finset.mem_univ _))

private theorem realRepresentative (p : Fin 4 → ℝ) :
    ∃ q ∈ momentumBox, ∃ v : Site, p = fun i => q i + (v i : ℝ) * (2 * Real.pi) := by
  have hh : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  let q (j : Fin 4) := toIcoMod hh (-Real.pi) (p j)
  let v (j : Fin 4) := toIcoDiv hh (-Real.pi) (p j)
  refine ⟨q, fun j _ => ?_, v, funext fun j => ?_⟩
  · have hq := toIcoMod_mem_Ico hh (-Real.pi) (p j)
    exact ⟨hq.1, hq.2.le.trans_eq (by ring)⟩
  · simpa only [q, v, zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hh (-Real.pi) (p j)).symm

private theorem realPoles_nonneg (s : ℕ) {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (p : Fin 4 → ℝ) :
    0 ≤ realPoles s ν t p :=
  Finset.prod_nonneg fun _ _ => realEnergy_nonneg s hν ht _

private theorem realPoles_at_alias_pos (b s : ℕ) [NeZero b] [NeZero s] {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (k : Fin 4 → Fin b)
    (hne : t ≠ 0 ∨ q ≠ 0 ∨ k ≠ 0) : 0 < realPoles s ν t (aliasMomentum b q k) := by
  obtain ⟨p, hp, v, hv⟩ := realRepresentative (aliasMomentum b q k)
  have he : realPoles s ν t (aliasMomentum b q k) = realPoles s ν t p := by
    apply Complex.ofReal_injective
    rw [← poles_real, ← poles_real]
    have he : embedReal (aliasMomentum b q k) = fun j => embedReal p j + (v j : ℂ) * (2 * Real.pi) := by
      rw [hv]
      funext j
      simp only [embedReal, ofReal_add, ofReal_mul, ofReal_intCast, ofReal_ofNat]
    rw [he, translate_of_periodic _ (poles_periodic s ν t)]
  rw [he]
  refine realPoles_pos s hν ht hp (hne.imp_right fun h => ?_)
  intro hp₀
  have hk₀ : aliasMomentum b q k = 0 := by
    funext j
    have hc : Real.cos (aliasMomentum b q k j) = 1 := by
      rw [congrFun hv j, hp₀, Pi.zero_apply, zero_add]
      exact Real.cos_int_mul_two_pi (v j)
    have hbound := alias_bounds b hq k j
    exact (Real.cos_eq_one_iff_of_lt_of_lt hbound.1 hbound.2).mp hc
  have hk := (alias_zero_iff b hq k).mp hk₀
  exact h.elim (fun hq' => hq' hk.1) fun hk' => hk' hk.2

private theorem realNumerator_factor (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (q : Fin 4 → ℝ) (hp : realPoles (b ^ m) ν t q ≠ 0) :
    realNumerator (b ^ m) (tau b m) ν t q = realPoles (b ^ m) ν t q * refSymbol b m ν t q := by
  let s := b ^ m
  have hB (k : Fin 4 → Fin s) : realSmoothing (aliasMomentum s q k) ≠ 0 := (realSmoothing_pos _).ne'
  have hE (k : Fin 4 → Fin s) : realEnergy s ν t (aliasMomentum s q k) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hp) k (Finset.mem_univ _)
  have hA (k : Fin 4 → Fin s) :
      aliasA s ν t q k = realEnergy s ν t (aliasMomentum s q k) /
        realSmoothing (aliasMomentum s q k) := by
    unfold aliasA realEnergy
    rw [add_div, mul_div_cancel_right₀ _ (hB k)]
    rfl
  unfold realNumerator refSymbol
  rw [mul_add, Finset.mul_sum, mul_comm (realPoles _ _ _ q) (tau b m)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hA, div_div_eq_mul_div, mul_div_assoc]
  have h : realEnergy s ν t (aliasMomentum s q k) *
      (∏ l ∈ Finset.univ.erase k, realEnergy s ν t (aliasMomentum s q l)) =
      realPoles s ν t q := Finset.mul_prod_erase _ (fun l => realEnergy s ν t (aliasMomentum s q l)) (Finset.mem_univ k)
  rw [← h]
  field_simp [hE k]
  ring

private noncomputable def realLinkDenom (b m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  (b : ℝ) ^ 2 * (∏ k : Fin 4 → Fin b, realPoles (b ^ m) ν t (aliasMomentum b q k)) +
    ∑ k : Fin 4 → Fin b, aliasF b q k ^ 2 * realNumerator (b ^ m) (tau b m) ν t (aliasMomentum b q k) *
      ∏ l ∈ Finset.univ.erase k, realPoles (b ^ m) ν t (aliasMomentum b q l)

private theorem clearedLinkDenom_real (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ) (ν t : ℝ)
    (q : Fin 4 → ℝ) : clearedLinkDenom b m ν t (embedReal q) = (realLinkDenom b m ν t q : ℂ) := by
  simp only [clearedLinkDenom, realLinkDenom, linkCoefficient, linkPoles, exceptProduct,
    chainFilter_alias_real b hb]
  simp only [chainAlias_real, poles_real, numerator_real _ hb.pow,
    ofReal_add, ofReal_mul, ofReal_pow, ofReal_natCast, ofReal_prod, ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem realLinkDenom_pos (b : ℕ) [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) :
    0 < realLinkDenom b m ν t q := by
  let s := b ^ m
  let A (k : Fin 4 → Fin b) := realPoles s ν t (aliasMomentum b q k)
  let N (k : Fin 4 → Fin b) := realNumerator s (tau b m) ν t (aliasMomentum b q k)
  have hτ : 0 ≤ tau b m := Finset.sum_nonneg fun _ _ => by positivity
  have hA (k) : 0 ≤ A k := realPoles_nonneg s hν.le ht _
  have hN (k) : 0 ≤ N k := realNumerator_nonneg s hτ hν.le ht _
  have hterm (k) : 0 ≤ aliasF b q k ^ 2 * N k * ∏ l ∈ Finset.univ.erase k, A l :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hN k)) (Finset.prod_nonneg fun _ _ => hA _)
  unfold realLinkDenom
  by_cases hn : t ≠ 0 ∨ q ≠ 0
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) (Finset.prod_pos fun k _ =>
        realPoles_at_alias_pos b s hν ht hq k (hn.imp_right Or.inl)))
      (Finset.sum_nonneg fun k _ => hterm k)
  · push Not at hn
    have hmain : 0 < aliasF b q 0 ^ 2 * N 0 * ∏ l ∈ Finset.univ.erase 0, A l := by
      have hF : aliasF b q 0 = 1 := by simp [hn.2, aliasF, aliasMomentum, aliasFactor]
      have hN₀ : 0 < N 0 := by
        have hmid : aliasMomentum b q 0 = 0 := (alias_zero_iff b hq 0).mpr ⟨hn.2, rfl⟩
        simpa only [N, hn.1, hmid] using realNumerator_origin_pos s hτ hν
      exact mul_pos (mul_pos (by simp [hF]) hN₀) (Finset.prod_pos fun l hl =>
        realPoles_at_alias_pos b s hν ht hq l (Or.inr (Or.inr (Finset.ne_of_mem_erase hl))))
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ => hA k))
      (hmain.trans_le (Finset.single_le_sum (f := fun k =>
        aliasF b q k ^ 2 * N k * ∏ l ∈ Finset.univ.erase k, A l)
        (fun k _ => hterm k) (Finset.mem_univ 0)))

private theorem embedReal_phase (q : Fin 4 → ℝ) (x : Site) :
    linkPhase (embedReal q) x = exp ((∑ j, q j * (x j : ℝ) : ℝ) * I) := by
  unfold linkPhase embedReal
  push_cast
  rfl

/-- The periodic holomorphic representative of the coarse-frequency link.
Its values on the real box agree with the defining Fourier multiplier
off the possible pole at zero mass and zero momentum. -/
public theorem referenceChain_regularizedLink (b : ℕ) [NeZero b] (hb : Odd b) (m : ℕ)
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) (x : Site) :
    ∃ (H N : (Fin 4 → ℂ) → ℂ), Differentiable ℂ H ∧ Differentiable ℂ N ∧
      (∀ q j, H (Function.update q j (q j + 2 * Real.pi)) = H q) ∧
      (∀ q j, N (Function.update q j (q j + 2 * Real.pi)) = N q) ∧
      (∀ q ∈ momentumBox, H (fun j => (q j : ℂ)) ≠ 0) ∧
      ∀ q ∈ momentumBox, q ≠ 0 →
        N (fun j => (q j : ℂ)) / H (fun j => (q j : ℂ)) =
          (b : ℂ)⁻¹ * ∑ k : Fin 4 → Fin b, (linkSymbol b m ν t q k : ℂ) *
            exp ((∑ j, aliasMomentum b q k j * (x j : ℝ) : ℝ) * I) := by
  refine ⟨clearedLinkDenom b m ν t, clearedLinkNumerator b m ν t x, clearedLinkDenom_diff _ _ _ _,
    clearedLinkNumerator_diff _ _ _ _ _, clearedLinkDenom_periodic b m ν t,
    clearedLinkNumerator_periodic b m ν t x, ?_, ?_⟩
  · intro q hq
    change clearedLinkDenom b m ν t (embedReal q) ≠ 0
    rw [clearedLinkDenom_real b hb]
    exact ofReal_ne_zero.mpr (realLinkDenom_pos b m hν ht hq).ne'
  intro q hq hq₀
  let A (k : Fin 4 → Fin b) := realPoles (b ^ m) ν t (aliasMomentum b q k)
  let F (k : Fin 4 → Fin b) := aliasF b q k
  let C (k : Fin 4 → Fin b) := refSymbol b m ν t (aliasMomentum b q k)
  let P := ∏ k, A k
  have ha (k : Fin 4 → Fin b) : 0 < A k :=
    realPoles_at_alias_pos b (b ^ m) hν ht hq k (Or.inr (Or.inl hq₀))
  have hp : P ≠ 0 := (Finset.prod_pos fun _ _ => ha _).ne'
  have hN (k) : realNumerator (b ^ m) (tau b m) ν t (aliasMomentum b q k) = A k * C k :=
    realNumerator_factor b m _ (ha k).ne'
  have hprod (k : Fin 4 → Fin b) : A k * (∏ l ∈ Finset.univ.erase k, A l) = P :=
    Finset.mul_prod_erase _ A (Finset.mem_univ _)
  have hc (k : Fin 4 → Fin b) : linkCoefficient b m ν t (embedReal q) k = ((F k * C k * P : ℝ) : ℂ) := by
    simp only [linkCoefficient, linkPoles, exceptProduct, chainFilter_alias_real b hb]
    simp only [chainAlias_real, numerator_real _ hb.pow, poles_real, hN, ofReal_mul, ← ofReal_prod]
    change (F k : ℂ) * ((A k : ℂ) * (C k : ℂ)) * ((∏ l ∈ Finset.univ.erase k, A l : ℝ) : ℂ) = _
    have hprod' := congrArg Complex.ofReal (hprod k)
    push_cast at hprod'
    rw [← hprod']
    push_cast
    ring
  have hd : realLinkDenom b m ν t q = P * linkDenom b m ν t q := by
    unfold realLinkDenom linkDenom
    change (b : ℝ) ^ 2 * P + (∑ k, F k ^ 2 * _ * ∏ l ∈ Finset.univ.erase k, A l) = _
    rw [mul_add, Finset.mul_sum, mul_comm P ((b : ℝ) ^ 2)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hN]
    calc
      _ = (A k * ∏ l ∈ Finset.univ.erase k, A l) * (F k ^ 2 * C k) := by ring
      _ = _ := by rw [hprod k]
  change clearedLinkNumerator b m ν t x (embedReal q) / clearedLinkDenom b m ν t (embedReal q) = _
  rw [clearedLinkDenom_real b hb, hd, clearedLinkNumerator]
  simp only [hc, chainAlias_real, embedReal_phase, ofReal_mul, div_eq_mul_inv, mul_inv, linkSymbol]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hp' : (P : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp
  -- Cancel the common product even when some symbols are read at their totalized value.
  field_simp [hp']
  simp [F, C, div_eq_mul_inv]

end Phi44.Proofs
