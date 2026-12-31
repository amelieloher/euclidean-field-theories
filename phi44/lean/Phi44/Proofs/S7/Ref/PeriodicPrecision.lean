module

public import Phi44.Proofs.S7.Ref.AliasReindex

/-!
# Periodic precision symbol and its cleared chart

Paper lines 667–669. The reciprocal is taken on the torus of alias classes;
the zero value at a pole agrees with the pole-cleared chart quotient.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs

private noncomputable def aliasContribution (s : ℕ) (ν t : ℂ) (q : Fin 4 → ℂ) (k : Site) : ℂ :=
  complexAliasSmoothing s q k * complexAliasWeight s q k ^ 2 / complexAliasDenominator s ν t q k

private noncomputable def residueAliasSum (s : ℕ) [NeZero s] (ν t : ℂ) (q : Fin 4 → ℂ) : ℂ :=
  ∑ a : TorusSite s, aliasContribution s ν t q (liftSite a)

/-- Periodic inverse-covariance symbol, with the removable zero when one
alias denominator vanishes. -/
public noncomputable def periodicRefPrecision (s : ℕ) [NeZero s]
    (τ ν t : ℂ) (q : Fin 4 → ℂ) : ℂ := by
  classical
  exact if ∃ a : TorusSite s, complexAliasDenominator s ν t q (liftSite a) = 0 then 0
    else (τ + residueAliasSum s ν t q)⁻¹

/-- Adding a real period in each coordinate leaves the precision unchanged. -/
public theorem periodicRefPrecision_translate (s : ℕ) [NeZero s]
    (τ ν t : ℂ) (q : Fin 4 → ℂ) (n : Site) :
    periodicRefPrecision s τ ν t (fun j => q j + (n j : ℂ) * (2 * Real.pi)) =
      periodicRefPrecision s τ ν t q := by
  classical
  let q' : Fin 4 → ℂ := fun j => q j + (n j : ℂ) * (2 * Real.pi)
  let e : TorusSite s ≃ TorusSite s := Equiv.addRight (fun j => (n j : ZMod s))
  have he (a : TorusSite s) (j : Fin 4) :
      (((liftSite a + n) j : ℤ) : ZMod s) = (liftSite (e a) j : ZMod s) := by
    simp only [Pi.add_apply, Int.cast_add, liftSite_cast_eq, e, Equiv.coe_addRight]
  have hS (a : TorusSite s) : aliasContribution s ν t q' (liftSite a) =
      aliasContribution s ν t q (liftSite (e a)) := by
    obtain ⟨hb, hf, hq⟩ := complexAlias_translate s q ν t n (liftSite a)
    obtain ⟨hb', hf', hq'⟩ := complexAlias_congr q ν t (he a)
    simp only [aliasContribution, q', hb, hf, hq, hb', hf', hq']
  have hQ (a : TorusSite s) : complexAliasDenominator s ν t q' (liftSite a) =
      complexAliasDenominator s ν t q (liftSite (e a)) :=
    (complexAlias_translate s q ν t n (liftSite a)).2.2.trans ((complexAlias_congr q ν t (he a)).2.2)
  have hzero : (∃ a : TorusSite s, complexAliasDenominator s ν t q' (liftSite a) = 0) ↔
      (∃ a : TorusSite s, complexAliasDenominator s ν t q (liftSite a) = 0) := by
    simp_rw [hQ]
    exact (e.surjective.exists (p := fun a => complexAliasDenominator s ν t q (liftSite a) = 0)).symm
  have hsum : residueAliasSum s ν t q' = residueAliasSum s ν t q := by
    unfold residueAliasSum
    simp_rw [hS]
    exact e.sum_comp (fun a => aliasContribution s ν t q (liftSite a))
  change periodicRefPrecision s τ ν t q' = _
  unfold periodicRefPrecision
  simp only [hzero, hsum]

/-- At every point where the noncentral denominators and the cleared
denominator are nonzero, the periodic symbol equals its local quotient. -/
public theorem periodicRefPrecision_eq_cleared {s : ℕ} [NeZero s] (hs : Odd s)
    (τ ν t : ℂ) (q : Fin 4 → ℂ)
    (hk : ∀ k ∈ (centredBlock s).erase 0, complexAliasDenominator s ν t q k ≠ 0)
    (hD : clearedReferenceDenom s τ ν t q ≠ 0) :
    periodicRefPrecision s τ ν t q =
      complexAliasDenominator s ν t q 0 / clearedReferenceDenom s τ ν t q := by
  classical
  let e := centeredAliasEquiv s hs
  have h0 : (0 : Site) ∈ centredBlock s := by
    apply Fintype.mem_piFinset.mpr
    intro j
    simp only [Pi.zero_apply, Finset.mem_filter, Finset.mem_Icc, neg_nonpos,
      Int.natCast_nonneg, abs_zero, mul_zero, true_and]
    exact_mod_cast NeZero.pos s
  have hcentral : liftSite (0 : TorusSite s) = 0 := by
    funext j
    simp [liftSite]
  by_cases hz : complexAliasDenominator s ν t q 0 = 0
  · have hh : ∃ a : TorusSite s, complexAliasDenominator s ν t q (liftSite a) = 0 :=
      ⟨0, hcentral.symm ▸ hz⟩
    rw [periodicRefPrecision, ite_eq_left hh, hz, zero_div]
  have he (k : {k : Site // k ∈ centredBlock s}) (j : Fin 4) :
      (liftSite (e k) j : ZMod s) = (k.val j : ZMod s) := by
    rw [liftSite_cast_eq]
    exact centeredAliasEquiv_apply hs k j
  have hnone : ¬∃ a : TorusSite s, complexAliasDenominator s ν t q (liftSite a) = 0 := by
    rintro ⟨a, ha⟩
    obtain ⟨k, rfl⟩ := e.surjective a
    rw [(complexAlias_congr q ν t (he k)).2.2] at ha
    by_cases h : k.val = 0
    · exact hz (h ▸ ha)
    · exact hk k.val (Finset.mem_erase.mpr ⟨h, k.property⟩) ha
  have hsum : residueAliasSum s ν t q =
      ∑ k ∈ centredBlock s, aliasContribution s ν t q k := by
    unfold residueAliasSum
    rw [← e.sum_comp]
    have hterm (k : {k : Site // k ∈ centredBlock s}) :
        aliasContribution s ν t q (liftSite (e k)) = aliasContribution s ν t q k.val := by
      obtain ⟨hb, hf, hq⟩ := complexAlias_congr q ν t (he k)
      simp only [aliasContribution, hb, hf, hq]
    simp_rw [hterm]
    exact Finset.sum_coe_sort _ _
  let Q := complexAliasDenominator s ν t q 0
  have hQ : Q ≠ 0 := hz
  have hclear : clearedReferenceDenom s τ ν t q = Q * (τ + residueAliasSum s ν t q) := by
    have hterm (k : Site) : complexAliasSmoothing s q k * complexAliasWeight s q k ^ 2 *
        complexAliasDenominator s ν t q 0 / complexAliasDenominator s ν t q k =
      Q * aliasContribution s ν t q k := by
      simp only [aliasContribution, div_eq_mul_inv, Q]
      ring
    have hs0 : Q * aliasContribution s ν t q 0 =
        complexAliasSmoothing s q 0 * complexAliasWeight s q 0 ^ 2 := by
      unfold aliasContribution
      change Q * (_ / Q) = _
      rw [← mul_div_assoc, mul_comm Q, mul_div_cancel_right₀ _ hQ]
    rw [hsum, ← Finset.sum_erase_add _ _ h0]
    unfold clearedReferenceDenom
    simp only [hterm, mul_add, Finset.mul_sum, hs0]
    change τ * Q + _ + _ = _
    ring
  have hS0 : τ + residueAliasSum s ν t q ≠ 0 := by
    intro he
    exact hD (by rw [hclear, he, mul_zero])
  rw [periodicRefPrecision, ite_eq_right hnone, hclear]
  change (τ + residueAliasSum s ν t q)⁻¹ = Q / (Q * (τ + residueAliasSum s ν t q))
  field_simp [hQ, hS0]

/-- Fine complex aliases restrict to the real smoothing factor, block
weight, and positive cleared dispersion. -/
public theorem complexAlias_ofReal {s : ℕ} [NeZero s] (hs : Odd s) (ν t : ℝ)
    (hν : 0 ≤ ν) (ht : 0 < t) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    let a : Site := fun i => ((k i : ℕ) : ℤ)
    let B : ℝ := 1 - omegaSymbol (aliasMomentum s q k) / 64
    0 < B ∧ 0 < aliasA s ν t q k ∧
      complexAliasSmoothing s (fun j => (q j : ℂ)) a = (B : ℂ) ∧
      complexAliasWeight s (fun j => (q j : ℂ)) a = (aliasF s q k : ℂ) ∧
      complexAliasDenominator s ν t (fun j => (q j : ℂ)) a =
        ((B * aliasA s ν t q k : ℝ) : ℂ) := by
  let B (k : Fin 4 → Fin s) := 1 - omegaSymbol (aliasMomentum s q k) / 64
  have hw (k : Fin 4 → Fin s) : 0 ≤ omegaSymbol (aliasMomentum s q k) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hB (k : Fin 4 → Fin s) : 0 < B k := by
    have hbd : omegaSymbol (aliasMomentum s q k) ≤ ∑ _ : Fin 4, (4 : ℝ) :=
      Finset.sum_le_sum fun j _ => by linarith only [Real.neg_one_le_cos (aliasMomentum s q k j)]
    norm_num at hbd
    dsimp only [B]
    linarith only [hbd]
  have hsa : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hBc (k : Fin 4 → Fin s) : complexAliasSmoothing s (fun j => (q j : ℂ)) (fun j => ((k j : ℕ) : ℤ)) = (B k : ℂ) := by
    have hm : (fun j => (q j + ((fun j => ((k j : ℕ) : ℤ)) j : ℝ) * (2 * Real.pi)) / s) =
        aliasMomentum s q k := by
      funext j
      rw [aliasMomentum, Int.cast_natCast, mul_comm (((k j : ℕ) : ℝ)) (2 * Real.pi)]
    simp only [complexAliasSmoothing,  complexScaledOmega_ofReal, hm, B, ofReal_sub, ofReal_div,
      ofReal_mul, ofReal_ofNat, ofReal_one, ofReal_natCast, ofReal_pow]
    have hs' : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    field_simp [hs']
  have hAc (k : Fin 4 → Fin s) :
      complexAliasDenominator s ν t (fun j => (q j : ℂ)) (fun j => ((k j : ℕ) : ℤ)) =
        ((B k * aliasA s ν t q k : ℝ) : ℂ) := by
    have hm : (fun j => (q j + ((fun j => ((k j : ℕ) : ℤ)) j : ℝ) * (2 * Real.pi)) / s) =
        aliasMomentum s q k := by
      funext j
      rw [aliasMomentum, Int.cast_natCast, mul_comm (((k j : ℕ) : ℝ)) (2 * Real.pi)]
    rw [complexAliasDenominator, show complexScaledOmega s (fun j => (q j : ℂ)) (fun j => ((k j : ℕ) : ℤ)) =
      (((s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) : ℝ) : ℂ) by
        rw [complexScaledOmega_ofReal, hm]]
    simp only [← ofReal_natCast, ← ofReal_pow, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_div,
      ← ofReal_sub, ← ofReal_add]
    apply congrArg Complex.ofReal
    change (ν - t / (64 * (s : ℝ) ^ 2)) * ((s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k)) + t =
      B k * aliasA s ν t q k
    unfold aliasA
    change _ = B k * (ν * (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) / B k + t)
    rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ (hB k).ne']
    dsimp only [B]
    field_simp [hsa]
    ring
  have hFc (k : Fin 4 → Fin s) : complexAliasWeight s (fun j => (q j : ℂ)) (fun j => ((k j : ℕ) : ℤ)) = (aliasF s q k : ℂ) := by
    simp only [complexAliasWeight, aliasF, ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hp : complexAliasMomentum s (fun j => (q j : ℂ)) (fun j => ((k j : ℕ) : ℤ)) j = (aliasMomentum s q k j : ℂ) := by
      simp only [complexAliasMomentum, aliasMomentum,  ofReal_div, ofReal_add,
        ofReal_mul, ofReal_ofNat, ofReal_natCast, Int.cast_natCast]
      congr 1
      ring
    rw [hp, complexAliasFactor_ofReal s hs]
  have hA (k : Fin 4 → Fin s) : 0 < aliasA s ν t q k := by
    change 0 < ν * (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) / B k + t
    exact add_pos_of_nonneg_of_pos (div_nonneg
      (mul_nonneg (mul_nonneg hν (sq_nonneg _)) (hw k)) (hB k).le) ht
  exact ⟨hB k, hA k, hBc k, hFc k, hAc k⟩

/-- On the real torus the periodic complex symbol agrees with the reciprocal
of the paper's alias sum (lines 600–601 and 667). -/
public theorem periodicRefPrecision_ofReal {s : ℕ} [NeZero s] (hs : Odd s)
    (τ ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (q : Fin 4 → ℝ) :
    periodicRefPrecision s τ ν t (fun j => (q j : ℂ)) =
      ((τ + ∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 / aliasA s ν t q k : ℝ)⁻¹ : ℝ) := by
  classical
  let e : (Fin 4 → Fin s) ≃ TorusSite s :=
    Equiv.piCongrRight fun _ => (ZMod.finEquiv s).toEquiv
  let q' : Fin 4 → ℂ := fun j => (q j : ℂ)
  have he (k : Fin 4 → Fin s) (j : Fin 4) : liftSite (e k) j = ((k j : ℕ) : ℤ) := by
    have hh (n : ℕ) [NeZero n] (a : Fin n) : ((ZMod.finEquiv n) a).val = a.val := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rfl
    change (((ZMod.finEquiv s) (k j)).val : ℤ) = _
    rw [hh]
  let B (k : Fin 4 → Fin s) := 1 - omegaSymbol (aliasMomentum s q k) / 64
  have ha (k : Fin 4 → Fin s) :
      0 < B k ∧ 0 < aliasA s ν t q k ∧
        complexAliasSmoothing s q' (liftSite (e k)) = (B k : ℂ) ∧
        complexAliasWeight s q' (liftSite (e k)) = (aliasF s q k : ℂ) ∧
        complexAliasDenominator s ν t q' (liftSite (e k)) =
          ((B k * aliasA s ν t q k : ℝ) : ℂ) := by
    have hh : liftSite (e k) = fun j => ((k j : ℕ) : ℤ) := funext (he k)
    rw [hh]
    exact complexAlias_ofReal hs ν t hν ht q k
  have hnone : ¬∃ a : TorusSite s, complexAliasDenominator s ν t q' (liftSite a) = 0 := by
    rintro ⟨a, haz⟩
    obtain ⟨k, rfl⟩ := e.surjective a
    rw [(ha k).2.2.2.2] at haz
    exact ofReal_ne_zero.mpr (mul_pos (ha k).1 (ha k).2.1).ne' haz
  change periodicRefPrecision s τ ν t q' = _
  rw [periodicRefPrecision, ite_eq_right hnone]
  simp only [ofReal_inv, ofReal_add, ofReal_sum]
  congr 2
  unfold residueAliasSum
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [aliasContribution, (ha k).2.2.1, (ha k).2.2.2.1, (ha k).2.2.2.2, ofReal_mul, ofReal_div, ofReal_pow]
  rw [mul_div_mul_left _ _ (ofReal_ne_zero.mpr (ha k).1.ne')]

end Phi44.Proofs
