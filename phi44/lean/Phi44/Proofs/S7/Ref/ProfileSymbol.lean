module

public import Phi44.Proofs.S7.Ref.PeriodicPrecision
public import Phi44.Proofs.S7.Ref.ProfileMajorant

/-!
# Periodic symbols for the reference profiles

We sum over fine-frequency classes modulo the block side, keeping the
offset from a coarse site fixed. The removable term at a zero alias
denominator is chosen by the local cancellation in paper line 671.
-/

open Complex
open scoped BigOperators

namespace Phi44.Proofs

private theorem exp_momentum_congr {s : ℕ} [NeZero s] (q : Fin 4 → ℂ) {k l : Site}
    (h : ∀ i, (k i : ZMod s) = (l i : ZMod s)) (d : ℤ) (i : Fin 4) :
    exp (complexAliasMomentum s q k i * (d : ℂ) * I) =
      exp (complexAliasMomentum s q l i * (d : ℂ) * I) := by
  obtain ⟨n, hn⟩ := complexAliasMomentum_congr_period q h i
  rw [hn, show (complexAliasMomentum s q k i + (n : ℂ) * (2 * Real.pi)) * (d : ℂ) * I =
    complexAliasMomentum s q k i * (d : ℂ) * I + ((n * d : ℤ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring, exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem profileOffsetPhase_congr {s : ℕ} [NeZero s] (q : Fin 4 → ℂ) {k l : Site}
    (h : ∀ i, (k i : ZMod s) = (l i : ZMod s)) (d : Site) :
    profileOffsetPhase s q k d = profileOffsetPhase s q l d := by
  simp only [profileOffsetPhase, Finset.sum_mul, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => exp_momentum_congr q h (d i) i

private theorem profileOffsetDifference_congr {s : ℕ} [NeZero s] (q : Fin 4 → ℂ) {k l : Site}
    (h : ∀ i, (k i : ZMod s) = (l i : ZMod s)) (j : Option (Fin 4)) :
    profileOffsetDifference s q k j = profileOffsetDifference s q l j := by
  cases j with
  | none => rfl
  | some i =>
    have he := exp_momentum_congr q h 1 i
    simp only [Int.cast_one, mul_one] at he
    simp only [profileOffsetDifference, he]

private noncomputable def profileAliasRatio (s : ℕ) [NeZero s] (τ ν t : ℂ)
    (q : Fin 4 → ℂ) (k : Site) : ℂ := by
  classical
  exact if complexAliasDenominator s ν t q k = 0 then (complexAliasWeight s q k)⁻¹ else
    complexAliasSmoothing s q k * complexAliasWeight s q k * periodicRefPrecision s τ ν t q /
      complexAliasDenominator s ν t q k

private noncomputable def profileAliasTerm (s : ℕ) [NeZero s] (τ ν t : ℂ)
    (q : Fin 4 → ℂ) (d : Site) (j : Option (Fin 4)) (k : Site) : ℂ :=
  profileAliasRatio s τ ν t q k * profileOffsetPhase s q k d * profileOffsetDifference s q k j

/-- The periodic momentum symbol for a fixed offset, with an optional scaled
fine difference in coordinate `j`. -/
public noncomputable def periodicRefProfile (s : ℕ) [NeZero s] (τ ν t : ℂ)
    (q : Fin 4 → ℂ) (d : Site) (j : Option (Fin 4)) : ℂ :=
  ∑ a : TorusSite s, profileAliasTerm s τ ν t q d j (liftSite a)

private theorem profileAliasTerm_congr (s : ℕ) [NeZero s] (τ ν t : ℂ) (q : Fin 4 → ℂ)
    (d : Site) (j : Option (Fin 4)) {k l : Site}
    (h : ∀ i, (k i : ZMod s) = (l i : ZMod s)) :
    profileAliasTerm s τ ν t q d j k = profileAliasTerm s τ ν t q d j l := by
  obtain ⟨hb, hf, hq⟩ := complexAlias_congr q ν t h
  simp only [profileAliasTerm, profileAliasRatio, hb, hf, hq, profileOffsetPhase_congr q h,
    profileOffsetDifference_congr q h]

/-- The profile symbol has period `2π` in each coarse coordinate. -/
public theorem periodicRefProfile_translate (s : ℕ) [NeZero s] (τ ν t : ℂ)
    (q : Fin 4 → ℂ) (d : Site) (j : Option (Fin 4)) (n : Site) :
    periodicRefProfile s τ ν t (fun i => q i + (n i : ℂ) * (2 * Real.pi)) d j =
      periodicRefProfile s τ ν t q d j := by
  classical
  let e : TorusSite s ≃ TorusSite s := Equiv.addRight (fun i => (n i : ZMod s))
  let q' : Fin 4 → ℂ := fun i => q i + (n i : ℂ) * (2 * Real.pi)
  have he (a : TorusSite s) (i : Fin 4) :
      (((liftSite a + n) i : ℤ) : ZMod s) = (liftSite (e a) i : ZMod s) := by
    simp only [Pi.add_apply, Int.cast_add, liftSite_cast_eq, e, Equiv.coe_addRight]
  have hterm (a : TorusSite s) : profileAliasTerm s τ ν t q' d j (liftSite a) =
      profileAliasTerm s τ ν t q d j (liftSite (e a)) := by
    obtain ⟨hb, hf, hq⟩ := complexAlias_translate s q ν t n (liftSite a)
    have hm := complexAliasMomentum_translate s q n (liftSite a)
    have h : profileAliasTerm s τ ν t q' d j (liftSite a) =
        profileAliasTerm s τ ν t q d j (liftSite a + n) := by
      simp only [profileAliasTerm, profileAliasRatio, q', hb, hf, hq, periodicRefPrecision_translate,
        profileOffsetPhase, hm]
      cases j <;> simp only [profileOffsetDifference, hm]
    exact h.trans (profileAliasTerm_congr s τ ν t q d j (he a))
  change ∑ a : TorusSite s, profileAliasTerm s τ ν t q' d j (liftSite a) = _
  simp_rw [hterm]
  exact e.sum_comp (fun a => profileAliasTerm s τ ν t q d j (liftSite a))

/-- The local numerator of the profile ratio before dividing by the common
cleared denominator. -/
@[expose] public noncomputable def clearedProfileNumerator (s : ℕ) (ν t : ℂ)
    (q : Fin 4 → ℂ) (k : Site) : ℂ := by
  classical
  exact complexAliasSmoothing s q k * complexAliasWeight s q k *
    (if k = 0 then 1 else complexAliasDenominator s ν t q 0 / complexAliasDenominator s ν t q k)

/-- The periodic profile on a centered chart, after canceling the central
pole. This formula applies even at a zero central alias denominator. -/
public theorem periodicRefProfile_eq_cleared {s : ℕ} [NeZero s] (hs : Odd s)
    (τ ν t : ℂ) (q : Fin 4 → ℂ) (d : Site) (j : Option (Fin 4))
    (hk : ∀ k ∈ (centredBlock s).erase 0, complexAliasDenominator s ν t q k ≠ 0)
    (hD : clearedReferenceDenom s τ ν t q ≠ 0) :
    periodicRefProfile s τ ν t q d j =
      ∑ k ∈ centredBlock s, clearedProfileNumerator s ν t q k /
        clearedReferenceDenom s τ ν t q * profileOffsetPhase s q k d *
          profileOffsetDifference s q k j := by
  classical
  let e := centeredAliasEquiv s hs
  let f (k : Site) := clearedProfileNumerator s ν t q k / clearedReferenceDenom s τ ν t q *
    profileOffsetPhase s q k d * profileOffsetDifference s q k j
  change (∑ a : TorusSite s, profileAliasTerm s τ ν t q d j (liftSite a)) = ∑ k ∈ centredBlock s, f k
  rw [← e.sum_comp]
  refine Eq.trans ?_ (Finset.sum_coe_sort (centredBlock s) f)
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨k, hk'⟩ := k
  have he (i : Fin 4) : (liftSite (e ⟨k, hk'⟩) i : ZMod s) = (k i : ZMod s) :=
    (liftSite_cast_eq _ _).trans (centeredAliasEquiv_apply hs ⟨k, hk'⟩ i)
  rw [profileAliasTerm_congr s τ ν t q d j he]
  unfold profileAliasTerm f
  apply congrArg (fun z : ℂ => z * profileOffsetPhase s q k d * profileOffsetDifference s q k j)
  rw [profileAliasRatio, periodicRefPrecision_eq_cleared hs τ ν t q hk hD]
  by_cases h0 : k = 0
  · subst k
    rw [clearedProfileNumerator, ite_eq_left rfl, mul_one]
    by_cases hz : complexAliasDenominator s ν t q 0 = 0
    · rw [ite_eq_left hz]
      have hclear : clearedReferenceDenom s τ ν t q =
          complexAliasSmoothing s q 0 * complexAliasWeight s q 0 ^ 2 := by
        simp [clearedReferenceDenom, hz]
      rw [hclear] at hD ⊢
      have hb : complexAliasSmoothing s q 0 ≠ 0 := left_ne_zero_of_mul hD
      have hf : complexAliasWeight s q 0 ≠ 0 := fun h => hD (by rw [h, zero_pow (by decide), mul_zero])
      field_simp [hb, hf]
    · rw [ite_eq_right hz]
      field_simp [hz, hD]
  · have hq := hk k (Finset.mem_erase.mpr ⟨h0, hk'⟩)
    rw [clearedProfileNumerator, ite_eq_right h0, ite_eq_right hq]
    ring

/-- On real momenta with positive mass, the folded profile reduces to
the alias symbol of paper line 660 with the fixed offset and difference. -/
public theorem periodicRefProfile_ofReal {s : ℕ} [NeZero s] (hs : Odd s)
    (τ ν t : ℝ) (hν : 0 ≤ ν) (ht : 0 < t) (q : Fin 4 → ℝ) (d : Site) (i : Option (Fin 4)) :
    let P : ℝ := (τ + ∑ k : Fin 4 → Fin s, aliasF s q k ^ 2 / aliasA s ν t q k)⁻¹
    periodicRefProfile s τ ν t (fun j => (q j : ℂ)) d i =
      ∑ k : Fin 4 → Fin s, ((aliasF s q k / aliasA s ν t q k * P : ℝ) : ℂ) *
        profileOffsetPhase s (fun j => (q j : ℂ)) (fun j => ((k j : ℕ) : ℤ)) d *
        profileOffsetDifference s (fun j => (q j : ℂ)) (fun j => ((k j : ℕ) : ℤ)) i := by
  intro P
  let e : (Fin 4 → Fin s) ≃ TorusSite s := Equiv.piCongrRight fun _ => (ZMod.finEquiv s).toEquiv
  unfold periodicRefProfile
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hval (a : Fin s) : ((ZMod.finEquiv s) a).val = a.val := by
    cases s with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  have he : liftSite (e k) = fun j => ((k j : ℕ) : ℤ) := by
    funext j
    change (((ZMod.finEquiv s) (k j)).val : ℤ) = _
    rw [hval]
  rw [he]
  obtain ⟨hb, ha, hB, hF, hQ⟩ := complexAlias_ofReal hs ν t hν ht q k
  let B : ℝ := 1 - omegaSymbol (aliasMomentum s q k) / 64
  have hn : (((B * aliasA s ν t q k : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (mul_pos hb ha).ne'
  unfold profileAliasTerm profileAliasRatio
  rw [hB, hF, hQ, ite_eq_right hn, periodicRefPrecision_ofReal hs τ ν t hν ht]
  apply congrArg (fun z : ℂ => z * profileOffsetPhase s (fun j => (q j : ℂ))
    (fun j => ((k j : ℕ) : ℤ)) d * profileOffsetDifference s (fun j => (q j : ℂ))
      (fun j => ((k j : ℕ) : ℤ)) i)
  change (B : ℂ) * (aliasF s q k : ℂ) * (P : ℂ) /
    ((B * aliasA s ν t q k : ℝ) : ℂ) = ((aliasF s q k / aliasA s ν t q k * P : ℝ) : ℂ)
  simp only [ofReal_mul, ofReal_div]
  have hb' : (B : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have ha' : (aliasA s ν t q k : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  field_simp [hb', ha']


end Phi44.Proofs
