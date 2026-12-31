module

public import Phi44.Proofs.S7.Capacity.AliasQuotient
public import Phi44.Proofs.S7.Capacity.ExtensionStrip
public import Phi44.Proofs.S7.Capacity.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic extension symbol

Paper lines 1058–1064. Represent the aliases by their residue classes.
The polynomial quotient permits permutation of the whole family,
even when the alias singled out by a local chart has eigenvalue zero.
-/

open Complex Finset
open scoped BigOperators

namespace Phi44.Proofs

/-- Translation of momentum by coordinatewise integer multiples of the period. -/
@[expose] public noncomputable def capacityMomentumShift (p : Fin 4 → ℂ) (n : Site) :
    Fin 4 → ℂ := fun j => p j + (n j : ℂ) * (2 * Real.pi)

/-- An integer offset plane wave on the complex fine momentum. -/
@[expose] public noncomputable def capacityFineWave (v : Site) (p : Fin 4 → ℂ) : ℂ :=
  exp (I * ∑ j, p j * (v j : ℤ))

private theorem capacity_exp_period (p : Fin 4 → ℂ) (v n : Site) :
    capacityFineWave v (capacityMomentumShift p n) = capacityFineWave v p := by
  have he : I * (∑ j, capacityMomentumShift p n j * (v j : ℤ)) =
      I * (∑ j, p j * (v j : ℤ)) + ((∑ j, n j * v j : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [capacityMomentumShift, add_mul, sum_add_distrib, mul_add, Int.cast_sum, Int.cast_mul]
    rw [add_right_inj, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp only [capacityFineWave, he, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Every integer fine offset yields a periodic plane wave. -/
public theorem capacityFineWave_translate (v : Site) (p : Fin 4 → ℂ) (n : Site) :
    capacityFineWave v (capacityMomentumShift p n) = capacityFineWave v p :=
  capacity_exp_period p v n

private theorem capacity_perturbation_translate {N : ℕ} [NeZero N]
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (p : Fin 4 → ℂ) (n : Site) :
    capacityPerturbationSymbol F (capacityMomentumShift p n) = capacityPerturbationSymbol F p := by
  have h (z : TorusSite N) (q : Fin 4 → ℂ) :
      capacityShortWave q z = capacityFineWave (fun j => (z j).valMinAbs) q := by
    unfold capacityShortWave capacityFineWave
    rw [mul_comm]
  simp only [capacityPerturbationSymbol, h, capacityFineWave_translate]

/-- The extension multiplier with the fine plane wave replaced by a test
of fine momentum. The first and second differences use products of
phase increments as their tests. -/
@[expose] public noncomputable def capacityExtensionSymbol {N : ℕ} [NeZero N]
    (b s : ℕ) [NeZero b] [NeZero s] (τ ν t : ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (g : (Fin 4 → ℂ) → ℂ) (q : Fin 4 → ℂ) : ℂ :=
  capacityAliasQuotient (fun a : TorusSite b => capacityScaledAlias b s τ ν t F q (liftSite a))
    (fun a => complexAliasWeight b q (liftSite a))
    (fun a => g (complexAliasMomentum b q (liftSite a)))

private theorem capacity_momentum_translate (b : ℕ) (q : Fin 4 → ℂ) (k n : Site) :
    complexAliasMomentum b (capacityMomentumShift q n) k =
      complexAliasMomentum b q (k + n) := by
  funext j
  simp only [complexAliasMomentum, capacityMomentumShift, Pi.add_apply, Int.cast_add]
  congr 1
  ring

private theorem capacity_momentum_congr {b : ℕ} [NeZero b] (q : Fin 4 → ℂ)
    {k l : Site} (h : ∀ j, (k j : ZMod b) = (l j : ZMod b)) :
    ∃ n : Site, complexAliasMomentum b q l = capacityMomentumShift (complexAliasMomentum b q k) n := by
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have he (j : Fin 4) : ∃ n : ℤ, l j = k j + (b : ℤ) * n := by
    obtain ⟨n, hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ b).mp (h j)
    exact ⟨n, by linarith only [hn]⟩
  choose n hn using he
  refine ⟨n, ?_⟩
  funext j
  simp only [complexAliasMomentum, capacityMomentumShift, hn]
  push_cast
  field_simp
  ring

private theorem capacity_scaled_alias_congr {b s N : ℕ} [NeZero b] [NeZero s] [NeZero N]
    (τ ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ) (q : Fin 4 → ℂ)
    {k l : Site} (h : ∀ j, (k j : ZMod b) = (l j : ZMod b)) :
    capacityScaledAlias b s τ ν t F q k = capacityScaledAlias b s τ ν t F q l := by
  obtain ⟨n, hn⟩ := capacity_momentum_congr q h
  have hp := periodicRefPrecision_translate s τ ν t (complexAliasMomentum b q k) n
  change periodicRefPrecision s τ ν t (capacityMomentumShift (complexAliasMomentum b q k) n) =
    periodicRefPrecision s τ ν t (complexAliasMomentum b q k) at hp
  simp only [capacityScaledAlias, hn, hp, capacity_perturbation_translate]

private theorem capacity_alias_test_congr {b : ℕ} [NeZero b] (q : Fin 4 → ℂ)
    (g : (Fin 4 → ℂ) → ℂ)
    (hg : ∀ p n, g (capacityMomentumShift p n) = g p)
    {k l : Site} (h : ∀ j, (k j : ZMod b) = (l j : ZMod b)) :
    g (complexAliasMomentum b q k) = g (complexAliasMomentum b q l) := by
  obtain ⟨n, hn⟩ := capacity_momentum_congr q h
  rw [hn, hg]

/-- The multiplier is periodic in the coarse momentum, by shifting the
fine alias labels and reducing them modulo the block side. -/
public theorem capacityExtensionSymbol_translate {b s N : ℕ} [NeZero b] [NeZero s] [NeZero N]
    (τ ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ) (g : (Fin 4 → ℂ) → ℂ)
    (hg : ∀ p n, g (capacityMomentumShift p n) = g p) (q : Fin 4 → ℂ) (n : Site) :
    capacityExtensionSymbol b s τ ν t F g (capacityMomentumShift q n) =
      capacityExtensionSymbol b s τ ν t F g q := by
  let e : TorusSite b ≃ TorusSite b := Equiv.addRight (fun j => (n j : ZMod b))
  have he (a : TorusSite b) (j : Fin 4) :
      ((liftSite a + n) j : ZMod b) = (liftSite (e a) j : ZMod b) := by
    simp only [Pi.add_apply, Int.cast_add, liftSite_cast_eq, e, Equiv.coe_addRight]
  have hL (a : TorusSite b) :
      capacityScaledAlias b s τ ν t F (capacityMomentumShift q n) (liftSite a) =
        capacityScaledAlias b s τ ν t F q (liftSite (e a)) := by
    have hh := capacity_scaled_alias_congr (b := b) (s := s) τ ν t F q (he a)
    simpa only [capacityScaledAlias, capacity_momentum_translate] using hh
  have hf (a : TorusSite b) :
      complexAliasWeight b (capacityMomentumShift q n) (liftSite a) =
        complexAliasWeight b q (liftSite (e a)) :=
    (complexAlias_translate b q 0 0 n (liftSite a)).2.1.trans
      (complexAlias_congr q 0 0 (he a)).2.1
  have hu (a : TorusSite b) :
      g (complexAliasMomentum b (capacityMomentumShift q n) (liftSite a)) =
        g (complexAliasMomentum b q (liftSite (e a))) :=
    (congrArg g (capacity_momentum_translate b q (liftSite a) n)).trans
      (capacity_alias_test_congr q g hg (he a))
  unfold capacityExtensionSymbol
  simp only [hL, hf, hu]
  exact capacityAliasQuotient_equiv e
    (fun a => capacityScaledAlias b s τ ν t F q (liftSite a))
    (fun a => complexAliasWeight b q (liftSite a))
    (fun a => g (complexAliasMomentum b q (liftSite a)))

/-- Formula (998) with signed aliases on the centered chart. -/
public theorem capacityExtensionSymbol_eq_centered {b s N : ℕ} [NeZero b] [NeZero s] [NeZero N]
    (hb : Odd b) (τ ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (g : (Fin 4 → ℂ) → ℂ) (hg : ∀ p n, g (capacityMomentumShift p n) = g p)
    (q : Fin 4 → ℂ) (hL : ∀ k ∈ (centredBlock b).erase 0, capacityScaledAlias b s τ ν t F q k ≠ 0) :
    let L := capacityScaledAlias b s τ ν t F q
    let f := complexAliasWeight b q
    let u := fun k => g (complexAliasMomentum b q k)
    capacityExtensionSymbol b s τ ν t F g q =
      (u 0 * f 0 + L 0 * ∑ k ∈ (centredBlock b).erase 0, u k * f k / L k) /
        capacityExtensionDenominator ((centredBlock b).erase 0) 0 f L := by
  classical
  intro L f u
  let e := centeredAliasEquiv b hb
  have he (k : {k : Site // k ∈ centredBlock b}) (j : Fin 4) :
      (liftSite (e k) j : ZMod b) = (k.val j : ZMod b) := by
    rw [liftSite_cast_eq]
    exact centeredAliasEquiv_apply hb k j
  have hL' (k : {k : Site // k ∈ centredBlock b}) :
      capacityScaledAlias b s τ ν t F q (liftSite (e k)) = L k :=
    capacity_scaled_alias_congr (b := b) (s := s) τ ν t F q (he k)
  have hf (k : {k : Site // k ∈ centredBlock b}) :
      complexAliasWeight b q (liftSite (e k)) = f k :=
    (complexAlias_congr q 0 0 (he k)).2.1
  have hu (k : {k : Site // k ∈ centredBlock b}) :
      g (complexAliasMomentum b q (liftSite (e k))) = u k :=
    capacity_alias_test_congr q g hg (he k)
  have h0 : (0 : Site) ∈ centredBlock b := by
    apply Fintype.mem_piFinset.mpr
    intro j
    simp only [Pi.zero_apply, Finset.mem_filter, Finset.mem_Icc, neg_nonpos,
      Int.natCast_nonneg, abs_zero, mul_zero, true_and]
    exact_mod_cast NeZero.pos b
  let k₀ : {k : Site // k ∈ centredBlock b} := ⟨0, h0⟩
  have hnon (k : {k : Site // k ∈ centredBlock b}) (hk : k ≠ k₀) : L k ≠ 0 :=
    hL k (mem_erase.mpr ⟨fun h => hk (Subtype.ext h), k.property⟩)
  have hsum (a : Site → ℂ) :
      ∑ k ∈ (univ.erase k₀), a k.val = ∑ k ∈ (centredBlock b).erase 0, a k := by
    rw [← sum_attach ((centredBlock b).erase 0)]
    let E : {k : {k : Site // k ∈ centredBlock b} // k ∈ univ.erase k₀} ≃
        {k : Site // k ∈ (centredBlock b).erase 0} :=
      { toFun := fun k => ⟨k.val.val, mem_erase.mpr
          ⟨fun h => (ne_of_mem_erase k.property) (Subtype.ext h), k.val.property⟩⟩
        invFun := fun k => ⟨⟨k.val, mem_of_mem_erase k.property⟩, mem_erase.mpr
          ⟨fun h => (ne_of_mem_erase k.property) (congrArg Subtype.val h), mem_univ _⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← sum_attach (univ.erase k₀)]
    change (∑ k : {k : {k : Site // k ∈ centredBlock b} // k ∈ univ.erase k₀}, a k.val.val) =
      ∑ k : {k : Site // k ∈ (centredBlock b).erase 0}, a k.val
    exact E.sum_comp (fun k => a k.val)
  unfold capacityExtensionSymbol
  rw [← capacityAliasQuotient_equiv e]
  rw [show (fun a => capacityScaledAlias b s τ ν t F q (liftSite a)) ∘ e = (fun k => L k.val) from funext hL',
    show (fun a => complexAliasWeight b q (liftSite a)) ∘ e = (fun k => f k.val) from funext hf,
    show (fun a => g (complexAliasMomentum b q (liftSite a))) ∘ e = (fun k => u k.val) from funext hu,
    capacityAliasQuotient_eq_cleared k₀ _ _ _ hnon]
  unfold capacityExtensionDenominator
  rw [hsum (fun k => u k * f k / L k), hsum (fun k => f k ^ 2 / L k)]

end Phi44.Proofs
