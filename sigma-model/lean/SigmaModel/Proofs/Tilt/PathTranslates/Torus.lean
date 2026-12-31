module

public import SigmaModel.Defs.Compact.Grid
public import Mathlib.Data.ZMod.Basic

/-!
# Torus facts for `TiltPathTranslates` (P2:L5565–5573, L5703–5711)

The additive map `u ↦ c u` from `ZMod m` to `ZMod (c m)`, which translates the sites of a fine
level by a site of the terminal grid; and the absence of periods of a small non-empty patch on a
large torus.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.TiltPathTranslates

/-- The additive map `u ↦ c u` from `ZMod m` to `ZMod R` when `R = c m`. -/
def scaleHom (m c R : ℕ) (h : R = c * m) : ZMod m →+ ZMod R :=
  ZMod.lift m ⟨(Int.castAddHom (ZMod R)).comp (AddMonoidHom.mulLeft (c : ℤ)), by
    change (((c : ℤ) * (m : ℤ) : ℤ) : ZMod R) = 0
    rw [← Nat.cast_mul, Int.cast_natCast, ← h, ZMod.natCast_self]⟩

theorem scaleHom_apply {m c R : ℕ} [NeZero m] (h : R = c * m) (u : ZMod m) :
    scaleHom m c R h u = ((c * u.val : ℕ) : ZMod R) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val u, ← Int.cast_natCast (R := ZMod m) u.val]
  unfold scaleHom
  rw [ZMod.lift_coe]
  change (((c : ℤ) * (u.val : ℤ) : ℤ) : ZMod R) = _
  rw [← Nat.cast_mul, Int.cast_natCast]

theorem val_scaleHom {m c R : ℕ} [NeZero m] (h : R = c * m) (hc : 0 < c) (u : ZMod m) :
    (scaleHom m c R h u).val = c * u.val := by
  rw [scaleHom_apply, ZMod.val_natCast_of_lt]
  rw [h]
  exact Nat.mul_lt_mul_of_pos_left u.val_lt hc

theorem scaleHom_injective {m c R : ℕ} [NeZero m] (h : R = c * m) (hc : 0 < c) :
    Function.Injective (scaleHom m c R h) := by
  intro u v huv
  have := congrArg ZMod.val huv
  rw [val_scaleHom h hc, val_scaleHom h hc] at this
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hc this)

/-- An element of `ZMod R` all of whose multiples are within `2 r` of zero vanishes, if
`6 r < R`. -/
theorem zmod_eq_zero_of_forall_nsmul {R r : ℕ} (hR : 6 * r < R) (t : ZMod R)
    (h : ∀ k : ℕ, ∃ δ : ℤ, δ.natAbs ≤ 2 * r ∧ k • t = (δ : ZMod R)) : t = 0 := by
  choose δ hδ ht using h
  have small : ∀ z : ℤ, (z : ZMod R) = 0 → z.natAbs < R → z = 0 := fun z hz hlt =>
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd z R).mp hz)
      (by simpa using hlt)
  have hmul : ∀ k : ℕ, δ k = k * δ 1 := by
    intro k
    induction k with
    | zero =>
      have h0 : (δ 0 : ZMod R) = 0 := by rw [← ht 0, zero_smul]
      have := small _ h0 (by have := hδ 0; omega)
      simpa using this
    | succ k ih =>
      have hz : ((δ k + δ 1 - δ (k + 1) : ℤ) : ZMod R) = 0 := by
        rw [Int.cast_sub, Int.cast_add, ← ht, ← ht, ← ht, add_smul, sub_self]
      have := small _ hz (by have := hδ k; have := hδ 1; have := hδ (k + 1); omega)
      rw [Nat.cast_succ, add_mul, one_mul, ← ih]
      omega
  have h1 : δ 1 = 0 := by
    by_contra hne
    have hbig := hδ (2 * r + 1)
    rw [hmul, Int.natAbs_mul, Int.natAbs_natCast] at hbig
    have : 2 * r + 1 ≤ (2 * r + 1) * (δ 1).natAbs :=
      Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hne)
    omega
  have := ht 1
  rwa [one_smul, h1, Int.cast_zero] at this

/-- A non-empty set in a square of radius `r` of a torus of side larger than `6 r` has no
period. -/
theorem eq_zero_of_add_mem_of_subset_ball {R r : ℕ} (hR : 6 * r < R) (c b : Site R R)
    (A : Finset (Site R R)) (hA : A.Nonempty) (hsub : A ⊆ ball c r)
    (hb : ∀ p ∈ A, p + b ∈ A) : b = 0 := by
  obtain ⟨p, hp⟩ := hA
  have hmem : ∀ k : ℕ, p + k • b ∈ A := by
    intro k
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      exact hb _ ih
  have coords : ∀ q ∈ A, ∃ i j : ℕ, i ≤ 2 * r ∧ j ≤ 2 * r ∧
      q = c - ((r : ZMod R), (r : ZMod R)) + ((i : ZMod R), (j : ZMod R)) := by
    intro q hq
    have h := hsub hq
    unfold ball SigmaModel.square at h
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    exact ⟨i, j, by omega, by omega, rfl⟩
  obtain ⟨i₀, j₀, hi₀, hj₀, h₀⟩ := coords p hp
  have key : ∀ k : ℕ, ∃ i j : ℕ, i ≤ 2 * r ∧ j ≤ 2 * r ∧
      k • b = ((((i : ℤ) - i₀ : ℤ) : ZMod R), (((j : ℤ) - j₀ : ℤ) : ZMod R)) := by
    intro k
    obtain ⟨i, j, hi, hj, h⟩ := coords _ (hmem k)
    refine ⟨i, j, hi, hj, ?_⟩
    have e : k • b = ((i : ZMod R), (j : ZMod R)) - ((i₀ : ZMod R), (j₀ : ZMod R)) := by
      rw [eq_sub_iff_add_eq]
      refine add_left_cancel (a := c - ((r : ZMod R), (r : ZMod R))) ?_
      rw [← h, add_comm (k • b), ← add_assoc, ← h₀]
    rw [e]
    push_cast
    rfl
  refine Prod.ext (zmod_eq_zero_of_forall_nsmul hR _ fun k => ?_)
    (zmod_eq_zero_of_forall_nsmul hR _ fun k => ?_)
  · obtain ⟨i, j, hi, hj, h⟩ := key k
    exact ⟨(i : ℤ) - i₀, by omega, congrArg Prod.fst h⟩
  · obtain ⟨i, j, hi, hj, h⟩ := key k
    exact ⟨(j : ℤ) - j₀, by omega, congrArg Prod.snd h⟩

end SigmaModel.TiltPathTranslates
