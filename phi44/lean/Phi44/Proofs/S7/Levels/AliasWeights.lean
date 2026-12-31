module

public import Phi44.Proofs.S7.Levels.AliasIndex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Summable weights for the real alias comparison

The product of one-dimensional bounds in paper lines 665 and 671 suffices
for the real-axis argument. A quarter power in each coordinate yields
a summable weight at the cost of one power of the largest alias coordinate.
-/

public section

open Finset

namespace Phi44.Proofs

@[expose] noncomputable def levelsAliasWeight (k : Site) : ℝ :=
  ∏ i, (max 1 |(k i : ℝ)|)⁻¹

@[expose] noncomputable def levelsAliasMajorant (k : Site) : ℝ :=
  ∏ i, (max 1 |(k i : ℝ)|) ^ (-(5 / 4) : ℝ)

@[expose] noncomputable def levelsAliasRadius (k : Site) : ℝ :=
  max 1 (↑(Finset.univ.sup fun i => (k i).natAbs) : ℝ)

private theorem levels_summable_lattice_product {f : ℤ → ℝ} (hf₀ : ∀ i, 0 ≤ f i) (hf : Summable f) :
    Summable fun k : Site => ∏ i, f (k i) := by
  let C := ∑' k : ℤ, f k
  apply summable_of_sum_le (c := C ^ 4) (fun _ => prod_nonneg fun _ _ => hf₀ _)
  intro S
  classical
  let T := fun i : Fin 4 => S.image (fun z => z i)
  have he : S ⊆ Fintype.piFinset T := by
    intro z hz
    rw [Fintype.mem_piFinset]
    exact fun i => mem_image.mpr ⟨z, hz, rfl⟩
  calc
    _ ≤ ∑ z ∈ Fintype.piFinset T, ∏ i, f (z i) :=
      sum_le_sum_of_subset_of_nonneg he (fun z _ _ => prod_nonneg fun i _ => hf₀ (z i))
    _ = ∏ i, ∑ k ∈ T i, f k := (prod_univ_sum T _).symm
    _ ≤ ∏ _ : Fin 4, C :=
      prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hf₀ _)
        (fun i _ => hf.sum_le_tsum (T i) (fun k _ => hf₀ k))
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

theorem levels_aliasMajorant_summable : Summable levelsAliasMajorant := by
  unfold levelsAliasMajorant
  apply levels_summable_lattice_product (f := fun k => (max 1 |(k : ℝ)|) ^ (-(5 / 4) : ℝ))
    (fun _ => by positivity)
  have h := Real.summable_abs_int_rpow (b := 5 / 4) (by norm_num)
  have hδ : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) (by intro k hk; simpa using hk)
  refine (h.add hδ).congr fun k => ?_
  by_cases hk : k = 0
  · subst k
    simp
  · have h₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    simp only [ite_eq_right hk, add_zero, max_eq_right h₁]

theorem levels_one_le_aliasRadius (k : Site) : 1 ≤ levelsAliasRadius k :=
  le_max_left ..

theorem levels_le_aliasRadius (k : Site) (i : Fin 4) :
    max 1 |(k i : ℝ)| ≤ levelsAliasRadius k := by
  unfold levelsAliasRadius
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact max_le_max_left 1 (Nat.cast_le.mpr (Finset.le_sup (f := fun i => (k i).natAbs) (mem_univ i)))

theorem levels_aliasWeight_sq_le (k : Site) : levelsAliasWeight k ^ 2 ≤ levelsAliasMajorant k := by
  rw [levelsAliasWeight, levelsAliasMajorant, ← Finset.prod_pow]
  apply Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
  intro i _
  rw [← Real.rpow_neg_one, ← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (le_max_left ..) (by norm_num)

theorem levels_aliasWeight_le (k : Site) :
    levelsAliasWeight k ≤ levelsAliasRadius k * levelsAliasMajorant k := by
  let U := levelsAliasRadius k
  have hU : 0 < U := zero_lt_one.trans_le (levels_one_le_aliasRadius k)
  calc
    _ ≤ ∏ i : Fin 4, U ^ (1 / 4 : ℝ) * (max 1 |(k i : ℝ)|) ^ (-(5 / 4) : ℝ) := by
      unfold levelsAliasWeight
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      let x : ℝ := max 1 |(k i : ℝ)|
      have hx : 0 < x := by dsimp [x]; positivity
      have h := Real.rpow_le_rpow hx.le (levels_le_aliasRadius k i) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      convert mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le (-(5 / 4))) using 1
      rw [← Real.rpow_add hx, show (1 / 4 : ℝ) + -(5 / 4) = -1 by norm_num, Real.rpow_neg_one]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_mul_natCast hU.le]
      norm_num [U, levelsAliasMajorant]

theorem levels_unscaledAlias_large {q : Fin 4 → ℝ} (hq : ∀ i, |q i| ≤ Real.pi)
    {k : Site} (i : Fin 4) (hi : k i ≠ 0) : Real.pi * |(k i : ℝ)| ≤ |levelsUnscaledAlias q k i| := by
  have hk₁ : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have h := abs_sub_abs_le_abs_sub (2 * Real.pi * (k i : ℝ)) (-q i)
  rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at h
  unfold levelsUnscaledAlias
  nlinarith only [h, hq i, mul_le_mul_of_nonneg_left hk₁ Real.pi_pos.le]

theorem levels_aliasRadius_sq_le {q : Fin 4 → ℝ} (hq : ∀ i, |q i| ≤ Real.pi)
    {k : Site} (hk : k ≠ 0) :
    levelsAliasRadius k ^ 2 ≤ ∑ i, levelsUnscaledAlias q k i ^ 2 := by
  obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin 4 => (k i).natAbs)
  have hne : k i ≠ 0 := by
    intro hz
    apply hk
    funext j
    have h := Finset.le_sup (f := fun j : Fin 4 => (k j).natAbs) (Finset.mem_univ j)
    rw [hmax, hz, Int.natAbs_zero] at h
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have h₁ : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hU : levelsAliasRadius k = |(k i : ℝ)| := by
    rw [levelsAliasRadius, hmax, Nat.cast_natAbs, Int.cast_abs, max_eq_right h₁]
  have hpi : (1 : ℝ) ≤ Real.pi := one_le_two.trans Real.two_le_pi
  rw [hU]
  have h : |(k i : ℝ)| ≤ |levelsUnscaledAlias q k i| :=
    (le_mul_of_one_le_left (abs_nonneg _) hpi).trans (levels_unscaledAlias_large hq i hne)
  exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
    (by simpa only [sq_abs] using (show |levelsUnscaledAlias q k i| ^ 2 ≤ _ by
      simp only [sq_abs]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (levelsUnscaledAlias q k j)) (Finset.mem_univ i)))

theorem levels_aliasRadius_le_width {s : ℕ} (hs : Odd s) {k : Site} (hk : k ∈ levelsCenteredAliases s) :
    levelsAliasRadius k ≤ s := by
  unfold levelsAliasRadius
  apply max_le (by exact_mod_cast hs.pos)
  obtain ⟨i, _, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i : Fin 4 => (k i).natAbs)
  rw [hmax, Nat.cast_natAbs, Int.cast_abs]
  have := levels_centeredAlias_bound hs hk i
  linarith only [this, Nat.cast_nonneg (α := ℝ) s]

theorem levels_width_le_aliasRadius {s : ℕ} (hs : Odd s) {k : Site} (hk : k ∉ levelsCenteredAliases s) :
    (s : ℝ) / 2 ≤ levelsAliasRadius k := by
  have he : (s : ℤ) - 1 = (s : ℤ) / 2 * 2 := by obtain ⟨n, hn⟩ := hs; omega
  simp only [levelsCenteredAliases, Fintype.mem_piFinset, Finset.mem_Icc] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  have hlarge : (s : ℤ) ≤ |k i| * 2 := by
    rw [he, Int.mul_ediv_cancel _ (by norm_num)] at hi
    have h := le_abs_self (k i)
    have h' := neg_le_abs (k i)
    omega
  have hcast : (s : ℝ) ≤ |(k i : ℝ)| * 2 := by exact_mod_cast hlarge
  linarith only [hcast, (le_max_right 1 |(k i : ℝ)|).trans (levels_le_aliasRadius k i)]

end Phi44.Proofs
