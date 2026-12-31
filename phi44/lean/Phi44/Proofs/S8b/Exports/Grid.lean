module

public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An integrable singular grid bound for the covariance comparison

For the nonzero momenta of paper lines 2644–2648, the geometric mean
of the two estimates is `√d |q|⁻³`. Its grid average is uniformly finite.
-/

open scoped BigOperators

namespace Phi44.Proofs

private theorem exports_range_rpow (N : ℕ) [NeZero N] :
    ∑ i ∈ Finset.range N, ((i : ℝ) + 2) ^ (-3 / 4 : ℝ) ≤ 8 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  let f (x : ℝ) := x ^ (-3 / 4 : ℝ)
  have hanti : AntitoneOn f (Set.Icc (1 : ℝ) (1 + N)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by norm_num)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc
    _ ≤ ∫ x in (1 : ℝ)..(1 + N), f x := by
      convert hanti.sum_le_integral using 2
      push_cast
      congr 1
      ring
    _ = 4 * ((1 + (N : ℝ)) ^ (1 / 4 : ℝ) - 1) := by
      dsimp only [f]
      rw [integral_rpow (Or.inl (by norm_num))]
      norm_num
      ring
    _ ≤ 8 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hh : (1 + (N : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        calc
          _ ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ ≤ _ := by
            rw [Real.mul_rpow (by norm_num) hN₀]
            have htwo : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
              nth_rw 2 [← Real.rpow_one 2]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            exact mul_le_mul_of_nonneg_right htwo (by positivity)
      linarith

private theorem exports_zmod_val_rpow {N : ℕ} [NeZero N] :
    ∑ k : ZMod N, ((max 1 k.val : ℕ) : ℝ) ^ (-3 / 4 : ℝ) ≤ 24 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hp (i : ℕ) : ((max 1 i : ℕ) : ℝ) ^ (-3 / 4 : ℝ) ≤ 3 * ((i : ℝ) + 2) ^ (-3 / 4 : ℝ) := by
    have hi : ((i : ℝ) + 2) / 3 ≤ ((max 1 i : ℕ) : ℝ) := by
      have h₁ : (1 : ℝ) ≤ ((max 1 i : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 i
      have h₂ : (i : ℝ) ≤ ((max 1 i : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 i
      linarith
    calc
      _ ≤ (((i : ℝ) + 2) / 3) ^ (-3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hi (by norm_num)
      _ ≤ _ := by
        rw [Real.div_rpow (by positivity) (by norm_num)]
        have h₀ : (3 : ℝ) ^ (-1 : ℝ) ≤ (3 : ℝ) ^ (-3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [Real.rpow_neg_one] at h₀
        calc
          _ ≤ ((i : ℝ) + 2) ^ (-3 / 4 : ℝ) / (3 : ℝ)⁻¹ :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) h₀
          _ = _ := by rw [div_inv_eq_mul, mul_comm]
  calc
    _ ≤ ∑ k : ZMod N, 3 * ((k.val : ℝ) + 2) ^ (-3 / 4 : ℝ) :=
      Finset.sum_le_sum fun k _ => hp k.val
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← (ZMod.finEquiv N).sum_comp]
      have hval (i : Fin N) : (ZMod.finEquiv N i).val = i.val := by
        cases N with
        | zero => exact Fin.elim0 i
        | succ N => rfl
      change 3 * ∑ i : Fin N, (((ZMod.finEquiv N i).val : ℝ) + 2) ^ (-3 / 4 : ℝ) ≤ _
      simp only [hval]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 2) ^ (-3 / 4 : ℝ))]
      have h := exports_range_rpow N
      simpa only [← mul_assoc, show (3 : ℝ) * 8 = 24 by norm_num] using
        mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)

private noncomputable def axisWeight {N : ℕ} [NeZero N] (k : ZMod N) : ℝ :=
  ((N : ℝ) / ((max 1 k.valMinAbs.natAbs : ℕ) : ℝ)) ^ (3 / 4 : ℝ)

private theorem exports_axisWeight_sum {N : ℕ} [NeZero N] :
    ∑ k : ZMod N, axisWeight k ≤ 48 * N := by
  let u (k : ZMod N) := ((max 1 k.val : ℕ) : ℝ) ^ (-3 / 4 : ℝ)
  have hu (k : ZMod N) : 0 ≤ u k := Real.rpow_nonneg (by positivity) _
  have hab (k : ZMod N) : k.valMinAbs.natAbs = k.val ∨ k.valMinAbs.natAbs = (-k).val := by
    by_cases h : k = 0
    · simp [h]
    · let : NeZero k := ⟨h⟩
      rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_neg_of_ne_zero]
      exact min_choice _ _
  have haxis (k : ZMod N) : axisWeight k ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (u k + u (-k)) := by
    have hden : 0 < ((max 1 k.valMinAbs.natAbs : ℕ) : ℝ) := by positivity
    rw [axisWeight, Real.div_rpow (by positivity) hden.le, div_eq_mul_inv, ← Real.rpow_neg hden.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases hab k with h | h
    · rw [h]
      simpa only [u, neg_div] using (le_add_of_nonneg_right (a := u k) (hu (-k)))
    · rw [h]
      simpa only [u, neg_div] using (le_add_of_nonneg_left (a := u (-k)) (hu k))
  calc
    _ ≤ ∑ k : ZMod N, (N : ℝ) ^ (3 / 4 : ℝ) * (u k + u (-k)) :=
      Finset.sum_le_sum fun k _ => haxis k
    _ = (N : ℝ) ^ (3 / 4 : ℝ) * (2 * ∑ k : ZMod N, u k) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, show (∑ k : ZMod N, u (-k)) = _ from
        Equiv.sum_comp (Equiv.neg _) u, two_mul]
    _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (48 * (N : ℝ) ^ (1 / 4 : ℝ)) := by
      have h := exports_zmod_val_rpow (N := N)
      change ∑ k, u k ≤ _ at h
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))]
      norm_num

/-- Uniform bound for the grid average of the inverse cube of nonzero momenta. -/
public theorem exports_momentum_inv_cube_sum {N : ℕ} [NeZero N] :
    ((N : ℝ) ^ 4)⁻¹ * ∑ p ∈ (Finset.univ.erase (0 : TorusSite N)), (momNorm p ^ 3)⁻¹ ≤ 48 ^ 4 := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hcoord (p : TorusSite N) (hp : p ≠ 0) (k : Fin 4) :
      ((max 1 (p k).valMinAbs.natAbs : ℕ) : ℝ) / N ≤ momNorm p := by
    have hle (i : Fin 4) : ((p i).valMinAbs.natAbs : ℝ) / N ≤ momNorm p := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_pos hN, ← abs_div]
      have hi : |((p i).valMinAbs : ℝ) / N| ≤
          |(2 * Real.pi) * ((p i).valMinAbs : ℝ) / N| := by
        rw [mul_div_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
        exact le_mul_of_one_le_left (abs_nonneg _) hpi
      refine hi.trans ?_
      unfold momNorm
      apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
      rw [sq_abs]
      exact Finset.single_le_sum
        (f := fun l : Fin 4 => (2 * Real.pi * ((p l).valMinAbs : ℝ) / N) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hex : ∃ i : Fin 4, p i ≠ 0 := by
      by_contra! h
      exact hp (funext h)
    obtain ⟨i, hi⟩ := hex
    have hi' : (1 : ℝ) ≤ (p i).valMinAbs.natAbs := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hi ((ZMod.valMinAbs_eq_zero _).mp (Int.natAbs_eq_zero.mp h)))
    rw [Nat.cast_max, Nat.cast_one, div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity),
      ← div_eq_mul_inv, ← div_eq_mul_inv]
    exact max_le ((div_le_div_of_nonneg_right hi' hN.le).trans (hle i)) (hle k)
  have hpwise (p : TorusSite N) (hp : p ≠ 0) : (momNorm p ^ 3)⁻¹ ≤ ∏ k, axisWeight (p k) := by
    have he (k : Fin 4) : (momNorm p) ^ (-3 / 4 : ℝ) ≤ axisWeight (p k) := by
      have hden : 0 < ((max 1 (p k).valMinAbs.natAbs : ℕ) : ℝ) := by positivity
      have hc := Real.rpow_le_rpow_of_nonpos (div_pos hden hN) (hcoord p hp k)
        (show (-3 / 4 : ℝ) ≤ 0 by norm_num)
      have hd : 0 ≤ (((max 1 (p k).valMinAbs.natAbs : ℕ) : ℝ) / N) := (div_pos hden hN).le
      have hEq : axisWeight (p k) = (((max 1 (p k).valMinAbs.natAbs : ℕ) : ℝ) / N) ^ (-3 / 4 : ℝ) := by
        unfold axisWeight
        rw [show (N : ℝ) / ((max 1 (p k).valMinAbs.natAbs : ℕ) : ℝ) =
          ((((max 1 (p k).valMinAbs.natAbs : ℕ) : ℝ) / N))⁻¹ from (inv_div _ _).symm,
          Real.inv_rpow hd, neg_div, Real.rpow_neg hd]
      rw [hEq]
      exact hc
    have hP := Finset.prod_le_prod₀ (s := Finset.univ) (fun (_ : Fin 4) _ => Real.rpow_nonneg (momNorm_pos hp).le _) (fun k _ => he k)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast (momNorm_pos hp).le,
      show (-3 / 4 : ℝ) * (4 : ℕ) = -(3 : ℕ) by norm_num, Real.rpow_neg (momNorm_pos hp).le,
      Real.rpow_natCast] at hP
    exact hP
  calc
    _ ≤ ((N : ℝ) ^ 4)⁻¹ * (∑ p : TorusSite N, ∏ k, axisWeight (p k)) := by
      gcongr
      refine (Finset.sum_le_sum fun p hp => hpwise p (Finset.mem_erase.mp hp).1).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Finset.prod_nonneg fun _ _ => by unfold axisWeight; positivity
    _ = ((N : ℝ) ^ 4)⁻¹ * (∑ z : ZMod N, axisWeight z) ^ 4 := by
      rw [Fintype.sum_pow]
    _ ≤ ((N : ℝ) ^ 4)⁻¹ * (48 * N) ^ 4 := by
      gcongr
      · exact Finset.sum_nonneg fun _ _ => by unfold axisWeight; positivity
      · exact exports_axisWeight_sum
    _ = 48 ^ 4 := by field_simp

/-- The nonzero-mode contribution to the covariance comparison at line 2648.
The geometric mean gives a uniform bound without an endpoint logarithm. -/
public theorem exports_grid_covariance_error {N : ℕ} [NeZero N] {d C : ℝ}
    (hd : 0 ≤ d) (hC : 0 ≤ C) (E : TorusSite N → ℝ)
    (hE : ∀ p ≠ 0, E p ≤ C * min ((momNorm p ^ 2)⁻¹) (d * (momNorm p ^ 4)⁻¹)) :
    ((N : ℝ) ^ 4)⁻¹ * ∑ p ∈ (Finset.univ.erase (0 : TorusSite N)), E p ≤
      C * Real.sqrt d * 48 ^ 4 := by
  classical
  have hw (p : TorusSite N) (hp : p ≠ 0) : E p ≤ C * Real.sqrt d * (momNorm p ^ 3)⁻¹ := by
    have hr := momNorm_pos hp
    let a := (momNorm p ^ 2)⁻¹
    let b := d * (momNorm p ^ 4)⁻¹
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hs : min a b ≤ Real.sqrt d * (momNorm p ^ 3)⁻¹ := by
      have hR : 0 ≤ Real.sqrt d * (momNorm p ^ 3)⁻¹ := by positivity
      have he : (Real.sqrt d * (momNorm p ^ 3)⁻¹) ^ 2 = a * b := by
        dsimp only [a, b]
        rw [mul_pow, Real.sq_sqrt hd]
        field_simp
      apply le_of_sq_le_sq _ hR
      rw [he, pow_two]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min ha hb) ha
    exact (hE p hp).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hC)
  calc
    _ ≤ ((N : ℝ) ^ 4)⁻¹ * ∑ p ∈ (Finset.univ.erase (0 : TorusSite N)),
        C * Real.sqrt d * (momNorm p ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => hw p (Finset.mem_erase.mp hp).1) (by positivity)
    _ = _ * (((N : ℝ) ^ 4)⁻¹ *
        ∑ p ∈ (Finset.univ.erase (0 : TorusSite N)), (momNorm p ^ 3)⁻¹) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left exports_momentum_inv_cube_sum (by positivity)

/-- After controlling the zero mode separately, the resulting square-root
estimate closes the comparison in line 2640 with an error of order (g^2). -/
public theorem exports_covariance_error_absorb_sqrt {C g e : ℝ} (hC : 0 ≤ C)
    (hg : 0 < g) (hg₁ : g ≤ 1) (hgC : C * g ≤ 1 / 2) (he : 0 ≤ e)
    (h : e ≤ C * (g * (e + g) + Real.sqrt (g * (e + g)))) :
    e ≤ max 1 (32 * C ^ 2) * g := by
  by_cases hge : e ≤ g
  · exact hge.trans (le_mul_of_one_le_left hg.le (le_max_left _ _))
  have hge : g < e := lt_of_not_ge hge
  let d := g * (e + g)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hsq := Real.sq_sqrt hd
  have hgs : g ≤ Real.sqrt d := (Real.le_sqrt hg.le hd).mpr (by dsimp [d]; nlinarith)
  have hg₂ : C * g ^ 2 ≤ C * Real.sqrt d :=
    mul_le_mul_of_nonneg_left ((by nlinarith : g ^ 2 ≤ g).trans hgs) hC
  have hCe : C * g * e ≤ e / 2 := by
    simpa only [one_div, inv_mul_eq_div] using mul_le_mul_of_nonneg_right hgC he
  have hlin : e ≤ 4 * C * Real.sqrt d := by
    change e ≤ C * (d + Real.sqrt d) at h
    dsimp only [d] at h
    nlinarith only [h, hg₂, hCe]
  have h₁ : e ^ 2 ≤ 16 * C ^ 2 * d := by
    have hh := pow_le_pow_left₀ he hlin 2
    rw [mul_pow, hsq] at hh
    nlinarith only [hh]
  have h₂ : d ≤ 2 * g * e := by
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left hge.le hg.le]
  have h₃ : e ^ 2 ≤ (32 * C ^ 2 * g) * e := by
    nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 16 * C ^ 2 by positivity)]
  have he' : e ≤ 32 * C ^ 2 * g := by
    apply le_of_mul_le_mul_right _ (hg.trans hge)
    simpa only [pow_two] using h₃
  exact he'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le)

end Phi44.Proofs
