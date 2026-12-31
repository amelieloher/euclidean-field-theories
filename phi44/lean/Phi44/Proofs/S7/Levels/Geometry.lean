module

public import Phi44.Defs.S7.Torus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Distance and exponential summation on the tori of Proposition 7.2

The graph distance separates the four coordinates. We use it for the convolution bounds of
paper line 763 and the profile sums of line 787.
-/

public section

namespace Phi44.Proofs

private theorem levels_cdist_eq {N : ℕ} [NeZero N] (x y : ZMod N) :
    cdist x y = (x - y).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cdist, show y - x = -(x - y) by abel]
  by_cases h : x - y = 0
  · simp [h]
  · have : NeZero (x - y) := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero (x - y)]

theorem levels_dist1_triangle {N : ℕ} [NeZero N] (x y z : TorusSite N) :
    torusDist1 x z ≤ torusDist1 x y + torusDist1 y z := by
  unfold torusDist1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [levels_cdist_eq, levels_cdist_eq, levels_cdist_eq,
    show x k - z k = (x k - y k) + (y k - z k) by abel]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le ..)

theorem levels_dist1_symm {N : ℕ} (x y : TorusSite N) :
    torusDist1 x y = torusDist1 y x := by
  simp only [torusDist1, cdist, min_comm]

theorem levels_dist_le_dist1 {N : ℕ} (x y : TorusSite N) :
    torusDist x y ≤ (torusDist1 x y : ℝ) := by
  unfold torusDist torusDist1
  rw [Nat.cast_sum]
  exact (Real.sqrt_le_left (by positivity)).mpr
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.cast_nonneg _)

theorem levels_dist1_le_two_dist {N : ℕ} (x y : TorusSite N) :
    (torusDist1 x y : ℝ) ≤ 2 * torusDist x y := by
  let f : Fin 4 → ℝ := fun k => cdist (x k) (y k)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hc
  change (↑(∑ k, cdist (x k) (y k)) : ℝ) ≤ 2 * Real.sqrt (∑ k, f k ^ 2)
  rw [Nat.cast_sum]
  change ∑ k, f k ≤ _
  apply le_of_pow_le_pow_left₀ (n := 2) (by positivity)
  · norm_num
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa only [mul_comm, show (2 : ℝ) ^ 2 = 4 by norm_num] using hc

private theorem levels_cdist_scale {s N : ℕ} [NeZero s] [NeZero N] (x y : TorusSite N)
    (k : Fin 4) :
    cdist (scaleSite s x k) (scaleSite s y k) = s * cdist (x k) (y k) := by
  let z := (x k - y k).valMinAbs
  have hz : (z : ZMod N) = x k - y k := ZMod.coe_valMinAbs _
  have hdiv : (N : ℤ) ∣ z - ((x k).val - (y k).val : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using hz.symm
  have hscale : (((s : ℤ) * z : ℤ) : ZMod (s * N)) =
      scaleSite s x k - scaleSite s y k := by
    have hmul : ((s * N : ℕ) : ℤ) ∣
        (s : ℤ) * z - (s : ℤ) * ((x k).val - (y k).val : ℤ) := by
      rw [← mul_sub, Nat.cast_mul]
      exact mul_dvd_mul_left (s : ℤ) hdiv
    have he := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (s * N)).mpr hmul
    rw [← he]
    simp only [scaleSite, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul]
    ring
  have hmin : (scaleSite s x k - scaleSite s y k).valMinAbs = (s : ℤ) * z := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨hscale.symm, ?_⟩
    have hz' := (x k - y k).valMinAbs_mem_Ioc
    have hs : 0 < (s : ℤ) := by exact_mod_cast NeZero.pos s
    rw [Set.mem_Ioc, Nat.cast_mul, mul_assoc]
    exact ⟨by simpa only [mul_neg] using mul_lt_mul_of_pos_left hz'.1 hs,
      mul_le_mul_of_nonneg_left hz'.2 hs.le⟩
  rw [levels_cdist_eq, levels_cdist_eq, hmin, Int.natAbs_mul, Int.natAbs_natCast]

theorem levels_dist1_scale {s N : ℕ} [NeZero s] [NeZero N] (x y : TorusSite N) :
    torusDist1 (scaleSite s x) (scaleSite s y) = s * torusDist1 x y := by
  simp only [torusDist1, levels_cdist_scale, Finset.mul_sum]

theorem levels_block_dist1 {b N : ℕ} {x : TorusSite (b * N)} {y : TorusSite N}
    (h : torusDistInf x (scaleSite b y) < (b : ℝ) / 2) :
    (torusDist1 x (scaleSite b y) : ℝ) ≤ 2 * b := by
  rw [torusDist1, Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin 4, (b : ℝ) / 2 := by
      apply Finset.sum_le_sum
      intro k hk
      exact (Nat.cast_le.mpr (Finset.le_sup (f := fun i =>
        cdist (x i) (scaleSite b y i)) hk)).trans h.le
    _ = _ := by simp; ring

private theorem levels_sum_exp_cdist {N : ℕ} [NeZero N] (a : ℝ) (ha : 0 < a) (x : ZMod N) :
    ∑ y : ZMod N, Real.exp (-a * cdist x y) ≤ 2 * (1 - Real.exp (-a))⁻¹ := by
  let lift : ZMod N → ℕ × Bool := fun y =>
    ((x - y).valMinAbs.natAbs, decide (0 ≤ (x - y).valMinAbs))
  have hlift : Function.Injective lift := by
    intro y z h
    have habs : (x - y).valMinAbs.natAbs = (x - z).valMinAbs.natAbs := congrArg Prod.fst h
    have hsign : decide (0 ≤ (x - y).valMinAbs) = decide (0 ≤ (x - z).valMinAbs) := congrArg Prod.snd h
    have hval : (x - y).valMinAbs = (x - z).valMinAbs := by
      by_cases hy : 0 ≤ (x - y).valMinAbs
      · have hz : 0 ≤ (x - z).valMinAbs := by simpa [hy, eq_comm] using hsign
        omega
      · have hz : ¬ 0 ≤ (x - z).valMinAbs := by simpa [hy, eq_comm] using hsign
        omega
    exact sub_right_inj.mp (ZMod.injective_valMinAbs hval)
  have hexp : Summable (fun n : ℕ => Real.exp (-a * n)) := by
    simpa only [mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha)
  classical
  calc
    _ = ∑ z ∈ Finset.univ.image lift, Real.exp (-a * z.1) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hlift h)]
      simp only [lift, levels_cdist_eq]
    _ ≤ ∑ z ∈ (Finset.univ.image lift).image Prod.fst ×ˢ Finset.univ,
        Real.exp (-a * z.1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.exp_nonneg _)
      intro z hz
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩
    _ = 2 * ∑ n ∈ (Finset.univ.image lift).image Prod.fst, Real.exp (-a * n) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rfl
    _ ≤ 2 * ∑' n : ℕ, Real.exp (-a * n) :=
      mul_le_mul_of_nonneg_left (hexp.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)) (by norm_num)
    _ = _ := by
      simp_rw [mul_comm (-a), Real.exp_nat_mul]
      rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))]

theorem levels_sum_exp_dist1 {N : ℕ} [NeZero N] (a : ℝ) (ha : 0 < a) (x : TorusSite N) :
    ∑ y : TorusSite N, Real.exp (-a * torusDist1 x y) ≤ (2 * (1 - Real.exp (-a))⁻¹) ^ 4 := by
  calc
    _ = ∏ k : Fin 4, ∑ y : ZMod N, Real.exp (-a * cdist (x k) y) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [torusDist1, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ _ : Fin 4, 2 * (1 - Real.exp (-a))⁻¹ :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => levels_sum_exp_cdist a ha (x k))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- At mesh `1/s`, the mass of an exponential is at most a constant times `s^4`. -/
theorem levels_sum_exp_dist1_mesh {N : ℕ} [NeZero N] (a s : ℝ) (ha : 0 < a) (hs : 1 ≤ s)
    (x : TorusSite N) :
    ∑ y : TorusSite N, Real.exp (-a * torusDist1 x y / s) ≤ (2 * (1 + a⁻¹)) ^ 4 * s ^ 4 := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hpos : 0 < a / s := div_pos ha hs₀
  have hgeom (r : ℝ) (hr : 0 < r) : (1 - Real.exp (-r))⁻¹ ≤ 1 + r⁻¹ := by
    have hexp : Real.exp (-r) ≤ (1 + r)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith only [Real.add_one_le_exp r])
    calc
      _ ≤ (1 - (1 + r)⁻¹)⁻¹ := inv_anti₀ (by
        have h := inv_lt_one_of_one_lt₀ (show 1 < 1 + r by linarith)
        linarith) (sub_le_sub_left hexp 1)
      _ = _ := by field_simp [hr.ne']; ring
  have hscale : 1 + (a / s)⁻¹ ≤ (1 + a⁻¹) * s := by
    rw [inv_div, add_mul, one_mul, inv_mul_eq_div]
    exact add_le_add_left hs _
  simp_rw [mul_div_right_comm, neg_div]
  calc
    _ ≤ (2 * (1 - Real.exp (-(a / s)))⁻¹) ^ 4 := levels_sum_exp_dist1 _ hpos x
    _ ≤ (2 * ((1 + a⁻¹) * s)) ^ 4 := by
      refine pow_le_pow_left₀ ?_ (mul_le_mul_of_nonneg_left ((hgeom _ hpos).trans hscale)
        (by norm_num)) _
      have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
      positivity
    _ = _ := by rw [← mul_assoc, mul_pow]

end Phi44.Proofs
