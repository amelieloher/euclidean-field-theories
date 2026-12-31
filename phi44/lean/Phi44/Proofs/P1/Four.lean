module

public import Phi44.Statements.P1.BlockCouplingFlow
public import Phi44.Statements.S1011.BlockCumulant
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.Foundations.P1.Gibbs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.LeftRightNhds

/-!
# The coupling at scale `ℓ_m`

Theorem B (`t.four`), paper lines 159–169 and 3803–3815.
-/

open Filter Real
open scoped Topology

namespace Phi44.Proofs

private theorem four_depthRatio {b : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    ∃ Q : ℕ, ∃ _hQ : 0 < Q, IsDepthRatio b θ Q := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((b : ℝ) ^ 2 / θ))
  have hnR : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hnN : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith only [hnR])
  refine ⟨2 * n, by omega, hθ, by omega, ⟨n, by omega⟩, ?_⟩
  push_cast
  have hratio := (le_max_right (1 : ℝ) ((b : ℝ) ^ 2 / θ)).trans_lt hn
  have hsq : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by positivity
  nlinarith only [hratio, hsq, hnR]

private theorem four_setup {P₁ P₂ P₃ : TunedSetup → Prop}
    (h₁ : TunedSetup.Eventually P₁) (h₂ : TunedSetup.Eventually P₂)
    (h₃ : TunedSetup.Eventually P₃) :
    ∃ b₀ : ℕ, 1 < b₀ ∧ ∀ b : ℕ, b₀ ≤ b → Odd b →
      ∃ D : TunedSetup, D.b = b ∧ P₁ D ∧ P₂ D ∧ P₃ D := by
  unfold TunedSetup.Eventually at h₁ h₂ h₃
  obtain ⟨kap, hk₁, hk₂, hk₃⟩ := (h₁.and (h₂.and h₃)).exists
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (hk₁.and (hk₂.and hk₃))
  refine ⟨max 2 b₀, by omega, fun b hb ho => ?_⟩
  have hb' : 0 < b := by omega
  obtain ⟨hb₁, hb₂, hb₃⟩ := hb₀ b (by omega)
  obtain ⟨θ, hθ, hθ₁, hθ₂, hθ₃⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      ((hb₁ hb' ho).and ((hb₂ hb' ho).and (hb₃ hb' ho)))).exists
  obtain ⟨Q, hQ, hratio⟩ := four_depthRatio hθ
  obtain ⟨Cbar, hC₁, hC₂, hC₃⟩ :=
    ((hθ₁ Q hQ hratio).and ((hθ₂ Q hQ hratio).and (hθ₃ Q hQ hratio))).exists
  obtain ⟨K', hK₁, hK₂, hK₃⟩ := (hC₁.and (hC₂.and hC₃)).exists
  exact ⟨⟨kap, b, θ, Q, Cbar, K', hb', hQ⟩, rfl, hK₁, hK₂, hK₃⟩

private theorem four_absorb_decay {b g c : ℝ} (hb : 1 < b) (hg : 0 < g) (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, (b ^ m) ^ (-c) ≤ c / (g⁻¹ + m) := by
  have hb₀ : 0 < b := zero_lt_one.trans hb
  let r := b ^ (-c)
  have hr : 0 ≤ r := Real.rpow_nonneg hb₀.le _
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hc)
  have hlim : Tendsto (fun m : ℕ => g⁻¹ * r ^ m + (m : ℝ) * r ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul g⁻¹).add
        (tendsto_self_mul_const_pow_of_lt_one hr hr')
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with m hm
  rw [← Real.rpow_natCast_mul hb₀.le, mul_comm (m : ℝ), Real.rpow_mul hb₀.le, Real.rpow_natCast]
  apply (le_div_iff₀ (by positivity)).2
  change g⁻¹ * r ^ m + (m : ℝ) * r ^ m < c at hm
  rw [mul_comm, add_mul]
  exact hm.le

private theorem four_coupling_small {x : ℕ → ℝ} {g C : ℝ} (hg : 0 < g)
    (hx : ∀ m : ℕ, x m ≤ C / (g⁻¹ + m)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, x m ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / δ)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hmR : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hC := (div_lt_iff₀ hδ).1 (hN.trans_le hmR)
  refine (hx m).trans ((div_le_iff₀ (by positivity)).2 ?_)
  nlinarith only [hC, mul_pos hδ (inv_pos.mpr hg)]

private theorem four_ratio_bound {u v : ℝ} (hu : |u - 1| ≤ 1 / 4)
    (hv : |v - 1| ≤ 1 / 4) : (u / v) ^ 2 ≤ 3 := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, _⟩ := abs_le.mp hv
  have hp : 0 < v := by linarith only [hv₁]
  have hq : u / v ≤ 5 / 3 := (div_le_iff₀ hp).2 (by linarith only [hu₂, hv₁])
  have hq₀ : 0 ≤ u / v := div_nonneg (by linarith only [hu₁]) hp.le
  calc
    (u / v) ^ 2 ≤ (5 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hq₀ hq 2
    _ ≤ 3 := by norm_num

private theorem four_ratio_change {u v w : ℝ} (hu : |u - 1| ≤ 1 / 4)
    (hv : |v - 1| ≤ 1 / 4) (hw : |w - 1| ≤ 1 / 4) :
    |(u / v) ^ 2 - (u / w) ^ 2| ≤ 16 * |v - w| := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  obtain ⟨hw₁, hw₂⟩ := abs_le.mp hw
  have hu₀ : 0 ≤ u := by linarith only [hu₁]
  have hv₀ : 0 < v := by linarith only [hv₁]
  have hw₀ : 0 < w := by linarith only [hw₁]
  have hden : 0 < v ^ 2 * w ^ 2 := by positivity
  have heq : (u / v) ^ 2 - (u / w) ^ 2 =
      (u ^ 2 * (v + w) * (w - v)) / (v ^ 2 * w ^ 2) := by
    field_simp
    ring
  have hnum : u ^ 2 * (v + w) ≤ (5 / 4 : ℝ) ^ 2 * (5 / 2) := by
    gcongr
    · linarith only [hu₂]
    · linarith only [hv₂, hw₂]
  have hden' : (3 / 4 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 2 ≤ v ^ 2 * w ^ 2 := by
    gcongr
    · linarith only [hv₁]
    · linarith only [hw₁]
  have hcoef : u ^ 2 * (v + w) / (v ^ 2 * w ^ 2) ≤ 16 := by
    apply (div_le_iff₀ hden).2
    norm_num at hnum hden'
    linarith only [hnum, hden']
  rw [heq, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 * (v + w)),
    abs_of_pos hden, abs_sub_comm w v, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

private theorem four_stiffness_near {u v x C : ℝ} (hu : |u - 1| ≤ 1 / 4)
    (hv : |v - 1| ≤ 1 / 4) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (hC : 0 ≤ C)
    (h : |(u - v) / u - x / (48 * π ^ 2)| ≤ C * x ^ 2) :
    |(u / v) ^ 2 - 1| ≤ (32 * (C + 1 / (48 * π ^ 2))) * x := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  have hu₀ : 0 < u := by linarith only [hu₁]
  have hπ : 0 < 48 * π ^ 2 := by positivity
  have habs : |(u - v) / u| ≤ (C + 1 / (48 * π ^ 2)) * x := calc
    |(u - v) / u| ≤ |(u - v) / u - x / (48 * π ^ 2)| + x / (48 * π ^ 2) := by
      have ht := abs_sub_le ((u - v) / u) (x / (48 * π ^ 2)) 0
      rw [sub_zero, sub_zero, abs_of_nonneg (div_nonneg hx hπ.le)] at ht
      exact ht
    _ ≤ (C + 1 / (48 * π ^ 2)) * x := by
      have hquad : C * x ^ 2 ≤ C * x := by
        exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx₁)]) hC
      calc
        _ ≤ C * x + x / (48 * π ^ 2) := add_le_add (h.trans hquad) le_rfl
        _ = _ := by ring
  rw [abs_div, abs_of_pos hu₀] at habs
  have hdiff : |v - u| ≤ 2 * (C + 1 / (48 * π ^ 2)) * x := by
    rw [abs_sub_comm v u]
    calc
      _ ≤ ((C + 1 / (48 * π ^ 2)) * x) * u := (div_le_iff₀ hu₀).1 habs
      _ ≤ _ := by
        calc
          _ ≤ ((C + 1 / (48 * π ^ 2)) * x) * 2 :=
            mul_le_mul_of_nonneg_left (by linarith only [hu₂]) (by positivity)
          _ = _ := by ring
  have hratio := four_ratio_change hu hv hu
  rw [div_self hu₀.ne', one_pow] at hratio
  calc
    _ ≤ 16 * |v - u| := hratio
    _ ≤ _ := by linarith only [hdiff]

private theorem four_stiffness_step {u v w x β C : ℝ}
    (hu : |u - 1| ≤ 1 / 4) (hv : |v - 1| ≤ 1 / 4) (hw : |w - 1| ≤ 1 / 4)
    (_hx : 0 ≤ x) (hx₁ : x ≤ 1) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (h : |w - v * (1 + β * x ^ 2 / (48 * π ^ 2))| ≤ 2 * C * x ^ 3) :
    |(u / w) ^ 2 - (u / v) ^ 2| ≤ (32 * (C + β / (48 * π ^ 2))) * x ^ 2 := by
  obtain ⟨hv₁, hv₂⟩ := abs_le.mp hv
  have hv₀ : 0 ≤ v := by linarith only [hv₁]
  have hπ : 0 < 48 * π ^ 2 := by positivity
  have heq : v * (1 + β * x ^ 2 / (48 * π ^ 2)) - v = v * (β / (48 * π ^ 2) * x ^ 2) := by ring
  have hdiff : |w - v| ≤ (2 * (C + β / (48 * π ^ 2))) * x ^ 2 := calc
    |w - v| ≤ |w - v * (1 + β * x ^ 2 / (48 * π ^ 2))| +
        |v * (1 + β * x ^ 2 / (48 * π ^ 2)) - v| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [heq, abs_of_nonneg (by positivity : 0 ≤ v * (β / (48 * π ^ 2) * x ^ 2))]
      have h₁ : 2 * C * x ^ 3 ≤ 2 * C * x ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (by nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx₁)]) (by positivity)
      have h₂ : v * (β / (48 * π ^ 2) * x ^ 2) ≤ 2 * (β / (48 * π ^ 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hv₂]) (by positivity)
      linarith only [h, h₁, h₂]
  calc
    _ ≤ 16 * |w - v| := four_ratio_change hu hw hv
    _ ≤ _ := by linarith only [hdiff]

private theorem four_eventually_succ {P : ℕ → Prop} (h : ∀ᶠ m in atTop, P m) :
    ∀ᶠ m in atTop, P (m + 1) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨N, fun m hm => hN (m + 1) (by omega)⟩

private theorem four_transfer {A B L C β : ℝ} (hA : 0 < A) (hB : 0 < B) (hL : 0 < L)
    (hC : 0 < C) (hβ : 0 < β) :
    ∃ R > (0 : ℝ), ∃ J > (0 : ℝ), ∀ (x e θ y : ℕ → ℝ),
      (∀ m, 0 < x m) → (∀ δ > (0 : ℝ), ∀ᶠ m in atTop, x m ≤ δ) →
      (∀ m, y m = θ m * (x m + e m)) → (∀ m, 0 ≤ θ m ∧ θ m ≤ 3) →
      (∀ᶠ m in atTop, |θ m - 1| ≤ A * x m ∧
        |θ (m + 1) - θ m| ≤ L * x m ^ 2 ∧
        |e m| ≤ B * x m ^ 2 ∧ |e (m + 1) - e m| ≤ B * x m ^ 3 ∧
        |x (m + 1) - (x m - β * x m ^ 2)| ≤ 2 * C * x m ^ 3) →
      ∀ᶠ m in atTop, 0 < y m ∧ y (m + 1) < y m ∧
        |y (m + 1) - (y m - β * y m ^ 2)| ≤ R * y m ^ 3 ∧
        y m ≤ 2 * x m ∧ |1 / y m - 1 / x m| ≤ J := by
  let K := A + 3 * B
  let S := (1 + B) * (1 + 2 * C)
  let R := 8 * (3 * (2 * C + B) + L * S + β * (A + 3 * K))
  have hK : 0 < K := by dsimp [K]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨R, hR, 2 * K, by positivity, ?_⟩
  intro x e θ y hx hsmall hy hθ htail
  filter_upwards [htail, four_eventually_succ htail, hsmall 1 zero_lt_one,
    four_eventually_succ (hsmall 1 zero_lt_one), hsmall (1 / (2 * K)) (by positivity),
    hsmall (β / (4 * R)) (by positivity)] with m hm hm' hx₁ hx₁' hsmallK hsmallR
  obtain ⟨hnear, hstep, he, hed, hxd⟩ := hm
  have he' := hm'.2.2.1
  have hx₀ := hx m
  have hx₀' := hx (m + 1)
  have hyx : |y m - x m| ≤ K * x m ^ 2 := by
    have hexpand : y m - x m = (θ m - 1) * x m + θ m * e m := by rw [hy]; ring
    rw [hexpand]
    calc
      _ ≤ |(θ m - 1) * x m| + |θ m * e m| := abs_add_le _ _
      _ ≤ A * x m * x m + 3 * (B * x m ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hx₀, abs_of_nonneg (hθ m).1]
        exact add_le_add (mul_le_mul_of_nonneg_right hnear hx₀.le)
          (mul_le_mul (hθ m).2 he (abs_nonneg _) (by norm_num))
      _ = _ := by dsimp only [K]; ring
  have hhalf : K * x m ≤ 1 / 2 := by
    have := (le_div_iff₀ (show 0 < 2 * K by positivity)).1 hsmallK
    linarith only [this]
  have hcompare := mul_le_mul_of_nonneg_right hhalf hx₀.le
  have hlow : x m / 2 ≤ y m := by linarith only [(abs_le.mp hyx).1, hcompare]
  have hupp : y m ≤ 2 * x m := by linarith only [(abs_le.mp hyx).2, hcompare, hx₀]
  have hy₀ : 0 < y m := by linarith only [hlow, hx₀]
  have hxp : x (m + 1) ≤ (1 + 2 * C) * x m := by
    have hpower : x m ^ 3 ≤ x m := by
      have hsq := pow_le_pow_left₀ hx₀.le hx₁ 2
      simpa only [one_pow, one_mul, ← pow_succ] using mul_le_mul_of_nonneg_right hsq hx₀.le
    have hpower' := mul_le_mul_of_nonneg_left hpower (show 0 ≤ 2 * C by positivity)
    linarith only [(abs_le.mp hxd).2, hpower', mul_nonneg hβ.le (sq_nonneg (x m))]
  have hsum : |x (m + 1) + e (m + 1)| ≤ S * x m := calc
    _ ≤ |x (m + 1)| + |e (m + 1)| := abs_add_le _ _
    _ ≤ (1 + B) * x (m + 1) := by
      rw [abs_of_pos hx₀']
      have hpower : x (m + 1) ^ 2 ≤ x (m + 1) := by
        simpa only [← pow_two, one_mul] using mul_le_mul_of_nonneg_right hx₁' hx₀'.le
      linarith only [he', mul_le_mul_of_nonneg_left hpower hB.le]
    _ ≤ _ := by
      dsimp only [S]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hxp (by positivity)
  have hsquares : |y m ^ 2 - x m ^ 2| ≤ 3 * K * x m ^ 3 := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hy₀.le hx₀.le), mul_comm]
    calc
      _ ≤ K * x m ^ 2 * (3 * x m) := by
        exact mul_le_mul hyx (by linarith only [hupp]) (by positivity) (by positivity)
      _ = _ := by ring
  have hfirst : |θ m * (x (m + 1) - (x m - β * x m ^ 2) + (e (m + 1) - e m))| ≤
      3 * ((2 * C + B) * x m ^ 3) := by
    rw [abs_mul, abs_of_nonneg (hθ m).1]
    refine mul_le_mul (hθ m).2 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
    linarith only [hxd, hed]
  have hsecond : |(θ (m + 1) - θ m) * (x (m + 1) + e (m + 1))| ≤
      L * x m ^ 2 * (S * x m) := by
    rw [abs_mul]
    exact mul_le_mul hstep hsum (abs_nonneg _) (by positivity)
  have hthird : |β * (y m ^ 2 - x m ^ 2 * θ m)| ≤ β * ((A + 3 * K) * x m ^ 3) := by
    rw [abs_mul, abs_of_pos hβ]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    have hid : y m ^ 2 - x m ^ 2 * θ m = (y m ^ 2 - x m ^ 2) - x m ^ 2 * (θ m - 1) := by ring
    rw [hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (x m))]
    linarith only [hsquares, mul_le_mul_of_nonneg_left hnear (sq_nonneg (x m))]
  have hexpand :
      y (m + 1) - (y m - β * y m ^ 2) =
        θ m * (x (m + 1) - (x m - β * x m ^ 2) + (e (m + 1) - e m)) +
        (θ (m + 1) - θ m) * (x (m + 1) + e (m + 1)) +
        β * (y m ^ 2 - x m ^ 2 * θ m) := by rw [hy m, hy (m + 1)]; ring
  have hrec : |y (m + 1) - (y m - β * y m ^ 2)| ≤ R * y m ^ 3 := calc
    _ ≤ 3 * ((2 * C + B) * x m ^ 3) + L * x m ^ 2 * (S * x m) +
        β * ((A + 3 * K) * x m ^ 3) := by
      rw [hexpand]
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hfirst hsecond)) hthird)
    _ = (R / 8) * x m ^ 3 := by dsimp only [R]; ring
    _ ≤ (R / 8) * (2 * y m) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le (by linarith only [hlow]) 3) (by positivity)
    _ = _ := by ring
  have hdec : y (m + 1) < y m := by
    have : R * y m ≤ β / 2 := by
      have hr := (le_div_iff₀ (show 0 < 4 * R by positivity)).1 hsmallR
      linarith only [hr, mul_le_mul_of_nonneg_left hupp hR.le]
    have hneg : 0 < β * y m ^ 2 := by positivity
    linarith only [(abs_le.mp hrec).2, mul_le_mul_of_nonneg_right this (sq_nonneg (y m)), hneg]
  refine ⟨hy₀, hdec, hrec, hupp, ?_⟩
  have hid : 1 / y m - 1 / x m = (x m - y m) / (y m * x m) := by
    field_simp
  rw [hid, abs_div, abs_of_pos (mul_pos hy₀ hx₀), abs_sub_comm (x m) (y m)]
  apply (div_le_iff₀ (mul_pos hy₀ hx₀)).2
  refine hyx.trans ?_
  have h := mul_le_mul_of_nonneg_right hlow (show 0 ≤ 2 * K * x m by positivity)
  linarith only [h]

private theorem four_asymptotic {b : ℕ} (hb : 1 < (b : ℝ)) {g C J : ℝ}
    (hg : 0 < g) (hC : 0 < C) (hJ : 0 < J) {x y : ℕ → ℝ}
    (hx : ∀ m : ℕ, x m ≤ C / (g⁻¹ + m))
    (hrec : ∀ m : ℕ, |1 / x m - (1 / g + betaStar b * m)| ≤ C * (1 + log (1 + g * m)))
    (htail : ∀ᶠ m in atTop, 0 < y m ∧ y m ≤ 2 * x m ∧ |1 / y m - 1 / x m| ≤ J) :
    ∃ Cg : ℝ, ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
      |y m - 8 * π ^ 2 / (9 * log ((b : ℝ) ^ m))| ≤
        Cg * log (log ((b : ℝ) ^ m)) / log ((b : ℝ) ^ m) ^ 2 := by
  let k := 9 / (8 * π ^ 2)
  let d := log b
  let U := (1 + g) / d
  let D := J + 1 / g + C * (2 + |log U|)
  have hk : 0 < k := by dsimp [k]; positivity
  have hd : 0 < d := Real.log_pos hb
  have hU : 0 < U := by dsimp [U]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D * (2 * C * d) / k, eventually_atTop.1 ?_⟩
  have hlarge : ∀ᶠ m : ℕ in atTop, exp 1 ≤ (m : ℝ) * d :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_ge_atTop (exp 1))
  filter_upwards [htail, hlarge, eventually_ge_atTop (1 : ℕ)] with m hm ht hm₁
  obtain ⟨hy, hyx, hinv⟩ := hm
  let t := (m : ℝ) * d
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hmR
  have ht₀ : 0 < t := mul_pos hm₀ hd
  have hlog : 1 ≤ log t := (Real.le_log_iff_exp_le ht₀).2 ht
  have hlog' : log (1 + g * m) ≤ log t + |log U| := by
    have harg : 1 + g * m ≤ t * U := by
      have hcancel : t * U = (m : ℝ) * (1 + g) := by
        dsimp only [t, U]
        field_simp
      rw [hcancel]
      linarith only [hmR]
    calc
      _ ≤ log (t * U) := Real.log_le_log (by positivity) harg
      _ = log t + log U := Real.log_mul ht₀.ne' hU.ne'
      _ ≤ _ := add_le_add le_rfl (le_abs_self _)
  have hbeta : betaStar b * m = k * t := by unfold betaStar; dsimp [k, t, d]; ring
  have hre : |1 / y m - k * t| ≤ D * log t := by
    have hmiddle : |1 / x m - k * t| ≤ C * (1 + log (1 + g * m)) + 1 / g := by
      calc
        _ ≤ |1 / x m - (1 / g + k * t)| + |1 / g + k * t - k * t| := abs_sub_le _ _ _
        _ ≤ _ := by
          rw [add_sub_cancel_right, abs_of_pos (by positivity : 0 < 1 / g), ← hbeta]
          exact add_le_add (hrec m) le_rfl
    calc
      _ ≤ |1 / y m - 1 / x m| + |1 / x m - k * t| := abs_sub_le _ _ _
      _ ≤ J + (C * (1 + log (1 + g * m)) + 1 / g) := add_le_add hinv hmiddle
      _ ≤ _ := by
        dsimp only [D]
        have hl := mul_le_mul_of_nonneg_left hlog' hC.le
        have hdif := mul_le_mul_of_nonneg_left hlog
          (show 0 ≤ J + 1 / g + C * (1 + |log U|) by positivity)
        linarith only [hl, hdif]
  have hupper : y m ≤ (2 * C * d) / t := calc
    _ ≤ 2 * (C / (g⁻¹ + m)) := hyx.trans (mul_le_mul_of_nonneg_left (hx m) (by norm_num))
    _ ≤ 2 * (C / m) := by
      have hden : (m : ℝ) ≤ g⁻¹ + m := le_add_of_nonneg_left (by positivity)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC.le hm₀ hden) (by norm_num)
    _ = _ := by dsimp only [t]; field_simp
  have ha : 0 < k * t := mul_pos hk ht₀
  have hfactor : y m - 1 / (k * t) = (k * t - 1 / y m) * (y m / (k * t)) := by
    field_simp
  have hlead : 8 * π ^ 2 / (9 * t) = 1 / (k * t) := by
    dsimp only [k]
    have := Real.pi_ne_zero
    field_simp
  rw [Real.log_pow, show (m : ℝ) * log b = t from rfl, hlead, hfactor, abs_mul,
    abs_sub_comm (k * t), abs_of_pos (div_pos hy ha)]
  calc
    _ ≤ (D * log t) * (((2 * C * d) / t) / (k * t)) := by
      exact mul_le_mul hre (div_le_div_of_nonneg_right hupper ha.le)
        (by positivity) (by linarith only [hlog, mul_nonneg hD.le (show 0 ≤ log t by linarith only [hlog])])
    _ = _ := by field_simp

/-- The block coupling follows the critical flow from a sufficiently large scale,
as in paper lines 3803–3815. -/
public theorem blockCouplingFlow_of (h1 : BlockCumulant.Stmt) (h2 : CriticalFlow.Stmt)
    (h3 : TunedFlowExists.Stmt) (h4 : SpecificationIsProbability.Stmt) : BlockCouplingFlow.Stmt := by
  unfold BlockCumulant.Stmt at h1
  unfold CriticalFlow.Stmt at h2
  unfold TunedFlowExists.Stmt at h3
  obtain ⟨b₀, hb₀, hsetup⟩ := four_setup h1 h2 h3
  refine ⟨?_, b₀, ?_⟩
  · obtain ⟨_, _, ⟨_, _, hblock⟩, _, _⟩ := hsetup (2 * b₀ + 1) (by omega) ⟨b₀, by omega⟩
    obtain ⟨_, hg⟩ := hblock.exists
    exact hg.1
  intro b hb ho
  have hbR : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  obtain ⟨D, rfl, ⟨B, hB, hblock⟩, ⟨c, hc, C, hC, hflow⟩, hexists⟩ := hsetup b hb ho
  let β := betaStar D.b
  have hβ : 0 < β := by
    change 0 < 9 * log D.b / (8 * π ^ 2)
    have := Real.log_pos hbR
    positivity
  let A := 32 * (C + 1 / (48 * π ^ 2))
  let L := 32 * (C + β / (48 * π ^ 2))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  obtain ⟨R, hR, J, hJ, htransfer⟩ := four_transfer hA hB hL hC hβ
  obtain ⟨ε, hε, hdata⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hblock.and (hflow.and hexists))
  change 0 < ε at hε
  refine ⟨R, hR, ε / 2, by positivity, ?_⟩
  intro g hg hg₀
  obtain ⟨⟨_, hfield, hstiff, _, hdiscrep⟩, ⟨_, hcrit⟩, ⟨T⟩⟩ :=
    hdata (show g ∈ Set.Ioo 0 ε from ⟨hg, by linarith only [hg₀, hε]⟩)
  refine ⟨⟨h4 g hg, hfield.isFreeState_atMass, hfield.susceptibility_lt_top_iff,
    hstiff.1, hstiff.2, hfield.integrableOn_inv_latticeSymbol⟩, ?_⟩
  obtain ⟨hlim, N, hdisc⟩ := hdiscrep T
  obtain ⟨_, _, hsize, hincr, hrec, _, _, u, hu, hnear, _⟩ := hcrit T
  have hueq : u = stiffness g := tendsto_nhds_unique hu hlim
  have hν : ∀ m : ℕ, |T.critNu m - 1| ≤ 1 / 4 := fun m => (hsize m).2.2
  have hu₁ : |u - 1| ≤ 1 / 4 :=
    le_of_tendsto' ((hu.sub tendsto_const_nhds).abs) hν
  let x := T.critG
  let e := blockDiscrepancy T
  let θ := fun m => (u / T.critNu m) ^ 2
  let y := renormalizedCoupling g D.b
  have hx : ∀ m : ℕ, 0 < x m := fun m => (div_pos hc (by positivity)).trans_le (hsize m).1
  have hxsize : ∀ m : ℕ, x m ≤ C / (g⁻¹ + m) := fun m => (hsize m).2.1
  have hxsmall := fun δ hδ => four_coupling_small hg hxsize (δ := δ) hδ
  have hy : ∀ m : ℕ, y m = θ m * (x m + e m) := by
    intro m
    have hν₀ : 0 < T.critNu m := by linarith only [(abs_le.mp (hν m)).1]
    have hu₀ : 0 < u := by linarith only [(abs_le.mp hu₁).1]
    dsimp only [y, θ, x, e, blockDiscrepancy]
    rw [← hueq]
    field_simp
    ring
  have hθ : ∀ m : ℕ, 0 ≤ θ m ∧ θ m ≤ 3 := fun m => ⟨sq_nonneg _, four_ratio_bound hu₁ (hν m)⟩
  have htail : ∀ᶠ m : ℕ in atTop, |θ m - 1| ≤ A * x m ∧
      |θ (m + 1) - θ m| ≤ L * x m ^ 2 ∧
      |e m| ≤ B * x m ^ 2 ∧ |e (m + 1) - e m| ≤ B * x m ^ 3 ∧
      |x (m + 1) - (x m - β * x m ^ 2)| ≤ 2 * C * x m ^ 3 := by
    filter_upwards [eventually_ge_atTop N, hxsmall 1 zero_lt_one,
      four_absorb_decay hbR hg hc] with m hmN hm₁ hmexp
    obtain ⟨he, hed⟩ := hdisc m hmN
    have herror : C * (x m ^ 3 + ((D.b : ℝ) ^ m) ^ (-c) * x m ^ 2) ≤ 2 * C * x m ^ 3 := by
      have h := mul_le_mul_of_nonneg_right (hmexp.trans (hsize m).1) (sq_nonneg (x m))
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) hC.le).trans_eq (by ring)
    exact ⟨four_stiffness_near hu₁ (hν m) (hx m).le hm₁ hC.le (hnear m),
      four_stiffness_step hu₁ (hν m) (hν (m + 1)) (hx m).le hm₁ hβ.le hC.le
        ((hincr m).2.trans herror),
      he, hed, (hincr m).1.trans herror⟩
  have hresult := htransfer x e θ y hx hxsmall hy hθ htail
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hresult
  refine ⟨m₀, fun m hm => ?_, four_asymptotic hbR hg hC hJ hxsize hrec ?_⟩
  · obtain ⟨hpos, hdec, hbound, _, _⟩ := hm₀ m hm
    exact ⟨hpos, hdec, hbound⟩
  · filter_upwards [hresult] with m hm using ⟨hm.1, hm.2.2.2⟩

end Phi44.Proofs
