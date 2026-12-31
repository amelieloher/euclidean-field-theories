module

public import SigmaModel.Proofs.Bg.Lattice.InverseSqrt.TaylorComplex

/-! # LiftTaylorTails and LiftTaylorEvaluation
Cauchy bounds, series evaluation and the lower covariance bound at L3952–L3956.
-/

public section

open Metric

namespace SigmaModel.Bg

open LiftTaylor

private theorem disk_heatRoot {m S t : ℝ} (h : S < m) (ht : 0 ≤ t) :
    DifferentiableOn ℂ (heatRoot t) (closedBall (m : ℂ) S) := by
  intro z hz
  exact (heatRoot_differentiableAt ht ((sub_pos.mpr h).trans_le
    (re_ge_of_closedBall hz))).differentiableWithinAt

private theorem disk_inv {m S : ℝ} (h : S < m) :
    DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (closedBall (m : ℂ) S) := by
  intro z hz
  have hp : 0 < z.re := (sub_pos.mpr h).trans_le (re_ge_of_closedBall hz)
  have hz' : z ≠ 0 := by rintro rfl; simp at hp
  exact (differentiableAt_id.inv hz').differentiableWithinAt

private theorem shifted_geom_summable (r : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    Summable (fun k : ℕ => (k + 1 : ℝ) ^ r * s ^ k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one r
    (show ‖s‖ < 1 by simpa only [Real.norm_of_nonneg hs.le] using hs')
  refine (((summable_nat_add_iff 1).2 h).mul_right s⁻¹).congr fun k => ?_
  rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hs.ne',
    mul_one]

private theorem weighted_coeff_tail {R S q ρ M W : ℝ} {f : ℝ → ℝ} {m : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hq : q = R / S) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hM : 0 ≤ M) (r : ℕ)
    (hpoly : ∀ k : ℕ, (k + 1 : ℝ) ^ r * (q / ρ) ^ k ≤ W)
    (hcoef : ∀ k : ℕ, |liftTaylorCoeff f m k| ≤ M / S ^ k) (N : ℕ) :
    let u := fun k : ℕ => (k + 1 : ℝ) ^ r * |liftTaylorCoeff f m k| * R ^ k
    Summable u ∧ (∑' k : ℕ, u (N + 1 + k)) ≤ W / (1 - ρ) * ρ ^ (N + 1) * M := by
  intro u
  have hge := hasSum_geometric_of_lt_one hρ.le hρ'
  have hu (k : ℕ) : 0 ≤ u k := by
    dsimp only [u]
    positivity
  have hbound (k : ℕ) : u k ≤ (W * M) * ρ ^ k := calc
    _ ≤ (k + 1 : ℝ) ^ r * (M / S ^ k) * R ^ k := by
      dsimp only [u]
      gcongr
      exact hcoef k
    _ = ((k + 1 : ℝ) ^ r * (q / ρ) ^ k) * M * ρ ^ k := by
      rw [hq, div_pow, div_pow]
      have hSn : S ^ k ≠ 0 := pow_ne_zero _ hS.ne'
      have hρn : ρ ^ k ≠ 0 := pow_ne_zero _ hρ.ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpoly k) hM)
      (pow_nonneg hρ.le _)
  have hh := hge.mul_left (W * M)
  have huS : Summable u := .of_nonneg_of_le hu hbound hh.summable
  refine ⟨huS, ?_⟩
  have hg := hge.mul_left (W * M * ρ ^ (N + 1))
  have hs : Summable (fun k : ℕ => u (N + 1 + k)) := by
    simpa only [Nat.add_comm (N + 1)] using (summable_nat_add_iff (N + 1)).2 huS
  calc
    _ ≤ ∑' k : ℕ, (W * M * ρ ^ (N + 1)) * ρ ^ k :=
      hs.tsum_le_tsum (fun k => by simpa only [pow_add, mul_assoc] using hbound (N + 1 + k))
        hg.summable
    _ = _ := by rw [hg.tsum_eq]; ring

theorem LiftTaylorTails.proof : LiftTaylorTails.Stmt := by
  intro c C hc hcC
  let m := (C + c) / 2
  let D := (C - c) / 2
  let R := m - c / 2
  let S := m - c / 4
  let b := m - S
  have hm : 0 < m := by dsimp [m]; linarith
  have hDR : D < R := by dsimp [D, R, m]; linarith
  have hR : 0 < R := (show 0 ≤ D by dsimp [D]; linarith).trans_lt hDR
  have hRS : R < S := by dsimp [R, S]; linarith
  have hSm : S < m := by dsimp [S]; linarith
  have hS := hR.trans hRS
  have hb : 0 < b := sub_pos.mpr hSm
  let q := R / S
  have hq : 0 < q := div_pos hR hS
  have hq' : q < 1 := (div_lt_one hS).2 hRS
  let ρ := (1 + q) / 2
  have hqρ : q < ρ := by dsimp [ρ]; linarith
  have hρ : 0 < ρ := hq.trans hqρ
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  refine ⟨R, b, ρ, hDR, hRS.trans hSm, hb, hρ, hρ', ?_⟩
  intro r
  let v (k : ℕ) := (k + 1 : ℝ) ^ r * (q / ρ) ^ k
  have hv := shifted_geom_summable r (div_pos hq hρ) ((div_lt_one hρ).2 hqρ)
  have hv0 (k : ℕ) : 0 ≤ v k := by dsimp [v]; positivity
  let W := (∑' k : ℕ, v k) + 1
  have hW : 0 < W := by
    have hvSum : 0 ≤ ∑' k : ℕ, v k := tsum_nonneg hv0
    dsimp only [W]
    linarith only [hvSum]
  have hpoly (k : ℕ) : v k ≤ W := by
    have hs := hv.sum_le_tsum {k} (fun j _ => hv0 j)
    simpa only [Finset.sum_singleton] using hs.trans (le_add_of_nonneg_right zero_le_one)
  let A := max 2 (Real.sqrt (2 / b))
  let K := W / (1 - ρ) * max 1 (max A b⁻¹)
  have hKbase : 0 < W / (1 - ρ) := div_pos hW (sub_pos.mpr hρ')
  have hK : 0 < K := mul_pos hKbase (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨K, hK, ?_⟩
  intro t ht N
  have hrez (z : ℂ) (hz : z ∈ sphere (m : ℂ) S) : b ≤ z.re :=
    re_ge_of_closedBall (sphere_subset_closedBall hz)
  have hF := weighted_coeff_tail hR hS rfl hρ hρ' (Real.exp_pos (-b * t)).le r hpoly
    (fun k => coefficient_bound hm hS (heatExp_differentiable t).differentiableOn
      (fun x _ => by rw [heatExp_ofReal])
      (fun z hz => heatExp_norm_le ht (hrez z hz)) k) N
  have hmin : 0 ≤ min (Real.sqrt t) 1 := le_min (Real.sqrt_nonneg _) zero_le_one
  have hA : 0 ≤ A := zero_le_two.trans (le_max_left _ _)
  have hB := weighted_coeff_tail hR hS rfl hρ hρ' (mul_nonneg hA hmin) r hpoly
    (fun k => coefficient_bound hm hS (disk_heatRoot hSm ht)
      (fun x hx => by rw [heatRoot_ofReal ht hx])
      (fun z hz => heatRoot_norm_le ht hb (hrez z hz)) k) N
  have hJ := weighted_coeff_tail hR hS rfl hρ hρ' (inv_nonneg.mpr hb.le) r hpoly
    (fun k => coefficient_bound hm hS (disk_inv hSm)
      (fun x _ => by rw [← Complex.ofReal_inv])
      (fun z hz => by
        rw [norm_inv]
        exact inv_anti₀ hb ((hrez z hz).trans ((le_abs_self _).trans
          (Complex.abs_re_le_norm z)))) k) N
  refine ⟨⟨hF.1, hB.1, hJ.1⟩, hF.2.trans ?_, hB.2.trans ?_, hJ.2.trans ?_⟩
  · have h := mul_le_mul_of_nonneg_left (le_max_left 1 (max A b⁻¹)) hKbase.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (pow_nonneg hρ.le _)) (Real.exp_pos _).le
  · calc
      _ = (W / (1 - ρ) * A) * ρ ^ (N + 1) * min (Real.sqrt t) 1 := by ring
      _ ≤ _ := by
        gcongr
        exact mul_le_mul_of_nonneg_left ((le_max_left A b⁻¹).trans (le_max_right 1 _)) hKbase.le
  · calc
      _ = (W / (1 - ρ) * b⁻¹) * ρ ^ (N + 1) := by ring
      _ ≤ _ := by
        gcongr
        exact mul_le_mul_of_nonneg_left ((le_max_right A b⁻¹).trans (le_max_right 1 _)) hKbase.le

private theorem heatRoot_lower {C t x : ℝ} (hx : 0 < x) (hxC : x ≤ C) (ht : 0 ≤ t) :
    Real.sqrt (2 / (1 + 2 * C)) * min (Real.sqrt t) 1 ≤ liftHeatRoot t x := by
  have hC := hx.trans_le hxC
  have htx : 0 ≤ 2 * t * x := by positivity
  have hexp : Real.exp (-2 * t * x) ≤ (1 + 2 * t * x)⁻¹ := by
    rw [show -2 * t * x = -(2 * t * x) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) (Real.add_one_le_exp _ |>.trans_eq' (by ring))
  have hnum : 2 * t / (1 + 2 * t * x) ≤ (1 - Real.exp (-2 * t * x)) / x := by
    refine le_trans ?_ (div_le_div_of_nonneg_right (sub_le_sub_left hexp 1) hx.le)
    have hden : 0 < 1 + 2 * t * x := by positivity
    field_simp
    linarith only
  have hfrac : 2 / (1 + 2 * C) * min t 1 ≤ 2 * t / (1 + 2 * t * x) := by
    have htC : 0 ≤ t * (C - x) := mul_nonneg ht (sub_nonneg.mpr hxC)
    rcases le_or_gt t 1 with ht' | ht'
    · rw [min_eq_left ht']
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith only [htC, mul_nonneg hC.le (sub_nonneg.mpr ht')])
    · rw [min_eq_right ht'.le, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [htC, ht']
  have h := Real.sqrt_le_sqrt (hfrac.trans hnum)
  have hmin : Real.sqrt (min t 1) = min (Real.sqrt t) 1 := by
    rcases le_or_gt t 1 with hle | hgt
    · rw [min_eq_left hle, min_eq_left (by simpa using Real.sqrt_le_sqrt hle)]
    · rw [min_eq_right hgt.le, min_eq_right (by simpa using Real.sqrt_le_sqrt hgt.le),
        Real.sqrt_one]
  rw [Real.sqrt_mul (by positivity), hmin] at h
  exact h

theorem LiftTaylorEvaluation.proof : LiftTaylorEvaluation.Stmt := by
  intro c C hc hcC
  obtain ⟨R, b, ρ, hR, hRm, hb, hρ, hρ', htail⟩ := LiftTaylorTails.proof c C hc hcC
  obtain ⟨K, hK, hKtail⟩ := htail 0
  let η := Real.sqrt (2 / (1 + 2 * C)) / 2
  have hC := hc.trans_le hcC
  have hη : 0 < η := div_pos (Real.sqrt_pos.2 (by positivity)) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (div_pos hη hK) hρ'
  refine ⟨η, hη, N₀, ?_⟩
  intro t x ht hx hxC m a F B J
  have hm : 0 < m := by dsimp [m]; linarith
  have hR0 : 0 < R := (show 0 ≤ (C - c) / 2 by linarith).trans_lt hR
  have hx0 := hc.trans_le hx
  have hd : |x - m| < R :=
    (abs_le.mpr ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩ :
      |x - m| ≤ (C - c) / 2).trans_lt hR
  have hF : HasSum (a F) (F x) := hasSum_of_extension hm hx0 hR0 hd
    (heatExp_differentiable t).differentiableOn (fun y _ => by rw [heatExp_ofReal]; rfl)
  have hB : HasSum (a B) (B x) := hasSum_of_extension hm hx0 hR0 hd
    (disk_heatRoot hRm ht) (fun y hy => by rw [heatRoot_ofReal ht hy]; rfl)
  have hJ : HasSum (a J) (J x) := hasSum_of_extension hm hx0 hR0 hd
    (disk_inv hRm) (fun y _ => by rw [← Complex.ofReal_inv]; rfl)
  let T := min (Real.sqrt t) 1
  have hT : 0 ≤ T := le_min (Real.sqrt_nonneg _) zero_le_one
  have hlower : 2 * η * T ≤ B x := by
    rw [show 2 * η = Real.sqrt (2 / (1 + 2 * C)) by dsimp only [η]; ring]
    exact heatRoot_lower hx0 hxC ht
  refine ⟨hF, hB, hJ, ?_, ?_⟩
  · linarith only [hlower, mul_nonneg hη.le hT]
  · intro N hN
    let u (k : ℕ) := |liftTaylorCoeff B m k| * R ^ k
    have htailB : (∑' k : ℕ, u (N + 1 + k)) ≤ K * ρ ^ (N + 1) * T := by
      simpa only [pow_zero, one_mul] using (hKtail t ht N).2.2.1
    have hs : Summable u := by simpa only [pow_zero, one_mul] using (hKtail t ht N).1.2.1
    have hs' : Summable (fun k => u (k + (N + 1))) := (summable_nat_add_iff _).2 hs
    have hrem : |B x - ∑ k ∈ Finset.range (N + 1), a B k| ≤ K * ρ ^ (N + 1) * T := by
      refine (HasSum.norm_le_of_bounded ((hasSum_nat_add_iff' _).mpr hB)
        hs'.hasSum (fun k => ?_)).trans ?_
      · dsimp only [u, a]
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd.le _) (abs_nonneg _)
      · simpa only [Nat.add_comm (N + 1)] using htailB
    have hrate : K * ρ ^ (N + 1) ≤ η := calc
      _ ≤ K * ρ ^ N₀ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ.le hρ'.le (hN.trans (Nat.le_succ _))) hK.le
      _ = ρ ^ N₀ * K := mul_comm _ _
      _ ≤ η := (lt_div_iff₀ hK).mp hN₀ |>.le
    have hsmall := hrem.trans (mul_le_mul_of_nonneg_right hrate hT)
    linarith only [hlower, (abs_le.mp hsmall).2]

end SigmaModel.Bg
