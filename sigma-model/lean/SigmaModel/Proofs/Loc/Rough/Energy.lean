module

public import SigmaModel.Defs.Step.Prefix
import SigmaModel.Proofs.Drift.FiniteSide.Alignment
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! The bare and observed kinetic bounds for `LocRoughMoment` (L2767, L2789–L2797). -/

public section

namespace SigmaModel.LocRough

open Classical LocSiteSums

variable {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
variable {n L : ℕ} [NeZero L] {φ : ℝ → ℝ} {S : StepGeometry} {C : ℝ}

theorem surrogate_le_quadratic (hv : S.IsValid φ L C) (hc : S.c₀ ≤ 1)
    {u r : ℝ} (hr : 0 ≤ r) : surrogate S.c₀ S.dStar u r ≤ r ^ 2 / 2 := by
  unfold surrogate
  split_ifs with h
  · nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg r)]
  · have hd : S.dStar ≤ 1 / 2 := by linarith [hv.pos.2.1]
    calc
      _ ≤ S.dStar * r * r := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_of_not_ge h) hv.pos.1.le) hr
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg r)]

theorem bare_energy_eq (q : Config G n) (b : ℝ) :
    periodEnergy T.proj b q = ∑ e : EdgeOf G, b / 2 * ‖T.diff q e‖ ^ 2 := by
  have h :
      ∑ e : EdgeOf G, b / 2 * ‖T.diff q e‖ ^ 2 =
        ∑ x : G, ∑ j : Fin 2, b / 2 * ‖T.diff q (x, j)‖ ^ 2 :=
    Fintype.sum_prod_type _
  rw [h, Finset.sum_comm]
  simp only [periodEnergy, Periods.diff, Periods.tip, Periods.step, Bg.latticeStep, unitStep,
    norm_sub_rev]

theorem bare_test_le_energy (hv : S.IsValid φ L C) (hc : S.c₀ ≤ 1)
    {b u : ℝ} (hb : 0 ≤ b) (q : Config G n) :
    b * (∑ e : EdgeOf G, surrogate S.c₀ S.dStar u ‖T.diff q e‖) ≤
      periodEnergy T.proj b q := by
  rw [bare_energy_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ =>
    (mul_le_mul_of_nonneg_left (surrogate_le_quadratic hv hc (norm_nonneg _)) hb).trans_eq
      (by ring)

private theorem root_le_of_plane_chords (hv : S.IsValid φ L C) (i : ℕ)
    (q : Config (Site 0 0) n) (e : Bond 0) {r : ℝ} (hr : 0 ≤ r)
    (hq : ∀ f, ‖bondDiff q f‖ ≤ r) : ‖S.apply i (bondDiff q) e‖ ≤ C * r := by
  let f (y : Site 0 0) := ∑ ν, S.edge i y e.2 ν • bondDiff q (e.1 + y, ν)
  have h (A : Finset (Site 0 0)) : ∑ y ∈ A, ‖f y‖ ≤ C * r := by
    calc
      _ ≤ (∑ y ∈ A, ∑ ν, |S.edge i y e.2 ν| *
          Real.exp (2 / S.rStar * siteDist y 0)) * r := by
        simp only [Finset.sum_mul]
        refine Finset.sum_le_sum fun y _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun ν _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)).trans ?_
        have hR := hv.pos.2.2
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))) hr
      _ ≤ _ := mul_le_mul_of_nonneg_right (hv.bound i e.2 A) hr
  have hs := summable_of_sum_le (fun y => norm_nonneg (f y)) h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le h)

private theorem scaled_chord_sq_le {b : ℝ} (hb : 1 ≤ b) :
    b * ((2 * b)⁻¹) ^ 2 ≤ 1 := by
  have hp : 0 < 2 * b := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_one (pow_pos hp _)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b by positivity)]

theorem bare_energy_on_cap (q : Config G n) {b : ℝ} (hb : 1 ≤ b)
    (hq : ∀ e, ‖T.diff q e‖ ≤ (2 * b)⁻¹) :
    periodEnergy T.proj b q ≤ Fintype.card G := by
  rw [bare_energy_eq]
  calc
    _ ≤ ∑ _ : EdgeOf G, (1 / 2 : ℝ) := Finset.sum_le_sum fun e _ => by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hq e) 2)
        (show 0 ≤ b by positivity)
      linarith [scaled_chord_sq_le hb]
    _ = _ := by simp [EdgeOf, Fintype.card_prod]

theorem kinetic_ge_test (q : Config G n) (S : StepGeometry) (i : ℕ) (u : ℝ) :
    (∑ e : EdgeOf G, surrogate S.c₀ S.dStar u ‖T.diff q e‖) ≤ T.energy S i u q := by
  unfold Periods.energy
  refine Finset.sum_le_sum fun e _ => le_add_of_nonneg_right (mul_nonneg ?_ (by positivity))
  unfold Periods.mask
  split <;> norm_num

theorem kinetic_on_cap (hv : S.IsValid φ L C) (hc : S.c₀ ≤ 1)
    (q : Config G n) (i : ℕ) {b u : ℝ} (hb : 1 ≤ b) (hu : (2 * b)⁻¹ ≤ u)
    (hq : ∀ e, ‖T.diff q e‖ ≤ (2 * b)⁻¹) :
    b * T.energy S i u q ≤ (1 + C ^ 2) * Fintype.card G := by
  let r := (2 * b)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hC : 0 ≤ C := by simpa using hv.bound 0 0 ∅
  have hplane (f : Bond 0) : ‖bondDiff (T.extend q) f‖ ≤ r := by
    rw [DriftFiniteSide.extended_bondDiff]
    exact hq _
  rw [Periods.energy, Finset.mul_sum]
  calc
    _ ≤ ∑ _ : EdgeOf G, (1 + C ^ 2) / 2 := Finset.sum_le_sum fun e _ => by
      have hs := pow_le_pow_left₀ (norm_nonneg _) (hq e) 2
      change ‖T.diff q e‖ ^ 2 ≤ r ^ 2 at hs
      have ht := pow_le_pow_left₀ (norm_nonneg _)
        (root_le_of_plane_chords hv i _ (T.liftBond e) hr hplane) 2
      have hb' : 0 ≤ b := by positivity
      have hcv : S.c₀ * ‖T.diff q e‖ ^ 2 ≤ r ^ 2 := by
        exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (by simpa only [one_mul] using hs)
      have hf : b * (r ^ 2 + (C * r) ^ 2) ≤ 1 + C ^ 2 := by
        have h := mul_le_mul_of_nonneg_right (scaled_chord_sq_le hb)
          (show 0 ≤ 1 + C ^ 2 by positivity)
        dsimp [r] at *
        convert h using 1 <;> ring
      have hm : T.mask S.rStar u q e ≤ 1 := by
        unfold Periods.mask
        split <;> norm_num
      have hm' :
          T.mask S.rStar u q e * (‖S.apply i (bondDiff (T.extend q)) (T.liftBond e)‖ ^ 2 / 2) ≤
            (C * r) ^ 2 / 2 :=
        (mul_le_mul_of_nonneg_right hm (by positivity)).trans (by
          simpa only [one_mul] using div_le_div_of_nonneg_right ht (by norm_num : (0 : ℝ) ≤ 2))
      rw [surrogate, ite_eq_left ((hq e).trans hu)]
      have hs' := add_le_add (div_le_div_of_nonneg_right hcv (by norm_num : (0 : ℝ) ≤ 2)) hm'
      exact (mul_le_mul_of_nonneg_left hs' hb').trans (by linarith)
    _ = _ := by simp [EdgeOf, Fintype.card_prod]; ring

end SigmaModel.LocRough
