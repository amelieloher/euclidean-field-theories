module

public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Model.Literal.GridRemaining

/-! Cell selection and remaining stiffness for PointHeatCellMoments (L7680). -/

public section

namespace SigmaModel.PointHeatCells

open Real

theorem containing_square {R ell : ℕ} [NeZero R] (x y : Site R R)
    (h : siteDist x y < ell) :
    ∃ o : Site R R, x ∈ square o ell ∧ y ∈ square o ell := by
  let a := (x.1 - y.1).valMinAbs
  let b := (x.2 - y.2).valMinAbs
  have ha : a.natAbs < ell := by unfold siteDist at h; dsimp [a]; omega
  have hb : b.natAbs < ell := by unfold siteDist at h; dsimp [b]; omega
  let o : Site R R := y + (((min a 0 : ℤ) : ZMod R), ((min b 0 : ℤ) : ZMod R))
  have hxy : x = y + ((a : ZMod R), (b : ZMod R)) := by
    apply Prod.ext <;> simp [a, b, ZMod.coe_valMinAbs, add_sub_cancel]
  refine ⟨o, ?_, ?_⟩
  · apply CostTuples.mem_square_coords.mpr
    refine ⟨a.toNat, by omega, b.toNat, by omega, ?_⟩
    rw [hxy]
    have h₁ : min a 0 + (a.toNat : ℤ) = a := by omega
    have h₂ : min b 0 + (b.toNat : ℤ) = b := by omega
    have ha' := congrArg (fun z : ℤ => (z : ZMod R)) h₁
    have hb' := congrArg (fun z : ℤ => (z : ZMod R)) h₂
    push_cast at ha' hb'
    apply Prod.ext <;> simp [CostTuples.squareCorner, o, add_assoc, ha', hb']
  · apply CostTuples.mem_square_coords.mpr
    refine ⟨(-a).toNat, by omega, (-b).toNat, by omega, ?_⟩
    have h₁ : min a 0 + ((-a).toNat : ℤ) = 0 := by omega
    have h₂ : min b 0 + ((-b).toNat : ℤ) = 0 := by omega
    have ha' := congrArg (fun z : ℤ => (z : ZMod R)) h₁
    have hb' := congrArg (fun z : ℤ => (z : ZMod R)) h₂
    push_cast at ha' hb'
    apply Prod.ext <;> simp [CostTuples.squareCorner, o, add_assoc, ha', hb']

theorem select_scale {L : ℕ} (hL : 2 ≤ L) {r : ℝ} (hr : 1 ≤ r) :
    ∃ j : ℕ, 4 * r ≤ (L : ℝ) ^ j ∧ (L : ℝ) ^ j < 4 * L * r := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (4 * r) hL'
  have h : ∃ j : ℕ, 4 * r ≤ (L : ℝ) ^ j := ⟨j, hj.le⟩
  let k := Nat.find h
  have hk := Nat.find_spec h
  change 4 * r ≤ (L : ℝ) ^ k at hk
  have hkpos : k ≠ 0 := by intro he; rw [he, pow_zero] at hk; linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
  have hmin : ¬ 4 * r ≤ (L : ℝ) ^ m :=
    Nat.find_min h (by change m < k; omega)
  refine ⟨k, hk, ?_⟩
  rw [hm, pow_succ]
  nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge hmin) (show 0 < (L : ℝ) by positivity)]

/-- On the branch above one the logarithmic length has a uniform positive slope. -/
theorem remaining_gap {n : ℕ} (hn : 3 ≤ n) {x y : ℝ}
    (hy : 1 ≤ y) (hxy : y ≤ x) :
    x - y ≤ ((n : ℝ) - 2) * (logLength n x - logLength n y) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hy' : 0 < y := by linarith
  have hx' : 0 < x := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos hx' hy')
  rw [log_div hx'.ne' hy'.ne', ← div_self hy'.ne', ← sub_div] at hlog
  have hlog' := hlog.trans (div_le_self (sub_nonneg.mpr hxy) hy)
  unfold logLength
  rw [← sub_div, mul_div_cancel₀ _ hd.ne']
  nlinarith [pi_gt_three, mul_nonneg (show 0 ≤ 2 * π - 2 by linarith [pi_gt_three])
    (sub_nonneg.mpr hxy)]

theorem select_cell_scale {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) {H : ℝ}
    (hH : 2 ≤ H) :
    ∃ D : ℝ, 0 < D ∧ ∀ {β r B : ℝ}, IsRemaining n β r B → H + D ≤ B →
      ∃ j, j ≤ gridTop n L H β ∧ 4 * r ≤ (L : ℝ) ^ j ∧
        (L : ℝ) ^ j < 4 * L * r ∧
        ∃ b, IsRemaining n β ((L : ℝ) ^ j) b ∧ B - D ≤ b ∧ b ≤ B := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (n : ℝ) - 2 := by linarith
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  let D := ((n : ℝ) - 2) * log (4 * L) + 1
  have hD : 0 < D := by
    have hl := log_pos (show 1 < 4 * (L : ℝ) by linarith)
    dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro β r B hrem hbig
  obtain ⟨j, hj, hj'⟩ := select_scale hL hrem.1
  have hbranch : (2 * π)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).2 (by linarith [pi_gt_three])
  have hlog : log ((L : ℝ) ^ j) - log r < log (4 * L) := by
    rw [← log_div (by positivity) (by linarith [hrem.1] : r ≠ 0)]
    exact log_lt_log (div_pos (pow_pos (by linarith : 0 < (L : ℝ)) _) (by linarith [hrem.1]))
      ((div_lt_iff₀ (by linarith [hrem.1] : 0 < r)).2 hj')
  have hgap := remaining_gap hn (show 1 ≤ B - D by linarith)
    (show B - D ≤ B by linarith)
  have hPhi : logLength n (B - D) ≤ logLength n β - log ((L : ℝ) ^ j) := by
    have he := hrem.2.2.2
    dsimp [D] at hgap
    nlinarith [mul_lt_mul_of_pos_left hlog hd]
  have hHphi : logLength n H ≤ logLength n (B - D) :=
    (logLength_strictMonoOn hn).monotoneOn (hbranch.trans (by linarith))
      (hbranch.trans (by linarith)) (by linarith)
  have hjN : j ≤ gridTop n L H β := by
    unfold gridTop
    apply Nat.le_floor
    apply (le_div_iff₀ (log_pos hL')).2
    rw [← log_pow]
    linarith
  obtain ⟨b, hb, hbH⟩ := GridRemaining.proof n hn L (by omega) H β
    (hbranch.trans (by linarith)) (by linarith [hrem.le hn]) j hjN
  refine ⟨j, hjN, hj, hj', b, hb, ?_, ?_⟩
  · apply (logLength_strictMonoOn hn).le_iff_le
      (hbranch.trans (by linarith)) hb.2.2.1 |>.mp
    rwa [hb.2.2.2]
  · apply (logLength_strictMonoOn hn).le_iff_le hb.2.2.1 hrem.2.2.1 |>.mp
    rw [hb.2.2.2, hrem.2.2.2]
    linarith [log_le_log (show 0 < r by linarith [hrem.1]) (show r ≤ (L : ℝ)^j by
      linarith [hrem.1])]

end SigmaModel.PointHeatCells
