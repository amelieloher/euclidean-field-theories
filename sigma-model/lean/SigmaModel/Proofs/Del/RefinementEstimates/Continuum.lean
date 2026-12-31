module

public import SigmaModel.Proofs.Del.RefinementEstimates.MeshSequence

/-!
# DelRefinementEstimates: comparison of nonadjacent meshes
P2:L4461–4466. The local slope bound uses disks of radius two and its coefficient
is therefore independent of the output radius.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del MeasureTheory

/-- Geometric factor for value increments. -/
@[expose] noncomputable def valueRate (L : ℕ) : ℝ := (L : ℝ)^(-(9/10 : ℝ))

/-- Geometric weight for the sum of squared gradient increments. -/
@[expose] noncomputable def gradientRate (L : ℕ) : ℝ := (L : ℝ)^(-(3/20 : ℝ))

theorem valueRate_mem {L : ℕ} (hL : 1 < L) : 0 < valueRate L ∧ valueRate L < 1 := by
  have h : (1 : ℝ) < L := by exact_mod_cast hL
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg h (by norm_num)⟩

theorem gradientRate_mem {L : ℕ} (hL : 1 < L) : 0 < gradientRate L ∧ gradientRate L < 1 := by
  have h : (1 : ℝ) < L := by exact_mod_cast hL
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg h (by norm_num)⟩

/-- Constants after summing the value and the directional derivative estimates. -/
@[expose] noncomputable def summedValue (L : ℕ) (B : ℝ) : ℝ := B/(1-valueRate L)

@[expose] noncomputable def summedGradient (L : ℕ) (d C B : ℝ) : ℝ :=
  2*(gradientConstant L d C B/(1-gradientRate L)^2)

@[expose] noncomputable def slopeConstant (L : ℕ) (C B : ℝ) : ℝ :=
  4*(16*Real.pi*(L : ℝ)^2+gradientConstant L 2 C B/(1-gradientRate L)^2)

private theorem disk_step {L k j : ℕ} (Q : MeshSequence) (hL : 1 < L)
    {rad d C B : ℝ} (hr : 0 ≤ rad) (hd : 0 ≤ d) (hd' : d ≤ rad+2)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hj : 1 ≤ j) (hk : j < k) (z : E2)
    (hz : ‖z‖+d+2 ≤ rad+5)
    (hside : ∀ l ≤ k, 1000*(rad+10)/meshSpacing L l < Q.side l)
    (hcurv : ∀ l, 1 ≤ l → l ≤ k → ∀ p : ℕ,
      (p : ℝ)*meshSpacing L l ≤ d+7 →
      Q.curvature L l z p ≤ C*meshSpacing L l^(4/5 : ℝ))
    (hval : ∀ l < k, ∀ w ∈ joinContDisk (rad+5),
      ‖Q.field L (l+1) w-Q.field L l w‖ ≤ B*meshSpacing L l^(9/10 : ℝ)) (i : Fin 2) :
    let e := fun w => ‖(fderiv ℝ (Q.field L (j+1)) w-fderiv ℝ (Q.field L j) w)
      (EuclideanSpace.single i 1)‖^2
    IntegrableOn e (Metric.closedBall z d) ∧
      (∫ w in Metric.closedBall z d, e w) ≤ gradientConstant L d C B*(gradientRate L^2)^j := by
  have hL₁ : 1 ≤ L := by omega
  have hL₀ : 0 < L := by omega
  have he : meshSpacing L j^(3/10 : ℝ) = (gradientRate L^2)^j := by
    exact by
      convert meshSpacing_rpow_sq hL₀ j (3/20 : ℝ) using 2 <;> norm_num [gradientRate]
  have bounds l (hl : l ∈ ({j,j+1} : Finset ℕ)) : 1 ≤ l ∧ l ≤ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> omega
  have hp l : (Nat.ceil ((d+6)/meshSpacing L l) : ℝ)*meshSpacing L l ≤ d+7 := by
    have ht := stencil_radius (j := l) hL₁ (show 0 ≤ d+6 by linarith)
    linarith only [ht]
  rw [← he]
  refine Q.gradient_step hL₁ hd hC hB z ?_ ?_ ?_ i
  · intro l hl
    have H := hside l (bounds l hl).2
    have hh := meshSpacing_pos hL₀ l
    have hbig := (div_lt_iff₀ hh).mp H
    exact_mod_cast (show 2*(Nat.ceil ((d+6)/meshSpacing L l) : ℝ) < Q.side l by
      apply lt_of_mul_lt_mul_right _ hh.le
      nlinarith only [hp l, hbig, hd', hr])
  · intro l hl
    exact hcurv l (bounds l hl).1 (bounds l hl).2 _ (hp l)
  · intro w hw
    have hw' : dist w z ≤ d+2 := hw
    have htri := dist_triangle w z (0 : E2)
    rw [dist_zero_right, dist_zero_right] at htri
    exact hval j hk w (by
      change dist w (0 : E2) ≤ rad+5
      rw [dist_zero_right]
      linarith only [htri, hw', hz])

/-- Sum the gradients on the full disk and the slope energy on every radius-two disk. -/
theorem MeshSequence.continuum (Q : MeshSequence) {L j k : ℕ} (hL : 1 < L)
    {rad C C' B : ℝ} (hrad : 0 ≤ rad) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hB : 0 ≤ B)
    (hj : 1 ≤ j) (hjk : j ≤ k)
    (hside : ∀ l ≤ k, 1000*(rad+10)/meshSpacing L l < Q.side l)
    (hcurv : ∀ l, 1 ≤ l → l ≤ k → ∀ p : ℕ,
      (p : ℝ)*meshSpacing L l ≤ rad+8 →
      Q.curvature L l 0 p ≤ C*meshSpacing L l^(4/5 : ℝ))
    (hcurv' : ∀ l, 1 ≤ l → l ≤ k → ∀ z ∈ joinContDisk (rad+1), ∀ p : ℕ,
      (p : ℝ)*meshSpacing L l ≤ 9 →
      Q.curvature L l z p ≤ C'*meshSpacing L l^(4/5 : ℝ))
    (hval : ∀ l < k, ∀ w ∈ joinContDisk (rad+5),
      ‖Q.field L (l+1) w-Q.field L l w‖ ≤ B*meshSpacing L l^(9/10 : ℝ)) :
    SlopeBound (rad+1) (slopeConstant L C' B) (Q.field L j) ∧
    gradDistanceSq (rad+1) (Q.field L k) (Q.field L j) ≤
      summedGradient L (rad+1) C B*meshSpacing L j^(3/10 : ℝ) ∧
    ∀ w ∈ joinContDisk (rad+1),
      ‖Q.field L k w-Q.field L j w‖ ≤ summedValue L B*meshSpacing L j^(9/10 : ℝ) := by
  have hL₀ : 0 < L := by omega
  obtain ⟨hq, hq₁⟩ := valueRate_mem hL
  obtain ⟨ht, ht₁⟩ := gradientRate_mem hL
  have hG {d C₀ : ℝ} (hC₀ : 0 ≤ C₀) : 0 ≤ gradientConstant L d C₀ B := by
    unfold gradientConstant
    positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold slopeConstant
    apply slope_total ht ht₁ (hG hC') _ hj
    · intro z _ i
      have H := base_directional_energy (meshSpacing_pos hL₀ 1) (Q.origin 1) (Q.spin 1) z i
      rw [meshSpacing_inv, pow_one] at H
      exact H
    · intro l hl hl' z hz i
      have hz' : ‖z‖ ≤ rad+1 := by
        simpa only [joinContDisk, Metric.mem_closedBall, dist_zero_right] using hz
      exact disk_step Q hL hrad (by norm_num) (by linarith) hC' hB hl (hl'.trans_le hjk) z
        (by linarith) hside (fun l h₁ hk p hp => hcurv' l h₁ hk z hz p (by linarith)) hval i
  · have H := gradient_total ht ht₁ (hG (d := rad+1) hC) (Q.field L) hjk
      (fun l hl hk i => disk_step Q hL hrad (by linarith) (by linarith) hC hB
        (hj.trans hl) hk 0 (by rw [norm_zero]; linarith) hside
        (fun l h₁ hk p hp => hcurv l h₁ hk p (by linarith)) hval i)
    have he : meshSpacing L j^(3/10 : ℝ) = (gradientRate L^2)^j :=
      by
      convert meshSpacing_rpow_sq hL₀ j (3/20 : ℝ) using 2 <;> norm_num [gradientRate]
    unfold summedGradient
    rw [he]
    exact H.trans_eq (by ring)
  · intro w hw
    have hw' : w ∈ joinContDisk (rad+5) :=
      (show dist w (0 : E2) ≤ rad+1 from hw).trans (by linarith)
    rw [meshSpacing_rpow hL₀]
    exact telescope_values (fun l => Q.field L l w) hq hq₁ hB hjk
      (fun l _ hl => by simpa only [valueRate, meshSpacing_rpow hL₀] using hval l hl w hw')

end SigmaModel.DelRefinementEstimates
