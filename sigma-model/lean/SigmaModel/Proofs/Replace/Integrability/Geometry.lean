module

public import SigmaModel.Defs.Replace.Energy

/-! Square cardinalities and cutoff support for P2:L1351–1363. -/

public section

namespace SigmaModel.Replace.Integrability

open SigmaModel.Compact

noncomputable section

theorem ball_card_le {R : ℕ} (x : Site R R) (r : ℕ) :
    (ball x r).card ≤ (2*r+1)^2 := by
  unfold ball square
  exact Finset.card_image_le.trans (by simp [Finset.card_product, pow_two])

theorem insideBonds_card_le {R : ℕ} (x : Site R R) {t : ℝ} (ht : 1 ≤ t) :
    ((insideBonds (ball x (radius t))).card : ℝ) ≤ 18*t^2 := by
  have h : (insideBonds (ball x (radius t))).card ≤ (2*radius t+1)^2*2 := by
    unfold insideBonds
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product]
    simpa using Nat.mul_le_mul_right 2 (ball_card_le x (radius t))
  have h' : ((insideBonds (ball x (radius t))).card : ℝ) ≤
      (2*(radius t:ℝ)+1)^2*2 := by
    exact_mod_cast h
  have hr : (radius t:ℝ) ≤ t := Nat.floor_le (by linarith)
  calc
    _ ≤ (2*(radius t:ℝ)+1)^2*2 := h'
    _ ≤ (3*t)^2*2 := by
      gcongr
      linarith
    _ = _ := by ring

private theorem abs_coord_bound {R : ℕ} [NeZero R] (a b : ZMod R)
    (r j : ℕ) (hj : j < 2*r+1) (hb : b = a - (r:ZMod R) + (j:ZMod R)) :
    (a-b).valMinAbs.natAbs ≤ r := by
  have he : a-b = Int.cast (R := ZMod R) ((r:ℤ)-j) := by
    rw [hb]
    push_cast
    ring
  have h := ZMod.natAbs_min_of_le_div_two R _ ((r:ℤ)-j)
    ((ZMod.coe_valMinAbs (a-b)).trans he) (ZMod.natAbs_valMinAbs_le _)
  exact h.trans (by omega)

theorem mem_ball_coord_bound {R : ℕ} [NeZero R] (x y : Site R R) (r : ℕ)
    (hy : y ∈ ball x r) :
    (x.1-y.1).valMinAbs.natAbs ≤ r ∧ (x.2-y.2).valMinAbs.natAbs ≤ r := by
  obtain ⟨⟨j,k⟩, hjk, rfl⟩ := Finset.mem_image.mp hy
  have hj := Finset.mem_range.mp (Finset.mem_product.mp hjk).1
  have hk := Finset.mem_range.mp (Finset.mem_product.mp hjk).2
  exact ⟨abs_coord_bound _ _ r j hj rfl, abs_coord_bound _ _ r k hk rfl⟩

theorem cutoff_eq_one_on_small_ball {R : ℕ} [NeZero R] (x y : Site R R)
    (l m : ℝ) (hl : 0 < l) (hm : 16 ≤ m)
    (hy : y ∈ ball x (radius (l/m))) : cutoff x y l = 1 := by
  obtain ⟨h₁,h₂⟩ := mem_ball_coord_bound x y _ hy
  have hr : (radius (l/m):ℝ) ≤ l/m := Nat.floor_le (by positivity)
  have hmax : (↑(max (x.1-y.1).valMinAbs.natAbs
      (x.2-y.2).valMinAbs.natAbs) : ℝ) ≤ l/m :=
    (Nat.cast_le.mpr (max_le h₁ h₂)).trans hr
  have hsmall : l/m ≤ l/8 := by
    apply div_le_div_of_nonneg_left hl.le (by norm_num)
    linarith
  have hd : 8 * (↑(max (x.1-y.1).valMinAbs.natAbs
      (x.2-y.2).valMinAbs.natAbs) : ℝ) / l ≤ 1 := by
    apply (div_le_iff₀ hl).2
    linarith
  unfold cutoff
  dsimp only
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem localizedGradient_support {R : ℕ} (x : Site R R) (v : Site R R → Amb 3)
    (lam l : ℝ) (hl : 0 < l) (i : Fin 2) (y : Site R R)
    (hy : localizedGradient lam l x v i y ≠ 0) :
    (y.1-x.1).valMinAbs.natAbs ≤ radius (l/4) ∧
    (y.2-x.2).valMinAbs.natAbs ≤ radius (l/4) := by
  have hc : cutoff x y l ≠ 0 := by
    intro h
    exact hy (by simp [localizedGradient, h])
  have hd : 0 < 2-8*(↑(max (x.1-y.1).valMinAbs.natAbs
    (x.2-y.2).valMinAbs.natAbs) : ℝ)/l := by
    by_contra! hn
    apply hc
    unfold cutoff
    dsimp only
    exact max_eq_left ((min_le_right _ _).trans hn)
  have hmax : (↑(max (x.1-y.1).valMinAbs.natAbs
      (x.2-y.2).valMinAbs.natAbs) : ℝ) ≤ l/4 := by
    have h := (div_lt_iff₀ hl).mp (show 8 * (↑(max (x.1-y.1).valMinAbs.natAbs
      (x.2-y.2).valMinAbs.natAbs) : ℝ) / l < 2 by linarith)
    linarith
  have hh := Nat.le_floor hmax
  unfold radius
  rw [← ZMod.natAbs_valMinAbs_neg (x.1-y.1), ← ZMod.natAbs_valMinAbs_neg (x.2-y.2)] at hh
  rw [neg_sub, neg_sub] at hh
  exact max_le_iff.mp hh
