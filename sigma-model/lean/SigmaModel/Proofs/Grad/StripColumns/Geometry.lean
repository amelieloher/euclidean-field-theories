module

public import SigmaModel.Statements.Grad.WeightParts
public import SigmaModel.Proofs.Stiff.GridStrip.BlockWeight
public import SigmaModel.Proofs.Pred.Distance.CutGeometry
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
public import SigmaModel.Proofs.Pred.Divergence.Strip

/-!
# Geometry for `GradStripColumns` (P2:L3253–3263)
The shift `a_Y` between a cut grid and the equal reference grid aligned at the block `Y`, the
weight `ψ' = (1 + u)^(-1/2)` of the distance to the cuts, and comparison of block indices.
-/

public section

namespace SigmaModel.GradStripColumns

open Compact SigmaModel.Pred SigmaModel.Stiff SigmaModel.Grad

/-- The shift `a_Y` of the reference grid which aligns it with `g` at the block `Y`. -/
@[expose] noncomputable def shift (g : Grid) (Y : Lattice) : Lattice := blockStart g Y - g.L • Y

/-- One coordinate of the shift. -/
@[expose] noncomputable def offset (g : Grid) (m : ℤ) : ℤ := GridStrip.start g m - g.L * m

theorem shift_apply (g : Grid) (Y : Lattice) (j : Fin 2) : shift g Y j = offset g (Y j) := by
  simp only [shift, Pi.sub_apply, GridStrip.blockStart_apply, offset, nsmul_eq_mul,
    Pi.mul_apply, Pi.natCast_apply]

private theorem offset_succ {g : Grid} (hg : g.Legal) (m : ℤ) :
    offset g (m + 1) = offset g m +
      if (m % (g.coarse : ℤ)).toNat < g.remainder then 1 else 0 := by
  unfold offset
  rw [GridStrip.start_add_one hg]
  unfold GridStrip.wd Grid.width
  split <;> push_cast <;> ring

private theorem offset_mono {g : Grid} (hg : g.Legal) {m m' : ℤ} (h : m ≤ m') :
    0 ≤ offset g m' - offset g m ∧ offset g m' - offset g m ≤ m' - m := by
  induction m', h using Int.leInduction with
  | base => simp
  | succ k _ ih =>
    rw [offset_succ hg]
    split <;> omega

theorem abs_offset_sub_le {g : Grid} (hg : g.Legal) (m m' : ℤ) :
    |offset g m - offset g m'| ≤ |m - m'| := by
  rcases le_total m m' with h | h
  · have := offset_mono hg h
    rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact this.2
  · have := offset_mono hg h
    rw [abs_of_nonneg this.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact this.2

private theorem offset_const {g : Grid} (hg : g.Legal) {m m' : ℤ} (h : m ≤ m')
    (hk : ∀ k, m ≤ k → k < m' → ¬ (k % (g.coarse : ℤ)).toNat < g.remainder) :
    offset g m' = offset g m := by
  induction m', h using Int.leInduction with
  | base => rfl
  | succ n hn ih =>
    rw [offset_succ hg, ite_eq_right (hk n hn (by omega)), add_zero]
    exact ih fun k h1 h2 => hk k h1 (by omega)

theorem stepNorm_shift_sub_le {g : Grid} (hg : g.Legal) (Y Z : Lattice) :
    stepNorm (shift g Z - shift g Y) ≤ stepNorm (Y - Z) := by
  have h (j : Fin 2) : ((shift g Z - shift g Y) j).natAbs ≤ ((Y - Z) j).natAbs := by
    have := abs_offset_sub_le hg (Z j) (Y j)
    rw [abs_sub_comm (Z j)] at this
    simp only [Pi.sub_apply, shift_apply]
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  exact Nat.add_le_add (h 0) (h 1)

/-- A nonzero shift means that an enlarged interval lies between the blocks. -/
theorem cutDistance_of_shift_ne {g : Grid} (hg : g.Legal) {Y Z : Lattice}
    (h : shift g Y ≠ shift g Z) :
    cutDistance ((Periods.square g.coarse g.coarse).proj Y) ≤ stepNorm (Y - Z) + g.L := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  rw [shift_apply, shift_apply] at hj
  have hc : (0 : ℤ) < g.coarse := by exact_mod_cast NeZero.pos g.coarse
  have hk : ∃ k : ℤ, |Y j - k| ≤ |Y j - Z j| ∧
      (k % (g.coarse : ℤ)).toNat < g.remainder := by
    by_contra hne
    push Not at hne
    apply hj
    rcases le_total (Y j) (Z j) with hle | hle
    · refine (offset_const hg hle fun k h1 h2 => ?_).symm
      refine not_lt.mpr (hne k ?_)
      rw [abs_sub_comm, abs_of_nonneg (by omega), abs_sub_comm, abs_of_nonneg (by omega)]
      omega
    · refine offset_const hg hle fun k h1 h2 => ?_
      refine not_lt.mpr (hne k ?_)
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      omega
  obtain ⟨k, hkY, hkr⟩ := hk
  let Y' : Lattice := Function.update Y j (g.coarse * (k / g.coarse))
  have h0 : cutDistance ((Periods.square g.coarse g.coarse).proj Y') = 0 := by
    have hz : ((Y' j : ℤ) : ZMod g.coarse) = 0 := by
      simp [Y']
    rw [Pred.Distance.cutDistance_val]
    change min (min ((Y' 0 : ℤ) : ZMod g.coarse).val (g.coarse - ((Y' 0 : ℤ) : ZMod g.coarse).val))
      (min ((Y' 1 : ℤ) : ZMod g.coarse).val (g.coarse - ((Y' 1 : ℤ) : ZMod g.coarse).val)) = 0
    fin_cases j
    · rw [show ((Y' 0 : ℤ) : ZMod g.coarse) = 0 from hz]
      simp
    · rw [show ((Y' 1 : ℤ) : ZMod g.coarse) = 0 from hz]
      simp
  have h1 := CutDiv.cutDistance_le ((Periods.square g.coarse g.coarse).proj Y)
    ((Periods.square g.coarse g.coarse).proj Y')
  have h2 := CutDiv.proj_distance g.coarse Y Y'
  have h3 : stepNorm (Y' - Y) = (g.coarse * (k / g.coarse) - Y j : ℤ).natAbs := by
    unfold stepNorm
    fin_cases j <;> simp [Y']
  have h4 : (g.coarse * (k / g.coarse) - Y j : ℤ).natAbs ≤ stepNorm (Y - Z) + g.L := by
    have hm := Int.emod_nonneg k hc.ne'
    have he := Int.mul_ediv_add_emod k g.coarse
    have hr : (g.remainder : ℤ) < g.L := by exact_mod_cast hg.2.2.2.1
    have hmr : k % (g.coarse : ℤ) < g.remainder := by omega
    have hj' : |Y j - Z j| ≤ (stepNorm (Y - Z) : ℤ) := by
      rw [Int.abs_eq_natAbs]
      have : (Y j - Z j).natAbs ≤ stepNorm (Y - Z) := by
        unfold stepNorm
        fin_cases j <;> simp [Pi.sub_apply]
      exact_mod_cast this
    have habs := abs_le.mp (hkY.trans hj')
    omega
  omega

/-! ### The cut weight -/

theorem cutWeight_eq (R : ℕ) (x : Lattice) :
    gradCutWeight R x = (Real.sqrt (1 + cutDistance ((Periods.square R R).proj x)))⁻¹ := by
  unfold gradCutWeight
  rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]

theorem cutWeight_pos (R : ℕ) (x : Lattice) : 0 < gradCutWeight R x := by
  unfold gradCutWeight
  positivity

theorem cutWeight_le_one (R : ℕ) (x : Lattice) : gradCutWeight R x ≤ 1 := by
  unfold gradCutWeight
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)

private theorem le_inv_sqrt_mul {d e w : ℝ} (hd : 0 ≤ d)
    (h : w * Real.sqrt (1 + d) ≤ e) : w ≤ e * (Real.sqrt (1 + d))⁻¹ := by
  have : 0 < Real.sqrt (1 + d) := Real.sqrt_pos.mpr (by linarith)
  rw [← div_eq_mul_inv, le_div_iff₀ this]
  exact h

/-- The cut weight changes at most by `√(1 + r)` between blocks at distance `r`. -/
theorem cutWeight_shift (R : ℕ) (Y Z : Lattice) :
    gradCutWeight R Z ≤ Real.sqrt (1 + stepNorm (Y - Z)) * gradCutWeight R Y := by
  rw [cutWeight_eq, cutWeight_eq]
  refine le_inv_sqrt_mul (Nat.cast_nonneg _) ?_
  set d := cutDistance ((Periods.square R R).proj Y)
  set e := cutDistance ((Periods.square R R).proj Z)
  have h1 := CutDiv.cutDistance_le ((Periods.square R R).proj Y) ((Periods.square R R).proj Z)
  have h2 := CutDiv.proj_distance R Y Z
  have h3 : stepNorm (Z - Y) = stepNorm (Y - Z) := by
    rw [← neg_sub, ObsLoads.stepNorm_neg]
  have h4 : (d : ℝ) ≤ e + stepNorm (Y - Z) := by
    exact_mod_cast (show d ≤ e + stepNorm (Y - Z) by omega)
  have hp : 0 < Real.sqrt (1 + (e : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [inv_mul_le_iff₀ hp, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) e)
    (Nat.cast_nonneg (α := ℝ) (stepNorm (Y - Z)))]

/-- The strip decay at scale `L` is bounded by `√L ψ'`. -/
theorem exp_le_cutWeight {α : ℝ} (hα : 0 < α) {L : ℕ} (hL : 1 ≤ L) (R : ℕ) (Y : Lattice) :
    Real.exp (-α * cutDistance ((Periods.square R R).proj Y) / L) ≤
      (1 + 1 / α) * Real.sqrt L * gradCutWeight R Y := by
  rw [cutWeight_eq]
  set d := cutDistance ((Periods.square R R).proj Y)
  refine le_inv_sqrt_mul (Nat.cast_nonneg _) ?_
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0 : ℝ) < L := by linarith
  set t : ℝ := d / L with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 : Real.sqrt (1 + d) ≤ Real.sqrt L * (1 + t) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hd : (d : ℝ) = L * t := by rw [ht]; field_simp
    rw [mul_pow, Real.sq_sqrt hLp.le, hd]
    nlinarith [mul_nonneg hLp.le (sq_nonneg t), mul_nonneg hLp.le ht0]
  have h2 : 1 + t ≤ (1 + 1 / α) * Real.exp (α * t) := by
    have h3 := Real.add_one_le_exp (α * t)
    have h4 : 1 + t ≤ (1 + 1 / α) * (α * t + 1) := by
      have : (1 + 1 / α) * (α * t + 1) = 1 + t + (α * t + 1 / α) := by field_simp; ring
      rw [this]
      have : 0 ≤ α * t + 1 / α := by positivity
      linarith
    exact h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have he : -α * (d : ℝ) / L = -(α * t) := by rw [ht]; ring
  rw [he, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  calc Real.sqrt (1 + d) ≤ Real.sqrt L * ((1 + 1 / α) * Real.exp (α * t)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- Close to an enlarged interval the cut weight is bounded below. -/
theorem one_le_cutWeight {L R r : ℕ} (hL : 1 ≤ L) (Y : Lattice)
    (h : cutDistance ((Periods.square R R).proj Y) ≤ r + L) :
    1 ≤ Real.sqrt (2 * L * (1 + r)) * gradCutWeight R Y := by
  rw [cutWeight_eq]
  refine le_inv_sqrt_mul (Nat.cast_nonneg _) ?_
  rw [one_mul]
  refine Real.sqrt_le_sqrt ?_
  have h' : (cutDistance ((Periods.square R R).proj Y) : ℝ) ≤ r + L := by exact_mod_cast h
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  nlinarith [mul_le_mul_of_nonneg_right hLr (Nat.cast_nonneg (α := ℝ) r)]

/-! ### Block indices -/

/-- The block indices of two sites differ by at most `|x-y|/L + 2`. -/
theorem index_dist_le {g : Grid} (hg : g.Legal) (x y : Lattice) :
    (stepNorm (g.liftIndex x - g.liftIndex y) : ℝ) ≤ stepNorm (x - y) / g.L + 2 := by
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have h := (Pred.Distance.liftIndex_bounds g hg x y).1
  rw [← sub_le_iff_le_add, le_div_iff₀ hL, mul_comm]
  exact h

private theorem equal_liftAxis {gb : Grid} (hg : gb.Legal) (hr : gb.remainder = 0) (x : ℤ) :
    (gb.L : ℤ) * gb.liftAxis x ≤ x ∧ x < gb.L * gb.liftAxis x + gb.L := by
  have h := GridStrip.liftAxis_start hg x
  have hw (m : ℤ) : GridStrip.wd gb m = gb.L := by
    unfold GridStrip.wd Grid.width
    rw [hr]
    simp
  have hs (m : ℤ) : GridStrip.start gb m = gb.L * m := by
    have hc : (0 : ℤ) < gb.coarse := by exact_mod_cast NeZero.pos gb.coarse
    have h0 := Int.emod_nonneg m hc.ne'
    have hf : gb.fine = gb.L * gb.coarse := by
      have h1 := hg.2.2.1
      unfold Grid.remainder at hr
      omega
    have he := Int.mul_ediv_add_emod m gb.coarse
    unfold GridStrip.start axisStart
    rw [hr, hf, Nat.min_zero, add_zero, Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg h0]
    linear_combination (gb.L : ℤ) * he
  rwa [hw, hs] at h

private theorem axis_shift_le {g gb : Grid} (hg : g.Legal) (hgb : gb.Legal) (hL : gb.L = g.L)
    (hr : gb.remainder = 0) (y m : ℤ) :
    |g.liftAxis y - m| ≤ 2 * |gb.liftAxis (y - offset g m) - m| + 2 := by
  have h1 := GridStrip.liftAxis_start hg y
  have h2 := equal_liftAxis hgb hr (y - offset g m)
  rw [hL] at h2
  set k := g.liftAxis y with hk
  set n := gb.liftAxis (y - offset g m) with hn
  have ho := abs_offset_sub_le hg k m
  have hw : GridStrip.wd g k ≤ g.L + 1 := by
    rcases GridStrip.wd_eq g k with h | h <;> omega
  have hs : GridStrip.start g k = offset g k + g.L * k := by unfold offset; ring
  have hL2 : (2 : ℤ) ≤ g.L := by exact_mod_cast hg.2.1
  have ho' := abs_le.mp ho
  have hw' : (GridStrip.wd g k : ℤ) ≤ g.L + 1 := by exact_mod_cast hw
  have hup : (g.L : ℤ) * (n - k) ≤ |k - m| + g.L := by
    rw [mul_sub]
    omega
  have hdown : (g.L : ℤ) * (k - n) ≤ |k - m| + g.L := by
    rw [mul_sub]
    omega
  have habs : (g.L : ℤ) * |k - n| ≤ |k - m| + g.L := by
    rcases abs_cases (k - n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact hdown
    · rw [neg_sub]
      exact hup
  have hkn : 2 * |k - n| ≤ |k - m| + 2 := by
    by_cases h : |k - n| ≤ 1
    · have := abs_nonneg (k - m)
      omega
    · have := mul_le_mul_of_nonneg_right hL2 (show 0 ≤ |k - n| - 1 by omega)
      rw [mul_sub, mul_sub, mul_one, mul_one] at this
      omega
  have htri := abs_sub_le k n m
  omega

/-- The block of `y - a_Z` in the reference grid is comparable to the block of `y`. -/
theorem index_shift_le {g gb : Grid} (hg : g.Legal) (hgb : gb.Legal) (hL : gb.L = g.L)
    (hr : gb.remainder = 0) (y Z : Lattice) :
    stepNorm (g.liftIndex y - Z) ≤ 2 * stepNorm (gb.liftIndex (y - shift g Z) - Z) + 4 := by
  have h (j : Fin 2) : ((g.liftIndex y - Z) j).natAbs ≤
      2 * ((gb.liftIndex (y - shift g Z) - Z) j).natAbs + 2 := by
    have := axis_shift_le hg hgb hL hr (y j) (Z j)
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
    simp only [Pi.sub_apply, Grid.liftIndex, shift_apply]
    exact_mod_cast this
  have h0 := h 0
  have h1 := h 1
  unfold stepNorm
  omega

end SigmaModel.GradStripColumns

end
