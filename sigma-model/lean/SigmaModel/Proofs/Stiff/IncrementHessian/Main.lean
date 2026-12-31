module

public import SigmaModel.Statements.Stiff.Grids
public import SigmaModel.Proofs.Stiff.IncrementHessian.Differences
public import SigmaModel.Proofs.Stiff.IncrementHessian.Folding
public import SigmaModel.Proofs.Stiff.IncrementHessian.Matches
import SigmaModel.Proofs.Moves.RemainderAgreement.Tests
import SigmaModel.Proofs.Pred.Distance.CutGeometry

/-!
# IncrementHessian
Localization of the scalar Hessian by matched energy increments, P2:L2887–2895.
-/

public section

namespace SigmaModel

open Compact SigmaModel.Pred IncrementHessian

private theorem cut_lt_side {R : ℕ} [NeZero R] (x : Site R R) : cutDistance x < R := by
  rw [SigmaModel.Pred.Distance.cutDistance_val]
  exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (ZMod.val_lt x.1))

private theorem lifted_displacement_length {R : ℕ} (x y : Site R R) :
    stepNorm ((Periods.square R R).lift (y - x)) = siteDist x y := by
  rw [Bg.PathGeometry.dist_centered]
  rfl

theorem IncrementHessian.proof : IncrementHessian.Stmt := by
  intro η cK hη hcK
  let a := min (η / 48) (cK / 9)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haη : a ≤ η / 48 := min_le_left _ _
  have haK : a ≤ cK / 9 := min_le_right _ _
  refine ⟨a, ha, ?_⟩
  intro n hn τ B C csp hτ hB hC hcsp s₀
  obtain ⟨e, w, hw⟩ := CompactRemainder.exists_unit_tangent n hn
  let δ := min (1/8 : ℝ) (τ/16)
  let H := 6 / δ ^ 2 + 192 * C * δ
  let P := B * periodizationMass cK
  let D := B + P
  let m : ℕ := 8 * (s₀ + 1)
  let CL := H * Real.exp (η/3) + 2 * P + D * Real.exp (a * m)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hH : 0 < H := by dsimp [H]; positivity
  have hP : 0 ≤ P := mul_nonneg hB.le (periodizationMass_nonneg cK)
  have hD : 0 ≤ D := add_nonneg hB.le hP
  have hCL : 0 < CL := by dsimp only [CL]; positivity
  refine ⟨CL, hCL, ?_⟩
  intro R R' _ _ _ hRR U U' K κ hU hU' hK hK' _ hκ hentry _ hinc x y
  let u := cutDistance x
  let d := siteDist x y
  let G := planeFold R (convKer κ) x y
  let E := Real.exp (-a * ((u : ℝ) + d))
  have hbound : |K x y - G| ≤ D * Real.exp (-cK * d) := by
    have hdecay : -2 * cK * siteDist x y ≤ -cK * d := by
      change -2 * cK * d ≤ -cK * d
      nlinarith only [mul_nonneg hcK.le (Nat.cast_nonneg (α := ℝ) d)]
    have hKxy := (hentry x y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdecay) hB.le)
    have hG : |G| ≤ P * Real.exp (-cK * d) := folded_entry hcK hB.le hκ x y
    have htri : |K x y - G| ≤ |K x y| + |G| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (K x y) 0 G
    exact htri.trans ((add_le_add hKxy hG).trans_eq (by dsimp [D]; ring))
  change |K x y - G| ≤ CL * E
  by_cases hfar : u / 8 < d
  · have hnd : u + d ≤ 9 * d := by omega
    have hrd : (u : ℝ) + d ≤ 9 * d := by exact_mod_cast hnd
    have hde : Real.exp (-cK * d) ≤ E := Real.exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hrd ha.le,
        mul_le_mul_of_nonneg_right haK (Nat.cast_nonneg (α := ℝ) d)])
    have hCD : D ≤ CL := by
      have h := Real.one_le_exp (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) m))
      dsimp only [CL]
      linarith only [mul_le_mul_of_nonneg_left h hD, hP,
        mul_nonneg hH.le (Real.exp_nonneg (η/3))]
    exact hbound.trans ((mul_le_mul_of_nonneg_left hde hD).trans
      (mul_le_mul_of_nonneg_right hCD (Real.exp_nonneg _)))
  by_cases hshort : u < m
  · have hum : (u : ℝ) ≤ m := by exact_mod_cast hshort.le
    have had : a ≤ cK := by linarith
    have hs : Real.exp (-cK * d) ≤ Real.exp (a * m) * E := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hum ha.le,
        mul_le_mul_of_nonneg_right had (Nat.cast_nonneg (α := ℝ) d)]
    have hCD : D * Real.exp (a * m) ≤ CL := by
      dsimp only [CL]
      linarith only [hP, mul_nonneg hH.le (Real.exp_nonneg (η/3))]
    exact hbound.trans ((mul_le_mul_of_nonneg_left hs hD).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCD (Real.exp_nonneg _)))
  have hd : d ≤ u / 8 := le_of_not_gt hfar
  have hs : s₀ ≤ u / 8 := by dsimp only [m] at hshort; omega
  have hu : 8 ≤ u := by dsimp only [m] at hshort; omega
  have hside : R ≤ R' := by omega
  let z := (Periods.square R R).lift (y - x)
  let y' := (Periods.square R' R').proj z
  let G' := planeFold R' (convKer κ) 0 y'
  obtain ⟨A', patch, x₀, y₀, hx₀, hy₀, hm, hx₁, hy₁⟩ := near_pair_match hside x y hu hd
  have hcard : ({x,y} : Finset (Site R R)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hh := matched_hessian hτ hC.le hcsp.le hη.le hU hU' hK hK' hinc hs
    hcard patch hm e w hw x₀ y₀ (by simp [hx₀]) (by simp [hy₀])
  rw [hx₀, hy₀, hx₁, hy₁] at hh
  have hnear : |K x y - G'| ≤ H * Real.exp (η/3) * E := by
    have hn : u + d ≤ 2 * u := by omega
    have hn' : (u : ℝ) + d ≤ 2 * u := by exact_mod_cast hn
    have hfloor : (u : ℝ) ≤ 8 * ((u / 8 : ℕ) : ℝ) + 8 := by
      exact_mod_cast (by omega : u ≤ 8 * (u / 8) + 8)
    have he : Real.exp (-(η/3) * (u/8 : ℕ)) ≤ Real.exp (η/3) * E := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hn' ha.le,
        mul_le_mul_of_nonneg_right haη (Nat.cast_nonneg (α := ℝ) u),
        mul_le_mul_of_nonneg_left hfloor hη.le]
    exact hh.trans ((mul_le_mul_of_nonneg_left he hH.le).trans_eq (by ring))
  have hz : stepNorm z = d := lifted_displacement_length x y
  have hg := folded_winding_error hcK hB.le hκ x y z ((Periods.square R R).proj_lift _)
  have hg' := folded_winding_error hcK hB.le hκ (0 : Site R' R') y' z (by simp [y'])
  have hn : u + d ≤ 2 * (R-d) := by
    have hcut : u < R := cut_lt_side x
    omega
  have hn' : (u : ℝ) + d ≤ 2 * (↑(R - d) : ℝ) := by exact_mod_cast hn
  have ha₂ : 2 * a ≤ cK := by linarith only [haK, ha.le]
  have hexp : Real.exp (-cK * (R - d : ℕ)) ≤ E := Real.exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hn' ha.le,
      mul_le_mul_of_nonneg_right ha₂ (Nat.cast_nonneg (α := ℝ) (R-d))])
  have hexp' : Real.exp (-cK * (R' - d : ℕ)) ≤ E :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by exact_mod_cast Nat.sub_le_sub_right hside d) (neg_nonpos.mpr hcK.le))).trans hexp
  rw [hz] at hg hg'
  have hfold : |G - κ z| ≤ P * E := hg.trans (mul_le_mul_of_nonneg_left hexp hP)
  have hfold' : |G' - κ z| ≤ P * E := hg'.trans (mul_le_mul_of_nonneg_left hexp' hP)
  have htri := abs_sub_le (K x y) G' G
  have htri' := abs_sub_le G' (κ z) G
  rw [abs_sub_comm (κ z) G] at htri'
  have htotal : |K x y - G| ≤ (H * Real.exp (η/3) + 2 * P) * E := by
    linarith only [htri, htri', hnear, hfold, hfold']
  exact htotal.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hD (Real.exp_nonneg _))) (Real.exp_nonneg _))

end SigmaModel
