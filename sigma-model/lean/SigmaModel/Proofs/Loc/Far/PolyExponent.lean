module

public import SigmaModel.Proofs.Loc.SiteSums.PolyGeometry
import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential one-site change bound for an anchored masked polynomial series (L2890, L3012).
The support test and displacement factors come from the oscillation estimate. -/

public section

namespace SigmaModel.LocFar

open Classical LocSiteSums

variable {G : Type} [AddCommGroup G] {n : ℕ}

private theorem weightedRadius {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) {σ : ℝ} (hσ : 0 ≤ σ) :
    displacementFactor r ^ 3 * Real.exp (σ / 2 * (polyRadius r : ℝ)) ≤
      Real.exp σ * ∏ j, polyWeight σ (r j).1 * polyWeight σ (r j).2 := by
  let R := ∑ j, (√(sqNorm (r j).1) + √(sqNorm (r j).2))
  have coord (v : Site 0 0) : (stepNorm (toLattice v) : ℝ) ≤ 2 * √(sqNorm v) := by
    have he : sqNorm v = (coordInt v.1 : ℝ) ^ 2 + (coordInt v.2 : ℝ) ^ 2 := rfl
    have h₁ : |(coordInt v.1 : ℝ)| ≤ √(sqNorm v) := by
      rw [he]
      exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h₂ : |(coordInt v.2 : ℝ)| ≤ √(sqNorm v) := by
      rw [he, add_comm]
      exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have he' : (stepNorm (toLattice v) : ℝ) = |(coordInt v.1 : ℝ)| + |(coordInt v.2 : ℝ)| := by
      change (((coordInt v.1).natAbs + (coordInt v.2).natAbs : ℕ) : ℝ) = _
      simp
    rw [he']
    linarith
  have hR : (polyRadius r : ℝ) ≤ 2 + 2 * R := by
    unfold polyRadius R
    push_cast
    rw [Finset.mul_sum]
    gcongr with j _
    linarith [coord (r j).1, coord (r j).2]
  have he :
      (∏ j, polyWeight σ (r j).1 * polyWeight σ (r j).2) =
        (∏ j, polyWeight 0 (r j).1 * polyWeight 0 (r j).2) * Real.exp (σ * R) := by
    unfold R
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    unfold polyWeight
    rw [mul_add, Real.exp_add]
    simp only [zero_mul, Real.exp_zero, mul_one]
    ring
  rw [he, mul_left_comm, ← Real.exp_add]
  refine mul_le_mul (displacement_cubed_le r le_rfl) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (by unfold polyWeight; positivity)
  have h := mul_le_mul_of_nonneg_left hR (show 0 ≤ σ / 2 by positivity)
  linarith

/-- An anchored polynomial series changes exponentially little when one spin is replaced
far from its anchor, with the path tests recomputed at the new configuration. -/
theorem polynomialAnchorChange (T : Periods G) (sym : Finset (Bool × Bool × Bool))
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C u : ℝ} (hc : CoefBound a σ C) {p : ℕ × ℕ}
    (hp : p ∈ polyOrders) (o x : G) {q q' : Config G n} (hq : Set.EqOn q q' ({x} : Set G)ᶜ) :
    let f (q : Config G n) := ∑' r, a p.1 p.2 r * maskedPoly T sym u o r q
    |f q - f q'| ≤ 4 * C * Real.exp (σ p.1 p.2) *
      Real.exp (-(σ p.1 p.2 / 2) * T.graphDist o x) := by
  let α := σ p.1 p.2
  have hα : 0 < α := (hc p hp).1
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    |a p.1 p.2 r| * ((∏ j, polyWeight α (r j).1 * polyWeight α (r j).2) +
      if p.2 = 1 then (∑ j, |dispInner (r j).1 (r j).2|) * polyWeight α (1, 0) ^ 2 else 0)
  have hW (r) : 0 ≤ W r := by
    unfold W polyWeight
    apply mul_nonneg (abs_nonneg _)
    split_ifs <;> positivity
  have hsum : Summable W := summable_of_sum_le hW (hc p hp).2
  let g := fun (z : Config G n) (r : Fin p.2 → Site 0 0 × Site 0 0) => maskedPoly T sym u o r z
  have hval (z : Config G n) (r) : |g z r| ≤ 2 * displacementFactor r := by
    unfold g maskedPoly
    dsimp only
    split_ifs
    · exact polyTermOn_bound _ _ _ _
    · rw [abs_zero]
      exact mul_nonneg (by norm_num) (zero_le_one.trans (displacement_one_le _))
  have hweight (r) :
      |a p.1 p.2 r| * displacementFactor r ^ 3 ≤ W r := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (displacement_cubed_le r hα.le).trans
    apply le_add_of_nonneg_right
    unfold polyWeight
    split_ifs <;> positivity
  have hnorm (z : Config G n) : Summable (fun r => ‖a p.1 p.2 r * g z r‖) := by
    apply (hsum.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hR : displacementFactor r ≤ displacementFactor r ^ 3 := by
      simpa using pow_le_pow_right₀ (displacement_one_le r) (show 1 ≤ 3 by decide)
    calc
      _ ≤ |a p.1 p.2 r| * (2 * displacementFactor r ^ 3) :=
        mul_le_mul_of_nonneg_left ((hval z r).trans
          (mul_le_mul_of_nonneg_left hR (by norm_num))) (abs_nonneg _)
      _ = 2 * (|a p.1 p.2 r| * displacementFactor r ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hweight r) (by norm_num)
  let B := 4 * Real.exp α * Real.exp (-(α / 2) * T.graphDist o x)
  have hg (r) : ‖a p.1 p.2 r * g q r - a p.1 p.2 r * g q' r‖ ≤ W r * B := by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    by_cases h : polyRadius r < T.graphDist o x
    · change |a p.1 p.2 r| * |maskedPoly T sym u o r q - maskedPoly T sym u o r q'| ≤ _
      rw [maskedPoly_eq_of_far T sym u o x r hq h, sub_self, abs_zero, mul_zero]
      exact mul_nonneg (hW r) (by unfold B; positivity)
    have hd : (T.graphDist o x : ℝ) ≤ polyRadius r := Nat.cast_le.mpr (le_of_not_gt h)
    have hδ : |g q r - g q' r| ≤ 4 * displacementFactor r :=
      (abs_sub _ _).trans ((add_le_add (hval q r) (hval q' r)).trans_eq (by ring))
    have hd' : 1 ≤ Real.exp (α / 2 * (polyRadius r : ℝ)) *
        Real.exp (-(α / 2) * T.graphDist o x) := by
      rw [← Real.exp_add]
      have hd' := mul_le_mul_of_nonneg_left hd (show 0 ≤ α / 2 by positivity)
      exact Real.one_le_exp (by linarith)
    have hwe := weightedRadius r hα.le
    calc
      _ ≤ |a p.1 p.2 r| * (4 * displacementFactor r) :=
        mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
      _ ≤ |a p.1 p.2 r| * (4 * (displacementFactor r ^ 3 *
          (Real.exp (α / 2 * (polyRadius r : ℝ)) * Real.exp (-(α / 2) * T.graphDist o x)))) := by
        gcongr
        exact (show displacementFactor r ≤ displacementFactor r ^ 3 from by
          simpa using pow_le_pow_right₀ (displacement_one_le r) (show 1 ≤ 3 by decide)).trans
          (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (displacement_one_le r)) _) hd')
      _ ≤ _ := by
        rw [← mul_assoc (displacementFactor r ^ 3)]
        have hz : 0 ≤ Real.exp (-(α / 2) * T.graphDist o x) := (Real.exp_pos _).le
        have hwn : (∏ j, polyWeight α (r j).1 * polyWeight α (r j).2) ≤
            (∏ j, polyWeight α (r j).1 * polyWeight α (r j).2) +
              if p.2 = 1 then (∑ j, |dispInner (r j).1 (r j).2|) * polyWeight α (1, 0) ^ 2
              else 0 := by
          apply le_add_of_nonneg_right
          unfold polyWeight
          split_ifs <;> positivity
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hwe.trans (mul_le_mul_of_nonneg_left hwn
            (Real.exp_pos _).le)) hz) (by norm_num)) (abs_nonneg _)).trans_eq ?_
        dsimp [W, B, α]
        ring
  have hD := (hsum.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) hg
  change |(∑' r, a p.1 p.2 r * g q r) - (∑' r, a p.1 p.2 r * g q' r)| ≤ _
  rw [← (hnorm q).of_norm.tsum_sub (hnorm q').of_norm, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑' r, ‖a p.1 p.2 r * g q r - a p.1 p.2 r * g q' r‖ := norm_tsum_le_tsum_norm hD
    _ ≤ ∑' r, W r * B := hD.tsum_le_tsum hg (hsum.mul_right B)
    _ ≤ C * B := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hsum.tsum_le_of_sum_le (hc p hp).2)
        (by unfold B; positivity)
    _ = _ := by unfold B α; ring

end SigmaModel.LocFar
