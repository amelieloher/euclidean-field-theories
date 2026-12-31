module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry

/-!
# GradCoordinateMoments: chords of the predicted directions
P2:L3139, L3180–3182. The prediction weights decay from the block of a site, so a chord of
the predicted directions is bounded by the edge average of the coarse field.
-/

public section

namespace SigmaModel.GradCoordinateMoments

open Finset
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad

variable {g : Grid} {d : ℕ}

private theorem coarse_path {α : ℝ} (hα : 0 < α) (v : g.Y → Amb (d+1)) (X Y : g.Y) :
    ‖v Y - v X‖ ≤ α⁻¹ * Real.exp (2 * α * siteDist X Y) * edgeAverage α v X := by
  refine (norm_sub_le_edgeAverage hα.le v X Y).trans ?_
  have h1 : (siteDist X Y : ℝ) ≤ α⁻¹ * Real.exp (α * siteDist X Y) := by
    rw [le_inv_mul_iff₀ hα]
    linarith [Real.add_one_le_exp (α * siteDist X Y)]
  have h2 : Real.exp (2 * α * siteDist X Y) =
      Real.exp (α * siteDist X Y) * Real.exp (α * siteDist X Y) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h2, ← mul_assoc α⁻¹, mul_assoc (α⁻¹ * _)]
  exact mul_le_mul_of_nonneg_right h1
    (mul_nonneg (Real.exp_nonneg _) (edgeAverage_nonneg _ _ _))

/-- A predicted direction is close to the coarse spin of its block. -/
private theorem pred_near (D : ConditionalData g d) (V : Config g.Y (d+1)) {α a B S : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B)
    (hS : ∀ X : g.Y, ∑ Y, Real.exp (-(a - 2 * α) * siteDist X Y) ≤ S)
    (hsum : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hpb : g.PredictionBound D.φ D.incoming.K a B)
    (hp : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) (x : g.X) :
    ‖D.pred V x - (V (g.index x) : Amb (d+1))‖ ≤
      2 * (α⁻¹ * B * S) * edgeAverage α (Bg.ambientConfig V) (g.index x) := by
  set v := Bg.ambientConfig V with hv
  set X := g.index x with hX
  set t := edgeAverage α v X with ht
  set w := g.predict D.φ D.incoming.K V x with hw
  have ht0 : 0 ≤ t := edgeAverage_nonneg _ _ _
  have hdiff : w - v X = ∑ Y, g.P D.φ D.incoming.K x Y • (v Y - v X) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hsum, one_smul]
    rfl
  have h1 : ‖w - v X‖ ≤ α⁻¹ * B * S * t := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    have hterm (Y : g.Y) : ‖g.P D.φ D.incoming.K x Y • (v Y - v X)‖ ≤
        α⁻¹ * B * t * Real.exp (-(a - 2 * α) * siteDist X Y) := by
      have hP : |g.P D.φ D.incoming.K x Y| ≤ B * Real.exp (-a * siteDist X Y) := by
        refine le_trans (le_add_of_nonneg_right ?_) (hpb x Y 0)
        exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      have he : Real.exp (-(a - 2 * α) * siteDist X Y) =
          Real.exp (-a * siteDist X Y) * Real.exp (2 * α * siteDist X Y) := by
        rw [← Real.exp_add]
        ring_nf
      rw [norm_smul, Real.norm_eq_abs, he]
      refine (mul_le_mul hP (coarse_path hα v X Y) (norm_nonneg _)
        (mul_nonneg hB (Real.exp_nonneg _))).trans_eq ?_
      rw [← ht]
      ring
    refine (sum_le_sum fun Y _ => hterm Y).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hS X) ?_).trans_eq (by ring)
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hα.le) hB) ht0
  have hunit : ‖v X‖ = 1 := by simp [hv, Bg.ambientConfig]
  have hw0 : (0 : ℝ) < ‖w‖ := lt_of_lt_of_le (by norm_num) (hp x)
  have h2 : ‖hat w - w‖ ≤ ‖w - v X‖ := by
    have e : hat w - w = (‖w‖⁻¹ - 1) • w := by rw [hat, sub_smul, one_smul]
    have e' : (‖w‖⁻¹ - 1) * ‖w‖ = 1 - ‖w‖ := by
      rw [sub_mul, inv_mul_cancel₀ hw0.ne', one_mul]
    have e'' : ‖(‖w‖⁻¹ - 1) • w‖ = |1 - ‖w‖| := by
      rw [norm_smul, Real.norm_eq_abs, ← e', abs_mul, abs_norm]
    rw [e, e'', ← hunit, norm_sub_rev w]
    exact abs_norm_sub_norm_le _ _
  change ‖hat w - v X‖ ≤ _
  calc ‖hat w - v X‖ ≤ ‖hat w - w‖ + ‖w - v X‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 2 * (α⁻¹ * B * S) * t := by linarith

/-- The chord of two predicted directions (P2:L3139). -/
theorem norm_pred_sub_le (D : ConditionalData g d) (V : Config g.Y (d+1)) {α a B S : ℝ}
    (hα : 0 < α) (hB : 0 ≤ B) (hS0 : 0 ≤ S)
    (hS : ∀ X : g.Y, ∑ Y, Real.exp (-(a - 2 * α) * siteDist X Y) ≤ S)
    (hsum : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hpb : g.PredictionBound D.φ D.incoming.K a B)
    (hp : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) (x w : g.X) :
    ‖D.pred V w - D.pred V x‖ ≤ α⁻¹ * (4 * B * S + 1) *
      Real.exp (2 * α * siteDist (g.index x) (g.index w)) *
      edgeAverage α (Bg.ambientConfig V) (g.index x) := by
  set v := Bg.ambientConfig V with hv
  set X := g.index x with hX
  set Y := g.index w with hY
  set t := edgeAverage α v X with ht
  set ex := Real.exp (2 * α * siteDist X Y) with hex
  have ht0 : 0 ≤ t := edgeAverage_nonneg _ _ _
  have hex1 : 1 ≤ ex := Real.one_le_exp (by positivity)
  have hK : 0 ≤ α⁻¹ * B * S := mul_nonneg (mul_nonneg (inv_nonneg.mpr hα.le) hB) hS0
  have h1 : ‖D.pred V w - v Y‖ ≤ 2 * (α⁻¹ * B * S) * edgeAverage α v Y :=
    pred_near D V hα hB hS hsum hpb hp w
  have h2 : ‖v Y - v X‖ ≤ α⁻¹ * ex * t := coarse_path hα v X Y
  have h3 : ‖D.pred V x - v X‖ ≤ 2 * (α⁻¹ * B * S) * t := pred_near D V hα hB hS hsum hpb hp x
  have h4 : edgeAverage α v Y ≤ ex * t := by
    refine (edgeAverage_shift hα.le v X Y).trans (mul_le_mul_of_nonneg_right ?_ ht0)
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ α * siteDist X Y := by positivity
    linarith
  have h5 : ‖D.pred V w - D.pred V x‖ ≤
      ‖D.pred V w - v Y‖ + ‖v Y - v X‖ + ‖D.pred V x - v X‖ := by
    rw [norm_sub_rev (D.pred V x)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (v X) _).trans
      (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
  have h6 : 2 * (α⁻¹ * B * S) * edgeAverage α v Y ≤ 2 * (α⁻¹ * B * S) * (ex * t) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : 2 * (α⁻¹ * B * S) * t ≤ 2 * (α⁻¹ * B * S) * (ex * t) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht0 hex1) (by positivity)
  calc ‖D.pred V w - D.pred V x‖
      ≤ 2 * (α⁻¹ * B * S) * (ex * t) + α⁻¹ * ex * t + 2 * (α⁻¹ * B * S) * (ex * t) := by
        linarith
    _ = α⁻¹ * (4 * B * S + 1) * ex * t := by ring

end SigmaModel.GradCoordinateMoments
