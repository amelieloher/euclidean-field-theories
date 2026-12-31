module

public import SigmaModel.Statements.Grad.Lift
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Grad.PathEstimates.Path
public import SigmaModel.Proofs.Loc.FreeMoment.Stein

/-!
# The frame velocity differs from the mean generator at second order
P2:L3203–3207 (L3178–3182 of the pinned file). With `p` the prediction, `T = p/‖p‖`, `H_Y` the coarse generators and `h` the
generator at the block of the site,
`dot T - M T = ‖p‖⁻¹ Proj_T ∑_Y P_Y (H_Y - h) (V_Y - p)`,
so the difference is bounded by the product of the two edge averages. No chart is needed.
-/

public section

open Finset
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad

namespace SigmaModel.GradResponseVelocity

variable {g : Grid} {d : ℕ}

/-- A difference of a coarse array against its edge average. -/
private theorem coarse_diff {R : ℕ} [NeZero R] {F : Type*} [NormedAddCommGroup F] {α : ℝ}
    (hα : 0 < α) (v : Site R R → F) (X Y : Site R R) :
    ‖v Y - v X‖ ≤ α⁻¹ * Real.exp (2 * α * siteDist X Y) * edgeAverage α v X := by
  refine (GradCoordinateMoments.norm_sub_le_edgeAverage hα.le v X Y).trans ?_
  have h1 : (siteDist X Y : ℝ) ≤ α⁻¹ * Real.exp (α * siteDist X Y) := by
    rw [le_inv_mul_iff₀ hα]
    linarith [Real.add_one_le_exp (α * siteDist X Y)]
  have h2 : Real.exp (2 * α * siteDist X Y) =
      Real.exp (α * siteDist X Y) * Real.exp (α * siteDist X Y) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h2, ← mul_assoc α⁻¹, mul_assoc (α⁻¹ * _)]
  exact mul_le_mul_of_nonneg_right h1
    (mul_nonneg (Real.exp_nonneg _) (GradCoordinateMoments.edgeAverage_nonneg _ _ _))

/-- The linearization error of the normalized prediction is a weighted sum of products of a
difference of generators and a difference of spins. -/
private theorem defect_identity (D : ConditionalData g d) (V : Config g.Y (d+1))
    (w : g.Y → Amb (d+1)) (hw : Tangent V w)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1) (x : g.X)
    (hp : g.predict D.φ D.incoming.K V x ≠ 0) (h : Amb (d+1) →L[ℝ] Amb (d+1)) :
    dotT D V w x - meanGenerator D V w x (D.pred V x) =
      ‖g.predict D.φ D.incoming.K V x‖⁻¹ • Bg.spinProj (D.pred V x)
        (∑ Y, g.P D.φ D.incoming.K x Y • (generator V w Y - h)
          ((V Y : Amb (d+1)) - g.predict D.φ D.incoming.K V x)) := by
  set p := g.predict D.φ D.incoming.K V x with hpdef
  set T := D.pred V x with hT
  set M := meanGenerator D V w x with hM
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hTp : T = ‖p‖⁻¹ • p := rfl
  have hpT : p = ‖p‖ • T := by rw [hTp, smul_inv_smul₀ hn]
  have hTT : ‖T‖ = 1 := by
    rw [hTp, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hHV (Y : g.Y) : generator V w Y (V Y : Amb (d+1)) = w Y := by
    have h1 : inner ℝ (w Y) (V Y : Amb (d+1)) = 0 := (real_inner_comm _ _).trans (hw Y)
    rw [generator, LocFreeMoment.spinGenerator_apply, h1, zero_smul, sub_zero,
      real_inner_self_eq_norm_sq, LocFreeMoment.spin_norm, one_pow, one_smul]
  have hMeval (u : Amb (d+1)) :
      M u = ∑ Y, g.P D.φ D.incoming.K x Y • generator V w Y u := by
    simp only [hM, meanGenerator, _root_.sum_apply, _root_.smul_apply]
  have hrowp : ∑ Y, g.P D.φ D.incoming.K x Y • ((V Y : Amb (d+1)) - p) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hrow, one_smul]
    exact sub_self _
  have hsum : (∑ Y, g.P D.φ D.incoming.K x Y • w Y) =
      ‖p‖ • M T + ∑ Y, g.P D.φ D.incoming.K x Y • (generator V w Y - h)
        ((V Y : Amb (d+1)) - p) := by
    have hh : (∑ Y, g.P D.φ D.incoming.K x Y • h ((V Y : Amb (d+1)) - p)) = 0 := by
      simp only [← map_smul, ← map_sum, hrowp, map_zero]
    have h1 : ‖p‖ • M T = ∑ Y, g.P D.φ D.incoming.K x Y • generator V w Y p := by
      rw [← map_smul, ← hpT, hMeval]
    rw [h1]
    have h2 : (∑ Y, g.P D.φ D.incoming.K x Y • (generator V w Y - h)
        ((V Y : Amb (d+1)) - p)) =
        (∑ Y, g.P D.φ D.incoming.K x Y • generator V w Y ((V Y : Amb (d+1)) - p)) := by
      simp only [_root_.sub_apply, smul_sub (g.P D.φ D.incoming.K x _), sum_sub_distrib]
      rw [hh, sub_zero]
    rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun Y _ => ?_
    rw [← smul_add, ← map_add, add_sub_cancel, hHV]
  have hMT : inner ℝ T (M T) = 0 := by
    have hs (Y : g.Y) : inner ℝ T (generator V w Y T) = 0 := by
      have h1 := LocFreeMoment.spinGenerator_skew (V Y : Amb (d+1)) (w Y) T T
      rw [real_inner_comm] at h1
      unfold generator
      linarith
    rw [hMeval, inner_sum]
    refine sum_eq_zero fun Y _ => ?_
    rw [real_inner_smul_right, hs, mul_zero]
  have hproj : Bg.spinProj T (M T) = M T := by
    rw [Bg.spinProj, hMT, zero_smul, sub_zero]
  rw [dotT, ← hpdef, ← hT, hsum, GradPathEstimates.proj_add]
  have hsm : Bg.spinProj T (‖p‖ • M T) = ‖p‖ • M T := by
    rw [Bg.spinProj, real_inner_smul_right, hMT, mul_zero, zero_smul, sub_zero]
  rw [hsm, smul_add, inv_smul_smul₀ hn, add_sub_cancel_left]

/-- The frame velocity of the prediction against the mean generator: the product of the two
edge averages, with a constant that depends on the rate, the prediction bound and the lattice
sum only. -/
theorem dot_sub_mean_le (D : ConditionalData g d) (V : Config g.Y (d+1))
    (w : g.Y → Amb (d+1)) (hw : Tangent V w) {α a B S : ℝ}
    (hα : 0 < α) (haα : 8 * α ≤ a) (hB : 0 ≤ B) (hS0 : 0 ≤ S)
    (hS : ∀ X : g.Y, ∑ Y, Real.exp (-(a / 2) * siteDist X Y) ≤ S)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hpb : g.PredictionBound D.φ D.incoming.K a B)
    (hp : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖) (x : g.X) :
    ‖dotT D V w x - meanGenerator D V w x (D.pred V x)‖ ≤
      2 * (B * (α⁻¹)^2 * (1 + B * S) * S) *
        edgeAverage α (Bg.ambientConfig V) (g.index x) *
        edgeAverage α (generator V w) (g.index x) := by
  set v := Bg.ambientConfig V with hv
  set X := g.index x with hX
  set e := edgeAverage α v X with he
  set t := edgeAverage α (generator V w) X with ht
  set p := g.predict D.φ D.incoming.K V x with hpdef
  have he0 : 0 ≤ e := GradCoordinateMoments.edgeAverage_nonneg _ _ _
  have ht0 : 0 ≤ t := GradCoordinateMoments.edgeAverage_nonneg _ _ _
  have hαi : 0 ≤ α⁻¹ := inv_nonneg.mpr hα.le
  have hp0 : (0 : ℝ) < ‖p‖ := lt_of_lt_of_le (by norm_num) (hp x)
  have hP (Y : g.Y) : |g.P D.φ D.incoming.K x Y| ≤ B * Real.exp (-a * siteDist X Y) := by
    refine le_trans (le_add_of_nonneg_right ?_) (hpb x Y 0)
    exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hexp {c : ℝ} (hc : a / 2 ≤ c) (Y : g.Y) :
      Real.exp (-c * siteDist X Y) ≤ Real.exp (-(a / 2) * siteDist X Y) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _))
  have hsumc {c : ℝ} (hc : a / 2 ≤ c) : ∑ Y, Real.exp (-c * siteDist X Y) ≤ S :=
    (sum_le_sum fun Y _ => hexp hc Y).trans (hS X)
  -- the prediction is close to the spin of the block
  have h1 : ‖p - v X‖ ≤ α⁻¹ * B * S * e := by
    have hdiff : p - v X = ∑ Y, g.P D.φ D.incoming.K x Y • (v Y - v X) := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hrow, one_smul]
      rfl
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    have hterm (Y : g.Y) : ‖g.P D.φ D.incoming.K x Y • (v Y - v X)‖ ≤
        α⁻¹ * B * e * Real.exp (-(a - 2 * α) * siteDist X Y) := by
      have hsplit : Real.exp (-(a - 2 * α) * siteDist X Y) =
          Real.exp (-a * siteDist X Y) * Real.exp (2 * α * siteDist X Y) := by
        rw [← Real.exp_add]
        ring_nf
      rw [norm_smul, Real.norm_eq_abs, hsplit]
      refine (mul_le_mul (hP Y) (coarse_diff hα v X Y) (norm_nonneg _)
        (mul_nonneg hB (Real.exp_nonneg _))).trans_eq ?_
      rw [← he]
      ring
    refine (sum_le_sum fun Y _ => hterm Y).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hsumc (by linarith))
      (mul_nonneg (mul_nonneg hαi hB) he0)).trans_eq (by ring)
  have h2 (Y : g.Y) : ‖v Y - p‖ ≤ α⁻¹ * (1 + B * S) * e * Real.exp (2 * α * siteDist X Y) := by
    have hex : 1 ≤ Real.exp (2 * α * siteDist X Y) := Real.one_le_exp (by positivity)
    have h3 := (norm_sub_le_norm_sub_add_norm_sub (v Y) (v X) p).trans
      (add_le_add (coarse_diff hα v X Y) ((norm_sub_rev _ _).trans_le h1))
    rw [← he] at h3
    refine h3.trans ?_
    have h4 := le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (mul_nonneg hαi hB) hS0) he0) hex
    nlinarith only [h4]
  have hsum : ‖∑ Y, g.P D.φ D.incoming.K x Y • (generator V w Y - generator V w X)
      (v Y - p)‖ ≤ B * (α⁻¹)^2 * (1 + B * S) * S * e * t := by
    refine (norm_sum_le _ _).trans ?_
    have hterm (Y : g.Y) : ‖g.P D.φ D.incoming.K x Y • (generator V w Y - generator V w X)
        (v Y - p)‖ ≤
        B * (α⁻¹)^2 * (1 + B * S) * e * t * Real.exp (-(a - 4 * α) * siteDist X Y) := by
      have hsplit : Real.exp (-(a - 4 * α) * siteDist X Y) =
          Real.exp (-a * siteDist X Y) * Real.exp (2 * α * siteDist X Y) *
            Real.exp (2 * α * siteDist X Y) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      have hH := coarse_diff hα (generator V w) X Y
      rw [← ht] at hH
      rw [norm_smul, Real.norm_eq_abs, hsplit]
      refine (mul_le_mul (hP Y) (((generator V w Y - generator V w X).le_opNorm _).trans
        (mul_le_mul hH (h2 Y) (norm_nonneg _) (by positivity))) (norm_nonneg _)
        (mul_nonneg hB (Real.exp_nonneg _))).trans_eq ?_
      ring
    refine (sum_le_sum fun Y _ => hterm Y).trans ?_
    rw [← mul_sum]
    have h5 : 0 ≤ 1 + B * S := by positivity
    refine (mul_le_mul_of_nonneg_left (hsumc (by linarith))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB (sq_nonneg _)) h5) he0) ht0)).trans_eq
      (by ring)
  have hpne : p ≠ 0 := norm_pos_iff.mp hp0
  have hT : ‖D.pred V x‖ = 1 := by
    change ‖‖p‖⁻¹ • p‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp0.ne']
  rw [defect_identity D V w hw hrow x hpne (generator V w X), norm_smul, norm_inv, norm_norm]
  have hinv : ‖p‖⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) (hp x)).trans (by norm_num)
  refine (mul_le_mul hinv ((GradPathEstimates.norm_proj_le _ _ hT).trans hsum)
    (norm_nonneg _) (by norm_num)).trans_eq ?_
  ring

end SigmaModel.GradResponseVelocity
