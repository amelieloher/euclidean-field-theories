module

public import SigmaModel.Proofs.Grad.PositiveForms.Prediction
public import SigmaModel.Proofs.Compact.LocalCentres.FoldedSegment
public import SigmaModel.Proofs.Compact.LocalCentres.Decay
public import SigmaModel.Proofs.Grad.PositiveForms.Geometry

/-!
# Predicted spins and rotations for GradVelocityPositiveForms
P2:L3424–3435. Centre the prediction at the anchor spin and keep the
weighted fine difference before normalization.
-/

public section

namespace SigmaModel.GradVelocityPositiveForms

open Compact Stiff Grad Bg CompactLocalCentres

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
variable {V : Config g.Y (d+1)} {E : Frame d g.X}

theorem shift_anchor {a : ℝ} (ha : 0 ≤ a) {x s : g.X}
    (hs : siteDist (g.index x) (g.index s) ≤ 1) (Y : g.Y) :
    Real.exp (a * siteDist (g.index x) Y) ≤
      Real.exp (a * siteDist (g.index s) Y) * Real.exp a := by
  have h : (siteDist (g.index x) Y : ℝ) ≤ siteDist (g.index s) Y + 1 := by
    exact_mod_cast (siteDist_triangle (g.index x) (g.index s) Y).trans (by omega)
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left h ha]

theorem predicted_anchor {a B S : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hsum : ∀ X : g.Y, ∑ Y : g.Y, Real.exp (-(a / 2) * siteDist X Y) ≤ S)
    (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)
    {x s : g.X} (hs : siteDist (g.index x) (g.index s) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ Y, ‖(V Y : Amb (d+1)) - V (g.index x)‖ ≤
      Real.exp ((a / 2) * siteDist (g.index x) Y) * t) :
    ‖D.pred V s - (V (g.index x) : Amb (d+1))‖ ≤ (2 * B * S * Real.exp (a/2)) * t := by
  let e := (V (g.index x) : Amb (d+1))
  have hE : hat e = e := by simp [hat, e]
  have hc (Y : g.Y) : ‖(V Y : Amb (d+1)) - e‖ ≤
      Real.exp ((a / 2) * siteDist (g.index s) Y) * (Real.exp (a / 2) * t) := by
    rw [← mul_assoc]
    exact (h Y).trans (mul_le_mul_of_nonneg_right (shift_anchor (by linarith) hs Y) ht)
  have hq := prediction_apply hB hsum hP hrow s (show 0 ≤ Real.exp (a / 2) * t by positivity)
    (fun Y => (V Y : Amb (d+1))) e hc
  have hb := hat_lipschitz_half (g.predict D.φ D.incoming.K V s) e
    (by linarith [hpred s]) (by dsimp [e]; rw [Tools.spin_norm]; norm_num)
  rw [hE] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hq zero_le_two).trans_eq (by ring))

theorem predicted_chord {a B S : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hsum : ∀ X : g.Y, ∑ Y : g.Y, Real.exp (-(a / 2) * siteDist X Y) ≤ S)
    (hg : g.Legal) (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)
    {x y : g.X} (hxy : siteDist x y = 1) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ Y, ‖(V Y : Amb (d+1)) - V (g.index x)‖ ≤
      Real.exp ((a / 2) * siteDist (g.index x) Y) * t) :
    ‖D.pred V y - D.pred V x‖ ≤ (2 * B * Real.exp (3 * a) * S) / g.L * t := by
  have hh := prediction_apply_sub ha hB hsum hg hP hrow hxy ht
    (fun Y => (V Y : Amb (d+1))) (V (g.index x) : Amb (d+1)) h
  have hb := hat_lipschitz_half (g.predict D.φ D.incoming.K V y) (g.predict D.φ D.incoming.K V x)
    (by linarith [hpred y]) (by linarith [hpred x])
  exact hb.trans ((mul_le_mul_of_nonneg_left hh zero_le_two).trans_eq (by ring))

theorem predicted_rotation_anchor {a B S : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hsum : ∀ X : g.Y, ∑ Y : g.Y, Real.exp (-(a / 2) * siteDist X Y) ≤ S)
    (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (w : g.Y → Amb (d+1)) {x s : g.X}
    (hs : siteDist (g.index x) (g.index s) ≤ 1) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ Y, ‖generator V w Y - generator V w (g.index x)‖ ≤
      Real.exp ((a / 2) * siteDist (g.index x) Y) * A) :
    ‖meanGenerator D V w s - generator V w (g.index x)‖ ≤ B * S * Real.exp (a/2) * A := by
  have hh := prediction_apply hB hsum hP hrow s (show 0 ≤ Real.exp (a / 2) * A by positivity)
    (generator V w) (generator V w (g.index x)) (fun Y => by
      rw [← mul_assoc]
      exact (h Y).trans (mul_le_mul_of_nonneg_right (shift_anchor (by linarith) hs Y) hA))
  exact hh.trans_eq (by ring)

private theorem projection_sum_eval (e : Sph (d+1))
    (H : g.Y → Amb (d+1) →L[ℝ] Amb (d+1)) (p : g.Y → ℝ) :
    projection e ((∑ Y, p Y • H Y : Amb (d+1) →L[ℝ] Amb (d+1)) e) =
      ∑ Y, p Y • projection e (H Y e) := by
  rw [sum_apply, map_sum]
  simp only [smul_apply, map_smul]

theorem predicted_rotation_chord {a B S : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hsum : ∀ X : g.Y, ∑ Y : g.Y, Real.exp (-(a / 2) * siteDist X Y) ≤ S)
    (hg : g.Legal) (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hrow : ∀ x, ∑ Y, g.P D.φ D.incoming.K x Y = 1)
    (w : g.Y → Amb (d+1)) {x y : g.X} (hxy : siteDist x y = 1)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ Y, ‖projection (V (g.index x)) (generator V w Y (V (g.index x))) -
        w (g.index x)‖ ≤ Real.exp ((a / 2) * siteDist (g.index x) Y) * A) :
    ‖projection (V (g.index x))
        ((meanGenerator D V w y - meanGenerator D V w x) (V (g.index x)))‖ ≤
      B * Real.exp (3 * a) * S / g.L * A := by
  unfold meanGenerator
  rw [FunLike.coe_sub, Pi.sub_apply, map_sub, projection_sum_eval, projection_sum_eval]
  exact prediction_apply_sub ha hB hsum hg hP hrow hxy hA _ _ h

end SigmaModel.GradVelocityPositiveForms
