module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Rotation
public import SigmaModel.Proofs.FieldLimit.LiftLocal.Weights

/-! FieldLiftLocal, L7999–L8012: mixed counting norms of the rotation and its differences. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

variable {Ω G : Type} [MeasurableSpace Ω] [Fintype G] [AddCommGroup G]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}

omit [Fintype G] [AddCommGroup G] in
/-- Grouping scalar plane coordinates gives the weighted rotation vector. -/
theorem liftAtSite_rotation (u : Amb n) (w : G → ℝ) (v : G → Amb n) (x : G) :
    liftAtSite (fun a : LiftLabel G n => w a.1 * rotationSite u (v a.1) a.2) x =
      w x • rotationSite u (v x) := by
  apply PiLp.ext
  intro τ
  rfl

/-- The spatial gradient bound of L8001 in terms of the two discrete weight norms. -/
theorem rotation_gradient_bound (p : ℝ) (hp : 1 ≤ p) (u : Amb n) (hu : ‖u‖ ≤ 1)
    (w : G → ℝ) (step : Fin 2 → G) (v : G → Ω → Amb n)
    (hv : ∀ x, MemLp (v x) (ENNReal.ofReal p) μ) (hunit : ∀ x q, ‖v x q‖ ≤ 1)
    (D : ℝ) (hD : 0 ≤ D)
    (hch : ∀ x a, lpNorm (v (x+step a)-v x) (ENNReal.ofReal p) μ ≤ D) :
    Bg.MixedNorm.squareNorm μ p
      (liftSpatialGrad step (fun x q => w x • rotationSite u (v x q))) ≤
      (2 * Real.sqrt (Fintype.card (Bg.RotPlane n))) *
        (Real.sqrt (∑ e : EdgeOf G, (w (e.1+step e.2)-w e.1)^2) +
        D * (Real.sqrt 2 * Real.sqrt (∑ x, w x^2))) := by
  have h := weighted_rotation_difference (μ := μ) hp u hu
    (fun e : EdgeOf G => w e.1) (fun e => w (e.1+step e.2))
    (fun e => v (e.1+step e.2)) (fun e => v e.1)
    (fun e => hv _) (fun e => hv _) (fun e => hunit _) D hD (fun e => hch _ _)
  have hw : (∑ e : EdgeOf G, w e.1^2) = 2 * ∑ x, w x^2 := by
    rw [Fintype.sum_prod_type]
    simp [Finset.mul_sum,mul_comm]
  rw [hw,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h

/-- The neighboring copy difference needs only the counting norm of the masses. -/
theorem rotation_neighbor_bound (p : ℝ) (hp : 1 ≤ p) (u : Amb n) (hu : ‖u‖ ≤ 1)
    (w : G → ℝ) (d : G) (v : G → Ω → Amb n)
    (hv : ∀ x, MemLp (v x) (ENNReal.ofReal p) μ) (hunit : ∀ x q, ‖v x q‖ ≤ 1)
    (C : ℝ) (hC : 0 ≤ C) (hch : ∀ x, lpNorm (v x-v (x+d)) (ENNReal.ofReal p) μ ≤ C) :
    Bg.MixedNorm.squareNorm μ p
      (fun x q => w x • rotationSite u (v x q) - w x • rotationSite u (v (x+d) q)) ≤
      (2 * Real.sqrt (Fintype.card (Bg.RotPlane n))) * (C * Real.sqrt (∑ x, w x^2)) := by
  have h := weighted_rotation_difference (μ := μ) hp u hu w w v (fun x => v (x+d))
    hv (fun x => hv _) hunit C hC hch
  simpa using h

end SigmaModel.FieldLiftLocalAux
