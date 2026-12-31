module

public import SigmaModel.Statements.Pin.Growth
public import SigmaModel.Proofs.Pin.Transport.Projection
public import SigmaModel.Proofs.Lift.Products.Measurability

/-! PinTransportError, L4619–L4624: the Lp norm of the full rotation residual. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel

open Bg PinTransportCalc

private theorem residual_aestronglyMeasurable {Ω G : Type} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} (q : Ω → Config G n) (ξ : Ω → LiftLabel G n → ℝ)
    (hq : Measurable q)
    (hv : ∀ x, AEStronglyMeasurable (fun w => liftAtSite (pinVertical (q w) (ξ w)) x) μ)
    (hh : ∀ x, AEStronglyMeasurable (fun w => liftGenerator (ξ w) x (q w x)) μ)
    (x : G) :
    AEStronglyMeasurable (fun w => liftAtSite (ξ w) x) μ := by
  apply liftAtSite_aestronglyMeasurable
  rintro ⟨y, τ⟩
  have hqj (j : Fin n) : AEStronglyMeasurable (fun w => (q w y : Amb n) j) μ := by
    apply (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_aestronglyMeasurable
    exact (measurable_subtype_coe.comp ((measurable_pi_apply y).comp hq)).aestronglyMeasurable
  have hhj (j : Fin n) :
      AEStronglyMeasurable (fun w => liftGenerator (ξ w) y (q w y) j) μ :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).comp_aestronglyMeasurable (hh y)
  have hvτ : AEStronglyMeasurable (fun w => pinVertical (q w) (ξ w) (y, τ)) μ :=
    (PiLp.continuous_apply 2 (fun _ : RotPlane n => ℝ) τ).comp_aestronglyMeasurable (hv y)
  have he : (fun w => ξ w (y, τ)) = fun w =>
      pinVertical (q w) (ξ w) (y, τ) +
        (liftGenerator (ξ w) y (q w y)) τ.1.2 * (q w y : Amb n) τ.1.1 -
        (q w y : Amb n) τ.1.2 * (liftGenerator (ξ w) y (q w y)) τ.1.1 := by
    funext w
    exact coeff_eq_vertical_add_velocity (q w) (ξ w) y τ
  rw [he]
  exact (hvτ.add ((hhj τ.1.2).mul (hqj τ.1.1))).sub ((hqj τ.1.2).mul (hhj τ.1.1))

theorem PinTransportError.proof : PinTransportError.Stmt := by
  intro Ω X instΩ instX n μ p hp q ξ hq v h hLp
  let f := fun x w => liftAtSite (ξ w) x
  have hf (x : X) : AEStronglyMeasurable (f x) μ :=
    residual_aestronglyMeasurable q ξ hq (fun y => (hLp y).1.aestronglyMeasurable)
      (fun y => (hLp y).2.aestronglyMeasurable) x
  let b := fun x w => ‖v x w‖ + ‖h x w‖
  have hb (x : X) : MemLp (b x) (ENNReal.ofReal p) μ :=
    (hLp x).1.norm.add (hLp x).2.norm
  have hdom (x : X) (w : Ω) : ‖f x w‖ ≤ ‖b x w‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_le_vertical_add_velocity (q w) (ξ w) x
  refine ⟨fun x => (hb x).of_le (hf x) (Filter.Eventually.of_forall (hdom x)), ?_⟩
  change pinSup μ p f ≤ pinSup μ p v + pinSup μ p h
  unfold pinSup
  apply Finset.sup_le
  intro x hx
  calc
    eLpNorm (f x) (ENNReal.ofReal p) μ ≤ eLpNorm (b x) (ENNReal.ofReal p) μ :=
      eLpNorm_mono (hf x) (hdom x)
    _ ≤ eLpNorm (v x) (ENNReal.ofReal p) μ + eLpNorm (h x) (ENNReal.ofReal p) μ := by
      calc
        _ ≤ eLpNorm (fun w => ‖v x w‖) (ENNReal.ofReal p) μ +
            eLpNorm (fun w => ‖h x w‖) (ENNReal.ofReal p) μ :=
          eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp)
        _ = _ := by rw [eLpNorm_norm _ (hLp x).1.aestronglyMeasurable,
            eLpNorm_norm _ (hLp x).2.aestronglyMeasurable]
    _ ≤ _ := add_le_add
      (Finset.le_sup (f := fun y => eLpNorm (v y) (ENNReal.ofReal p) μ) hx)
      (Finset.le_sup (f := fun y => eLpNorm (h y) (ENNReal.ofReal p) μ) hx)

end SigmaModel
