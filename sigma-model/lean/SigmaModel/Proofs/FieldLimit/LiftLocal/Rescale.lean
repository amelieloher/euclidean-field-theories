module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.CellFinish
public import SigmaModel.Proofs.FieldLimit.LiftSums.ScaleSum

/-! FieldLiftLocal, L8008–L8033: the normalization by the microscopic length. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

open FormCalc

variable {n R : ℕ} [NeZero R]

local notation "Ω" => Config (Site R R) n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

/-- Smooth ambient gradients have finite square norm on every conditional fibre. -/
theorem gradient_box_class (hn : 0 < n) (β : ℝ) (Q : Finset (Site R R))
    (G : (Site R R → Amb n) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    Measurable (fieldGradient G) ∧
      ∀ η, MemLp (fun q => arr (boxArr Q (fieldGradient G) η q)) 2 (condLaw β Q η) := by
  have hc := FieldCellResidual.continuous_gradArray G hG
  refine ⟨hc.measurable, fun η => bounded_box_memLp hn β Q _ hc.measurable ?_ η⟩
  have h (I : Idx (Site R R) n 1) := isCompact_univ.exists_bound_of_continuousOn
    ((continuous_apply I).comp hc).continuousOn
  choose C hC using h
  exact ⟨∑ I, max 0 (C I), fun q I => (hC I q trivial).trans
    ((le_max_right _ _).trans
      (Finset.single_le_sum (fun I _ => le_max_left _ _) (Finset.mem_univ I)))⟩

/-- Rescaling a differentiable field test rescales its conditional gradient. -/
theorem gradient_box_scale (hn : 0 < n) (β : ℝ) (Q : Finset (Site R R))
    (G : (Site R R → Amb n) → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (a : ℝ) (η : Ω) :
    boxCls β Q (fieldGradient (fun q => a * G q)) η =
      a • boxCls β Q (fieldGradient G) η := by
  have he : fieldGradient (fun q => a * G q) = a • fieldGradient G := by
    funext q I
    simp only [fieldGradient,oneArr]
    rw [fderiv_const_mul (hG.differentiable (by simp) _)]
    rfl
  rw [he]
  unfold boxCls
  rw [show boxArr Q (a • fieldGradient G) η = a • boxArr Q (fieldGradient G) η from rfl]
  exact CostFixedRotation.cls_smul _ _ ((gradient_box_class hn β Q G hG).2 η)

/-- The time normalization converts the unit-cell estimate to the field estimate. -/
theorem field_cell_scale (hn : 0 < n) (β r m t s p E : ℝ) (hm : 0 < m)
    (hscale : Real.sqrt (pointTime β r) * s = m*t)
    (Q : Finset (Site R R)) (W : Field) (G : (Site R R → Amb n) → ℝ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (he : eLpNorm (fun η => ‖t⁻¹ • pointProjection β Q W η -
      t • boxCls β Q (fieldGradient G) η‖) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal E) :
    eLpNorm (fun η => ‖Real.sqrt (pointTime β r) •
      boxCls β Q (fieldGradient (fun q => s*G q)) η -
      (m/t) • pointProjection β Q W η‖) (ENNReal.ofReal p) (torusLaw β R R n) ≤
      ENNReal.ofReal (m*E) := by
  have h (η : Ω) : ‖Real.sqrt (pointTime β r) •
      boxCls β Q (fieldGradient (fun q => s*G q)) η -
      (m/t) • pointProjection β Q W η‖ =
      m * ‖t⁻¹ • pointProjection β Q W η - t • boxCls β Q (fieldGradient G) η‖ := by
    rw [gradient_box_scale hn β Q G hG s, smul_smul, hscale, norm_sub_rev, div_eq_mul_inv,
      ← smul_smul, ← smul_smul]
    rw [show m • (t⁻¹ • pointProjection β Q W η) -
      m • (t • boxCls β Q (fieldGradient G) η) =
      m • (t⁻¹ • pointProjection β Q W η - t • boxCls β Q (fieldGradient G) η) from
        (smul_sub _ _ _).symm, norm_smul, Real.norm_of_nonneg hm.le]
  simp_rw [h]
  change eLpNorm (m • (fun η => ‖t⁻¹ • pointProjection β Q W η -
      t • boxCls β Q (fieldGradient G) η‖)) _ _ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hm.le, ENNReal.ofReal_mul hm.le]
  gcongr

end SigmaModel.FieldLiftLocalAux
