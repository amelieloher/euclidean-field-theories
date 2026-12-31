module

public import Phi44Eps.Statements.Foundations.P1b.PacketAndHeatBath
public import Phi44Eps.Proofs.Foundations.HeatBathForm.Energy
import Phi44Eps.Proofs.Foundations.HeatBathForm.Abstract

/-!
# The response of the heat-bath dynamics is that of its semigroup

`HeatBathResolvent.Stmt` (paper `paper/phi44eps.tex`, lines 9344–9346 and 9383–9386). The infimum in (e.heatbath.form) is over measurable functions in `L²`, that is, over all classes. By the abstract
identities for a bounded positive operator it is attained at the resolvent, and equal to the Laplace transform of the semigroup.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Phi44Eps.Proofs

namespace HeatBathForm

variable {X : Type*} [Fintype X] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ]

/-- The functional in (e.heatbath.form) at the class of a function. -/
theorem functional_toLp (κ : ℝ) {f F : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) (hF : MemLp F 2 μ) :
    (∫ φ, (f φ - F φ) ^ 2 ∂μ) + κ⁻¹ * heatBathForm μ F = ‖hf.toLp - hF.toLp‖ ^ 2 + κ⁻¹ * ⟪hF.toLp, energyOp μ ℝ hF.toLp⟫_ℝ := by
  rw [heatBathForm_eq_inner hF, norm_sq_eq_integral]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hF.coeFn_toLp, Lp.coeFn_sub hf.toLp hF.toLp] with φ h1 h2 h3
  rw [h3, Pi.sub_apply, h1, h2]

/-- The response is the value of the functional at the resolvent. -/
theorem heatBathResponse_eq {κ : ℝ} (hκ : 0 < κ) {f : (X → ℝ) → ℝ} (hf : MemLp f 2 μ) {F : Lp ℝ 2 μ} (hF : F + κ⁻¹ • energyOp μ ℝ F = hf.toLp) :
    heatBathResponse μ κ f = ⟪hf.toLp, hf.toLp - F⟫_ℝ := by
  have hA := energyOp_isPositive μ ℝ
  have hle (G : {F : (X → ℝ) → ℝ // Measurable F ∧ MemLp F 2 μ}) : ⟪hf.toLp, hf.toLp - F⟫_ℝ ≤ (∫ φ, (f φ - G.1 φ) ^ 2 ∂μ) + κ⁻¹ * heatBathForm μ G.1 := by
    rw [functional_toLp κ hf G.2.2]
    exact le_functional hA hκ hF _
  refine le_antisymm ?_ (@le_ciInf _ _ _ ⟨⟨F, (Lp.stronglyMeasurable F).measurable, Lp.memLp F⟩⟩ _ _ hle)
  refine (ciInf_le ⟨_, Set.forall_mem_range.2 hle⟩ ⟨F, (Lp.stronglyMeasurable F).measurable, Lp.memLp F⟩).trans_eq ?_
  rw [functional_toLp κ hf (Lp.memLp F), Lp.toLp_coeFn, functional_resolvent hA hF]

end HeatBathForm

open HeatBathForm

/-- **The response of the heat-bath dynamics.** -/
theorem heatBathResolvent : Phi44Eps.HeatBathResolvent.Stmt := by
  intro X _ μ _ f
  have hA := energyOp_isPositive μ ℝ
  have hS (t : ℝ) : heatBathSemigroup μ t = NormedSpace.exp (t • -energyOp μ ℝ) := by rw [heatBathSemigroup, heatBathGenerator_eq]
  refine ⟨by rw [heatBathForm_coe, heatBathGenerator_eq, _root_.neg_apply, inner_neg_right, neg_neg], fun κ hκ => ?_⟩
  obtain ⟨F, hF⟩ := exists_resolvent hA hκ f
  have hr : heatBathResponse μ κ f = ⟪f, f - F⟫_ℝ := by
    have h := heatBathResponse_eq hκ (Lp.memLp f) (F := F) (by rwa [Lp.toLp_coeFn])
    rwa [Lp.toLp_coeFn] at h
  obtain ⟨h1, h2⟩ := integral_semigroup hA hκ hF
  simp only [hS]
  refine ⟨⟨F, ?_, ?_⟩, h1, hr.trans h2.symm⟩
  · rw [heatBathGenerator_eq, _root_.neg_apply, smul_neg, sub_neg_eq_add, hF]
  · rw [functional_toLp κ (Lp.memLp f) (Lp.memLp F), Lp.toLp_coeFn, Lp.toLp_coeFn, functional_resolvent hA hF, hr]

end Phi44Eps.Proofs
