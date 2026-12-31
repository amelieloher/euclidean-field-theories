module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Lift.SquareSum.KernelAct

/-! Sitewise moment estimates for finite predictions and weighted fields,
used in PinLagMoments (L4668–L4677). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PinLag

variable {Ω I Y E : Type*} [MeasurableSpace Ω] [Fintype Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {p : ℝ≥0∞}

/-- The absolute row mass bounds the action on uniformly bounded sitewise moments. -/
theorem kernel_moment (hp : 1 ≤ p) (P : I → Y → ℝ) (f : Y → Ω → E)
    (x : I) {M : ℝ} {H : ℝ≥0∞} (hrow : ∑ y, |P x y| ≤ M)
    (hf : ∀ y, eLpNorm (f y) p μ ≤ H) :
    eLpNorm (liftKernelAct P f x) p μ ≤ ENNReal.ofReal M * H := by
  have he : liftKernelAct P f x = ∑ y, P x y • f y := by
    funext q
    simp [liftKernelAct]
  rw [he]
  calc
    _ ≤ ∑ y, eLpNorm (P x y • f y) p μ := by
      exact eLpNorm_sum_le hp
    _ = ∑ y, ENNReal.ofReal |P x y| * eLpNorm (f y) p μ := by
      simp [eLpNorm_const_smul, ← ofReal_norm]
    _ ≤ ∑ y, ENNReal.ofReal |P x y| * H :=
      Finset.sum_le_sum fun y _ => mul_le_mul' le_rfl (hf y)
    _ = ENNReal.ofReal (∑ y, |P x y|) * H := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => abs_nonneg _), Finset.sum_mul]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hrow) le_rfl

/-- Convert a scalar estimate on the norm of a vector field to the weighted vector moment. -/
theorem weighted_norm {w : Ω → ℝ} {f : Ω → E} (hw : Measurable w)
    (hf : AEStronglyMeasurable f μ) (hn : ∀ q, 0 ≤ w q)
    (h : MemLp (fun q => w q * ‖f q‖) p μ) :
    MemLp (fun q => w q • f q) p μ ∧
      eLpNorm (fun q => w q • f q) p μ =
        eLpNorm (fun q => w q * ‖f q‖) p μ := by
  have hm := hw.aestronglyMeasurable.smul hf
  have he : ∀ q, ‖w q • f q‖ = ‖w q * ‖f q‖‖ := by
    intro q
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn q), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hn q) (norm_nonneg _))]
  exact ⟨h.of_le hm (ae_of_all _ fun q => (he q).le),
    eLpNorm_congr_norm_ae hm h.aestronglyMeasurable (ae_of_all _ he)⟩

/-- Multiplication by a uniformly bounded nonnegative scalar preserves moments. -/
theorem bounded_weight {w : Ω → ℝ} {f : Ω → E} {M : ℝ}
    (hw : Measurable w) (hf : MemLp f p μ) (hn : ∀ q, 0 ≤ w q)
    (hM : 0 ≤ M) (hb : ∀ q, w q ≤ M) :
    MemLp (fun q => w q • f q) p μ ∧
      eLpNorm (fun q => w q • f q) p μ ≤ ENNReal.ofReal M * eLpNorm f p μ := by
  have hm := hw.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hh : ∀ᵐ q ∂μ, ‖w q • f q‖ ≤ ‖M • f q‖ := ae_of_all _ fun q => by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hn q)]
    exact mul_le_mul_of_nonneg_right ((hb q).trans (le_abs_self _)) (norm_nonneg _)
  refine ⟨(hf.const_smul M).of_le hm hh, ?_⟩
  refine (eLpNorm_mono_ae hm hh).trans_eq ?_
  change eLpNorm (M • f) p μ = _
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg hM]

end SigmaModel.PinLag
