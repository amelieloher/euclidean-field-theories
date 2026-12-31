module

public import SigmaModel.Proofs.Cost.Adjoint.Arrays
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import Mathlib.MeasureTheory.Function.L2Space

/-! Integrated conditional square norms for the slow tests (L4753, L4923–L4926, L4940). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CostAdjoint

open FormCalc Bg

/-- The square of the extended L² norm is the integral of the squared norm. -/
theorem eLpNorm_two_sq {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℕ) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  rw [← ENNReal.rpow_natCast, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by norm_num) (by norm_num) hf, ← ENNReal.rpow_mul]
  norm_num

section Class

variable {ι : Type*} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}

/-- Square norm of a class in terms of its representative, also for extended integrals. -/
theorem class_lintegral_sq {V : FormSp ℝ ν p} {W : Config ι n → Idx ι n p → ℝ}
    (h : IsClass V W) :
    ENNReal.ofReal (‖V‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖arr (W q)‖ ^ 2) ∂ν := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2]
  change ENNReal.ofReal ‖V.val‖ ^ 2 = _
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    eLpNorm_congr_ae h]
  exact eLpNorm_two_sq ((Lp.memLp V.val).aestronglyMeasurable.congr h)

/-- Projection of a measurable array is contractive, including the default on non-L² arrays. -/
theorem cls_lintegral_sq_le (W : Config ι n → Idx ι n p → ℝ) :
    ENNReal.ofReal (‖cls ν W‖ ^ 2) ≤ ∫⁻ q, ENNReal.ofReal (‖arr (W q)‖ ^ 2) ∂ν := by
  classical
  by_cases h : MemLp (fun q => arr (W q)) 2 ν
  · rw [cls, dite_eq_left h]
    apply le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      ((formSpace ℝ ν p).norm_orthogonalProjectionOnto_apply_le (h.toLp _)) 2))
    rw [ENNReal.ofReal_pow (norm_nonneg _) 2, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae h.coeFn_toLp]
    exact (eLpNorm_two_sq h.aestronglyMeasurable).le
  · simp [cls, h]

end Class

variable {n p t w : ℕ} {β : ℝ} (Q : Finset (Site t w))
local notation "Ω" => Config (Site t w) n
variable {μ : Measure (Config (Site t w) n)}

/-- Nonnegative Fubini for a Gibbs update. -/
theorem lintegral_cond (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ η, ∫⁻ q, f (glue Q q η) ∂condLaw β Q η ∂μ) = ∫⁻ η, f η ∂μ := by
  obtain ⟨κ, _, hk⟩ := CondUpdateKernel.proof n t w hn β Q
  have hb : μ.bind (⇑κ) = μ :=
    (congrArg (fun k : Ω → Measure Ω => μ.bind k) (funext hk)).trans hμ
  have he (η : Ω) : (∫⁻ q, f q ∂κ η) =
      ∫⁻ q, f (glue Q q η) ∂condLaw β Q η :=
    (congrArg (fun ρ : Measure Ω => ∫⁻ q, f q ∂ρ) (hk η)).trans
      (lintegral_map hf (continuous_glue Q η).measurable)
  calc
    _ = ∫⁻ η, ∫⁻ q, f q ∂κ η ∂μ :=
      lintegral_congr fun η => (he η).symm
    _ = ∫⁻ q, f q ∂μ.bind (⇑κ) :=
      (Measure.lintegral_bind κ.measurable.aemeasurable hf.aemeasurable).symm
    _ = _ := congrArg (fun ρ : Measure Ω => ∫⁻ q, f q ∂ρ) hb

/-- The restricted input class has its integrated square bounded by the local array norm. -/
theorem boxCls_lintegral_le (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (Φ : Ω → Idx (Site t w) n p → ℝ) (hΦ : Measurable Φ) :
    let loc := fun η => arr (fun I : Idx Q n p => Φ η (idxIn Q I))
    (∫⁻ η, ENNReal.ofReal (‖boxCls β Q Φ η‖ ^ 2) ∂μ) ≤
      eLpNorm loc 2 μ ^ (2 : ℕ) := by
  intro loc
  have hl : Measurable loc := FibreFields.continuous_arr.measurable.comp
    (Measurable.of_eval fun I => (measurable_pi_apply _).comp hΦ)
  let f (η : Ω) := ENNReal.ofReal (‖loc η‖ ^ 2)
  have hf : Measurable f := (hl.norm.pow_const 2).ennreal_ofReal
  have hnorm := eLpNorm_two_sq (μ := μ) (f := loc) hl.aestronglyMeasurable
  have hF := lintegral_cond (β := β) (μ := μ) Q hn hμ f hf
  rw [hnorm, ← hF]
  exact lintegral_mono fun η => cls_lintegral_sq_le (boxArr Q Φ η)

/-- The global square integral of a zero-extended class representative equals its fibre energy. -/
theorem extendArray_lintegral_eq [NeZero t] [NeZero w] (hn : 0 < n)
    (hμ : μ.bind (condUpdate β Q) = μ)
    (V : Ω → Idx Q n p → ℝ) (hV : Measurable V)
    (hc : ∀ η, IsClass (boxCls β Q (fun q => extendArray Q (V q)) η)
      (boxArr Q (fun q => extendArray Q (V q)) η)) :
    eLpNorm (fun q => arr (extendArray Q (V q))) 2 μ ^ (2 : ℕ) =
      ∫⁻ η, ENNReal.ofReal (‖boxCls β Q (fun q => extendArray Q (V q)) η‖ ^ 2) ∂μ := by
  have hm : Measurable (fun q => arr (extendArray Q (V q))) :=
    FibreFields.continuous_arr.measurable.comp ((measurable_extendArray Q).comp hV)
  let f (η : Ω) := ENNReal.ofReal (‖arr (extendArray Q (V η))‖ ^ 2)
  have hf : Measurable f := (hm.norm.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ q, f q ∂μ := eLpNorm_two_sq (μ := μ) hm.aestronglyMeasurable
    _ = ∫⁻ η, ∫⁻ q, f (glue Q q η) ∂condLaw β Q η ∂μ :=
      (lintegral_cond (β := β) (μ := μ) Q hn hμ f hf).symm
    _ = _ := by
      apply lintegral_congr
      intro η
      rw [class_lintegral_sq (hc η)]
      apply lintegral_congr
      intro q
      have he : boxArr Q (fun q => extendArray Q (V q)) η q = V (glue Q q η) :=
        funext fun I => extendArray_apply Q _ I
      rw [he]
      dsimp only [f]
      rw [norm_extendArray]

end SigmaModel.CostAdjoint
