module

public import SigmaModel.Statements.FormCalc.Subdivision
public import SigmaModel.Proofs.Bg.Forms.FibreFields.KernelPairing

/-! Smooth dual tests for subdivision and speed comparison (L4730–L4756, L5799). -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.FormCalc.Subdivision

open Bg.FibreFields

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {ν : Measure (Config ι n)} {w : ι → ℝ}

@[expose] noncomputable def testValue (V : FormSp 𝕜 ν p) (w : ι → ℝ)
    (a : Smooth 𝕜 ι n p) : ℝ :=
  2 * RCLike.re ⟪V, cls ν a.val⟫_𝕜 - ‖cls ν a.val‖ ^ 2 - ‖cls ν (a.ext w)‖ ^ 2

private noncomputable def score (V : FormSp 𝕜 ν p)
    (P : WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))) : ℝ :=
  2 * RCLike.re ⟪WithLp.toLp 2 (V, 0), P⟫_𝕜 - ‖P‖ ^ 2

private theorem score_gap (V : FormSp 𝕜 ν p)
    {P : WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))}
    (hP : P ∈ extGraph 𝕜 ν w p) :
    score V P = minCost w V - ‖minPair (extGraph 𝕜 ν w p) V - P‖ ^ 2 := by
  have h := (extGraph 𝕜 ν w p).starProjection_inner_eq_zero (WithLp.toLp 2 (V, 0)) P hP
  rw [inner_sub_left, sub_eq_zero] at h
  rw [score, h, norm_sub_sq (𝕜 := 𝕜)]
  change 2 * RCLike.re ⟪minPair (extGraph 𝕜 ν w p) V, P⟫_𝕜 - ‖P‖ ^ 2 = _
  unfold minCost
  ring

private theorem score_test [IsFiniteMeasure ν] (V : FormSp 𝕜 ν p) (a : Smooth 𝕜 ι n p) :
    score V (testPair ν w a) = testValue V w a := by
  have h := testPair_class ν w a
  have h' := (Bg.SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
  have hv : (testPair ν w a).fst = cls ν a.val :=
    Subtype.ext (Lp.ext (h.1.trans h'.1.symm))
  have ht : (testPair ν w a).snd = cls ν (a.ext w) :=
    Subtype.ext (Lp.ext (h.2.1.trans h'.2.1.symm))
  rw [score, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  change 2 * RCLike.re (⟪V, (testPair ν w a).fst⟫_𝕜 +
    ⟪0, (testPair ν w a).snd⟫_𝕜) - (‖(testPair ν w a).fst‖ ^ 2 +
    ‖(testPair ν w a).snd‖ ^ 2) = _
  rw [hv, ht, inner_zero_left, add_zero, testValue]
  ring

/-- The smooth graph tests give exactly the squared projection norm. -/
theorem testValue_isLUB [IsFiniteMeasure ν] (V : FormSp 𝕜 ν p) (w : ι → ℝ) :
    IsLUB (Set.range (testValue V w)) (minCost w V) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [← score_test, score_gap V (testPair_class ν w a).2.2]
    exact sub_le_self _ (sq_nonneg _)
  · intro b hb
    have hcont : Continuous (score V) := by unfold score; fun_prop
    have hclosed : IsClosed {P | score V P ≤ b} := isClosed_le hcont continuous_const
    have hcore : Set.range (testPair ν w : Smooth 𝕜 ι n p → _) ⊆
        {P | score V P ≤ b} := by
      rintro _ ⟨a, rfl⟩
      change score V (testPair ν w a) ≤ b
      rw [score_test]
      exact hb (Set.mem_range_self a)
    let P := minPair (extGraph 𝕜 ν w p) V
    have hp : P ∈ extGraph 𝕜 ν w p := Submodule.starProjection_apply_mem _ _
    have hpc : P ∈ closure (Set.range (testPair ν w : Smooth 𝕜 ι n p → _)) := by
      rw [← extGraph_eq_closure ν w]
      exact hp
    have h := closure_minimal hcore hclosed hpc
    change score V P ≤ b at h
    rw [score_gap V hp] at h
    simpa [P] using h

/-- Norm square of a class in terms of the squared array norm. -/
theorem class_norm_sq {V : FormSp 𝕜 ν p} {W : Config ι n → Idx ι n p → 𝕜}
    (hV : IsClass V W) : ‖V‖ ^ 2 = ∫ q, ‖arr (W q)‖ ^ 2 ∂ν := by
  change ‖V.val‖ ^ 2 = _
  calc
    ‖V.val‖ ^ 2 = RCLike.re (∫ q, ⟪V.val q, V.val q⟫_𝕜 ∂ν) := by
      rw [← L2.inner_def]
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    _ = ∫ q, RCLike.re ⟪V.val q, V.val q⟫_𝕜 ∂ν :=
      ((RCLike.reCLM (K := 𝕜)).integral_comp_comm
        (L2.integrable_inner (𝕜 := 𝕜) V.val V.val)).symm
    _ = _ := integral_congr_ae (hV.mono fun q hq => by
      change RCLike.re ⟪V.val q, V.val q⟫_𝕜 = _
      rw [show V.val q = arr (W q) from hq, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re])

end SigmaModel.FormCalc.Subdivision
