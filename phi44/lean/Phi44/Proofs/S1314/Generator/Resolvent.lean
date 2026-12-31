module

public import Phi44.Statements.S1314.Generator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The coercive variational problem for the closed gradient in Lemma 13.2. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Phi44.Proofs.Generator

variable (μ : Measure Field)

private abbrev Product := WithLp 2 (L2 μ × VecL2 μ)

private def graph : Submodule ℝ (Product μ) :=
  (gradGraph μ).comap
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2 μ) (VecL2 μ)).toLinearEquiv.toLinearMap

private theorem graph_closed : IsClosed (graph μ : Set (Product μ)) :=
  (Submodule.isClosed_topologicalClosure _).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2 μ) (VecL2 μ)).continuous

private def first : graph μ →L[ℝ] L2 μ :=
  (WithLp.fstL 2 ℝ (L2 μ) (VecL2 μ)).comp (graph μ).subtypeL

private def second : graph μ →L[ℝ] VecL2 μ :=
  (WithLp.sndL 2 ℝ (L2 μ) (VecL2 μ)).comp (graph μ).subtypeL

private def pullInner {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : E →L[ℝ] H) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.precompR E ((innerSL ℝ).comp A)).flip A

private def form (s : ℝ) : graph μ →L[ℝ] graph μ →L[ℝ] ℝ :=
  pullInner (second μ) + s • pullInner (first μ)

private theorem form_apply (s : ℝ) (v w : graph μ) :
    form μ s v w = ⟪second μ v, second μ w⟫_ℝ + s * ⟪first μ v, first μ w⟫_ℝ :=
  rfl

private theorem form_coercive (s : ℝ) (hs : 0 < s) : IsCoercive (form μ s) := by
  refine ⟨min s 1, lt_min hs zero_lt_one, fun v => ?_⟩
  have hn : ‖v‖ ^ 2 = ‖first μ v‖ ^ 2 + ‖second μ v‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 v.val
  rw [form_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_assoc,
    ← pow_two, hn, mul_add, add_comm]
  exact add_le_add
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right s 1) (sq_nonneg ‖second μ v‖))
    (mul_le_mul_of_nonneg_right (min_le_left s 1) (sq_nonneg ‖first μ v‖))

private theorem solve (F : L2 μ) (s : ℝ) (hs : 0 < s) :
    ∃! v : graph μ, ∀ w : graph μ, form μ s v w = ⟪F, first μ w⟫_ℝ := by
  let : CompleteSpace (graph μ) := (graph_closed μ).completeSpace_coe
  let hc := form_coercive μ s hs
  let e := hc.continuousLinearEquivOfBilin
  let v := e.symm ((first μ).adjoint F)
  have he (w : graph μ) : form μ s v w = ⟪F, first μ w⟫_ℝ := by
    calc
      form μ s v w = ⟪e v, w⟫_ℝ := (hc.continuousLinearEquivOfBilin_apply v w).symm
      _ = ⟪(first μ).adjoint F, w⟫_ℝ :=
        congrArg (fun x => ⟪x, w⟫_ℝ) (e.apply_symm_apply ((first μ).adjoint F))
      _ = _ := (first μ).adjoint_inner_left w F
  refine ⟨v, he, fun u hu => e.injective (ext_inner_right ℝ fun w => ?_)⟩
  exact (hc.continuousLinearEquivOfBilin_apply u w).trans
    ((hu w).trans ((he w).symm.trans (hc.continuousLinearEquivOfBilin_apply v w).symm))

private theorem form_swapped (s : ℝ) (v w : graph μ) :
    form μ s v w = ⟪second μ w, second μ v⟫_ℝ + s * ⟪first μ w, first μ v⟫_ℝ := by
  rw [form_apply, real_inner_comm (second μ w), real_inner_comm (first μ w)]

/-- The variational resolvent exists uniquely for the closed gradient graph. -/
public theorem grad_resolvent (F : L2 μ) (s : ℝ) (hs : 0 < s) :
    ∃! U : L2 μ, IsGradResolvent μ s F U := by
  obtain ⟨v, he, huniq⟩ := solve μ F s hs
  refine ⟨first μ v, ⟨second μ v, v.property, ?_⟩, ?_⟩
  · intro W Wv hW
    let w : graph μ := ⟨WithLp.toLp 2 (W, Wv), hW⟩
    exact (form_swapped μ s v w).symm.trans ((he w).trans (real_inner_comm W F))
  · rintro U ⟨V, hV, h⟩
    let u : graph μ := ⟨WithLp.toLp 2 (U, V), hV⟩
    have hu : u = v := huniq u fun w =>
      (form_swapped μ s u w).trans
        ((h (first μ w) (second μ w) w.property).trans (real_inner_comm F (first μ w)))
    exact congrArg (first μ) hu

end Phi44.Proofs.Generator
