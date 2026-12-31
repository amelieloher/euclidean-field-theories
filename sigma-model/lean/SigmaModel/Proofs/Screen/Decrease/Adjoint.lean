module
public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Statements.Screen.Bracket

/-! Adjoint identities are invariant under a positive scalar change of the law (L6029–L6032). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ScreenDecrease

open FormCalc Bg

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
  {ν : Measure (Config ι n)}

/-- Pairing the projected class of a square integrable array with a form. -/
theorem inner_cls_array {V : Config ι n → Idx ι n p → 𝕜}
    (hV : MemLp (fun q => arr (V q)) 2 ν) (W : FormSp 𝕜 ν p) :
    ⟪cls ν V, W⟫_𝕜 = ∫ q, ⟪arr (V q), W.val q⟫_𝕜 ∂ν := by
  classical
  let f := hV.toLp (fun q => arr (V q))
  have hproj := (formSpace 𝕜 ν p).starProjection_inner_eq_zero f W.val W.property
  rw [inner_sub_left, sub_eq_zero] at hproj
  change ⟪(cls ν V).val, W.val⟫_𝕜 = _
  rw [show (cls ν V).val = (formSpace 𝕜 ν p).starProjection f by
    simp only [cls, dite_eq_left hV, f, Submodule.starProjection_apply]]
  rw [← hproj, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hV.coeFn_toLp] with q hq
  rw [hq]

/-- The integral pairing against a specified form class. -/
theorem inner_cls_of_array {V W : Config ι n → Idx ι n p → 𝕜}
    (hV : MemLp (fun q => arr (V q)) 2 ν)
    (hW : IsClass (cls ν W) W) :
    ⟪cls ν V, cls ν W⟫_𝕜 = ∫ q, ⟪arr (V q), arr (W q)⟫_𝕜 ∂ν := by
  rw [inner_cls_array hV]
  apply integral_congr_ae
  filter_upwards [hW] with q hq
  rw [show (cls ν W).val q = arr (W q) from hq]

/-- It suffices to test a weak adjoint identity on smooth forms. -/
theorem adjoint_of_smooth_tests [IsFiniteMeasure ν] (w : ι → ℝ)
    (T : FormSp 𝕜 ν (p + 1)) (V : FormSp 𝕜 ν p)
    (h : ∀ a : Smooth 𝕜 ι n p, ⟪V, cls ν a.val⟫_𝕜 = ⟪T, cls ν (a.ext w)⟫_𝕜) :
    GraphAdjoint (extGraph 𝕜 ν w p) T V := by
  let L : WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)) →L[𝕜] 𝕜 :=
    (innerSL 𝕜 V).comp (WithLp.fstL 2 𝕜 _ _) -
    (innerSL 𝕜 T).comp (WithLp.sndL 2 𝕜 _ _)
  have hclosed : IsClosed (↑L.toLinearMap.ker :
      Set (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1)))) :=
    isClosed_eq L.continuous continuous_const
  have hle : extGraph 𝕜 ν w p ≤ L.toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ hclosed
    apply Submodule.span_le.mpr
    rintro Q ⟨a, ha, hb⟩
    obtain ⟨hval, hext, _⟩ := (SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
    have h₁ : Q.fst = cls ν a.val := Subtype.ext (Lp.ext (ha.trans hval.symm))
    have h₂ : Q.snd = cls ν (a.ext w) := Subtype.ext (Lp.ext (hb.trans hext.symm))
    change ⟪V, Q.fst⟫_𝕜 - ⟪T, Q.snd⟫_𝕜 = 0
    rw [h₁, h₂, h, sub_self]
  intro Q hQ
  exact sub_eq_zero.mp (hle hQ)

/-- Scaling the law does not change a smooth-source adjunction. -/
theorem adjoint_smul_law [IsFiniteMeasure ν] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (w : ι → ℝ)
    (T : Config ι n → Idx ι n (p + 1) → 𝕜) (V : Config ι n → Idx ι n p → 𝕜)
    (hT : MemLp (fun q => arr (T q)) 2 ν) (hV : MemLp (fun q => arr (V q)) 2 ν)
    (h : GraphAdjoint (extGraph 𝕜 ν w p) (cls ν T) (cls ν V)) :
    GraphAdjoint (extGraph 𝕜 (c • ν) w p) (cls (c • ν) T) (cls (c • ν) V) := by
  let : IsFiniteMeasure (c • ν) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top ν _)⟩
  apply adjoint_of_smooth_tests
  intro a
  obtain ⟨hval, hext, hg⟩ := (SmoothFormClass.proof 𝕜 ι n p a w).2.2 ν
  have h₀ := h _ hg
  change ⟪cls ν V, cls ν a.val⟫_𝕜 = ⟪cls ν T, cls ν (a.ext w)⟫_𝕜 at h₀
  rw [inner_cls_of_array hV hval, inner_cls_of_array hT hext] at h₀
  obtain ⟨hval', hext', _⟩ := (SmoothFormClass.proof 𝕜 ι n p a w).2.2 (c • ν)
  rw [inner_cls_of_array (hV.smul_measure hc) hval',
    inner_cls_of_array (hT.smul_measure hc) hext', integral_smul_measure,
    integral_smul_measure, h₀]

end SigmaModel.ScreenDecrease
