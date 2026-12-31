module

public import SigmaModel.Defs.Point.Prediction
public import SigmaModel.Proofs.Point.Weak.ProjectionGeometry
public import SigmaModel.Proofs.Bg.Forms.FibreFields.KernelPairing
public import SigmaModel.Proofs.Cost.ExteriorTwo.MeasureNorm

/-! Fibre projection calculus for the copy estimate of L8004–L8012.
The countable-core argument adapts Point/Weak/ProjectContract.lean. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace SigmaModel.FieldLiftSums

open FormCalc Bg FibreFields

/-- Subtraction of square-integrable component fields commutes with the form projection. -/
theorem cls_sub {ι : Type*} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}
    {U V : Config ι n → Idx ι n p → ℝ}
    (hU : MemLp (fun q => arr (U q)) 2 ν) (hV : MemLp (fun q => arr (V q)) 2 ν) :
    cls ν (U - V) = cls ν U - cls ν V := by
  have he : (fun q => arr ((U - V) q)) =
      (fun q => arr (U q)) - (fun q => arr (V q)) := by
    funext q
    apply WithLp.ofLp_injective
    funext I
    simp [arr, mul_sub]
  have hUV : MemLp (fun q => arr ((U - V) q)) 2 ν := he ▸ hU.sub hV
  rw [cls, dite_eq_left hUV, cls, dite_eq_left hU, cls, dite_eq_left hV, ← map_sub]
  congr 1
  exact (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun he))).trans
    (MemLp.toLp_sub hU hV)

private theorem gradientSpan_eq {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) :
    pointGradientSpan ν =
      ((extGraph ℝ ν (fun _ => 1) 0).map
        (WithLp.sndL 2 ℝ (FormSp ℝ ν 0) (FormSp ℝ ν 1)).toLinearMap).topologicalClosure := by
  unfold pointGradientSpan
  congr 1
  rw [← Submodule.span_eq ((extGraph ℝ ν (fun _ => 1) 0).map _)]
  congr 1
  ext d
  change (∃ f, WithLp.toLp 2 (f, d) ∈ extGraph ℝ ν (fun _ => 1) 0) ↔
    ∃ p ∈ extGraph ℝ ν (fun _ => 1) 0, p.snd = d
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨WithLp.toLp 2 (f, d), hf, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.fst, hp⟩

private theorem gradient_core_dense {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (a : ℕ → Smooth ℝ ι n 0)
    (ha : (extGraph ℝ ν (fun _ => 1) 0 : Set _) ⊆
      closure (Set.range fun k => testPair ν (fun _ => 1) (a k))) :
    (pointGradientSpan ν : Set _) ⊆
      closure (Set.range fun k => (testPair ν (fun _ => 1) (a k)).snd) := by
  rw [gradientSpan_eq ν]
  apply closure_minimal _ isClosed_closure
  rintro d ⟨p, hp, rfl⟩
  have hc := (WithLp.sndL 2 ℝ (FormSp ℝ ν 0) (FormSp ℝ ν 1)).continuous
  have h := hc.continuousWithinAt.mem_closure_image (ha hp)
  rw [← Set.range_comp] at h
  exact h

private theorem core_mem_span {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν] (a : Smooth ℝ ι n 0) :
    (testPair ν (fun _ => 1) a).snd ∈ pointGradientSpan ν :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨(testPair ν (fun _ => 1) a).fst, (testPair_class ν (fun _ => 1) a).2.2⟩)

local instance {ι : Type*} [Fintype ι] {n : ℕ} (ν : Measure (Config ι n)) :
    CompleteSpace (pointGradientSpan ν) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Gradient projection norms are measurable over a kernel of finite spin laws. -/
theorem measurable_gradient_projection_norm {X ι : Type} [MeasurableSpace X] [Fintype ι]
    {n : ℕ} (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ]
    (hκ : ∀ η, IsFiniteMeasure (κ η))
    (W : X × Config ι n → Idx ι n 1 → ℝ) (hW : Measurable W) :
    Measurable fun η =>
      ‖(pointGradientSpan (κ η)).starProjection (cls (κ η) (fun q => W (η, q)))‖ := by
  let instF (η : X) : IsFiniteMeasure (κ η) := hκ η
  obtain ⟨a, ha⟩ := exists_common_core (𝕜 := ℝ) (ι := ι) (n := n) (p := 0) (fun _ => 1)
  let v (η : X) (k : ℕ) := (testPair (κ η) (fun _ => 1) (a k)).snd
  have hclass (k : ℕ) (η : X) : IsClass (v η k) ((a k).ext (fun _ => 1)) :=
    (testPair_class (κ η) (fun _ => 1) (a k)).2.1
  have hD (k : ℕ) : Measurable fun z : X × Config ι n => (a k).ext (fun _ => 1) z.2 := by
    rw [← Smooth.val_d]
    have hc := (SmoothFormClass.proof ℝ ι n 1 ((a k).d (fun _ => 1)) (fun _ => 1)).2.1
    exact hc.measurable.comp measurable_snd
  let score (k : ℕ) (η : X) :=
    ENNReal.ofReal (2 * ⟪cls (κ η) (fun q => W (η, q)), v η k⟫_ℝ - ‖v η k‖ ^ 2)
  have hs (k : ℕ) : Measurable (score k) := by
    have hi := measurable_inner_cls_of_class κ W _ hW (hD k) _ (hclass k)
    have hm := measurable_norm_of_class κ _ _ (hD k) (hclass k)
    exact ((measurable_const.mul hi).sub (hm.pow_const 2)).ennreal_ofReal
  have he (η : X) :
      ‖(pointGradientSpan (κ η)).starProjection (cls (κ η) (fun q => W (η, q)))‖ =
        Real.sqrt ((⨆ k, score k η).toReal) := by
    let P := pointGradientSpan (κ η)
    let := (Submodule.isClosed_topologicalClosure _ :
      IsClosed (P : Set (FormSp ℝ (κ η) 1))).completeSpace_coe
    have hh := PointWeakAux.projection_norm_sq_eq_iSup P
      (cls (κ η) (fun q => W (η, q))) (v η)
      (fun k => core_mem_span (κ η) (a k)) (gradient_core_dense (κ η) a (ha (κ η)))
    change ENNReal.ofReal (‖P.starProjection (cls (κ η) (fun q => W (η, q)))‖ ^ 2) =
      ⨆ k, score k η at hh
    rw [← hh, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  simp_rw [he]
  exact Real.continuous_sqrt.measurable.comp (Measurable.iSup hs).ennreal_toReal

/-- Squared residual norm expressed using four ordinary and projected norms. -/
theorem norm_sub_projection_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Submodule ℝ E) [P.HasOrthogonalProjection] (a c : ℝ) (u v : E) :
    ‖a • u - c • P.starProjection v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + c ^ 2 * ‖P.starProjection v‖ ^ 2 -
        a * c * (‖P.starProjection u‖ ^ 2 + ‖P.starProjection v‖ ^ 2 -
          ‖P.starProjection (u - v)‖ ^ 2) := by
  have hi : ⟪P.starProjection u, P.starProjection v⟫_ℝ =
      ⟪u, P.starProjection v⟫_ℝ := by
    rw [P.inner_starProjection_left_eq_right,
      P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem v)]
  have he := norm_sub_sq_real (P.starProjection u) (P.starProjection v)
  rw [hi, ← map_sub] at he
  rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    he, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- Measurability of a residual between a field and a projected field on finite fibres. -/
theorem measurable_gradient_residual_norm {X ι : Type} [MeasurableSpace X] [Fintype ι]
    {n : ℕ} (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ]
    (hκ : ∀ η, IsFiniteMeasure (κ η))
    (W V : X × Config ι n → Idx ι n 1 → ℝ) (hW : Measurable W) (hV : Measurable V)
    (hW₂ : ∀ η, MemLp (fun q => arr (W (η, q))) 2 (κ η))
    (hV₂ : ∀ η, MemLp (fun q => arr (V (η, q))) 2 (κ η)) (a c : ℝ) :
    Measurable fun η =>
      ‖a • cls (κ η) (fun q => W (η, q)) -
        c • (pointGradientSpan (κ η)).starProjection (cls (κ η) (fun q => V (η, q)))‖ := by
  have h₁ := CostExteriorTwo.measurable_norm_cls κ hκ W hW
  have h₂ := measurable_gradient_projection_norm κ hκ W hW
  have h₃ := measurable_gradient_projection_norm κ hκ V hV
  have h₄ := measurable_gradient_projection_norm κ hκ (W - V) (hW.sub hV)
  have hm := ((measurable_const (a := a ^ 2)).mul (h₁.pow_const 2)).add
    ((measurable_const (a := c ^ 2)).mul (h₃.pow_const 2)) |>.sub
      ((measurable_const (a := a * c)).mul
        (((h₂.pow_const 2).add (h₃.pow_const 2)).sub (h₄.pow_const 2)))
  convert Real.continuous_sqrt.measurable.comp hm using 1
  funext η
  rw [← Real.sqrt_sq (norm_nonneg
    (a • cls (κ η) (fun q => W (η, q)) -
      c • (pointGradientSpan (κ η)).starProjection (cls (κ η) (fun q => V (η, q)))))]
  congr 1
  rw [norm_sub_projection_sq (pointGradientSpan (κ η)) a c
    (cls (κ η) (fun q => W (η, q))) (cls (κ η) (fun q => V (η, q)))]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [← cls_sub (hW₂ η) (hV₂ η)]
  rfl

end SigmaModel.FieldLiftSums
