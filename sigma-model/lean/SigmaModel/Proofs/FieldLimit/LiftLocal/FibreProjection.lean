module

public import SigmaModel.Proofs.FieldLimit.LiftSums.FibreProjection
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Limits
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Field

/-! Joint gradient projection representatives for the cell-to-box estimate L8024–L8033.
The countable-core argument adapts this repository's FibreFields/Approximation.lean. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace SigmaModel.FieldLiftLocalAux

open FormCalc Bg FibreFields

variable {X ι : Type} [MeasurableSpace X] [Fintype ι] {n : ℕ}

private theorem gradient_core (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (a : ℕ → Smooth ℝ ι n 0)
    (ha : (extGraph ℝ ν (fun _ => 1) 0 : Set _) ⊆
      closure (Set.range fun k => testPair ν (fun _ => 1) (a k))) :
    (pointGradientSpan ν : Set _) ⊆
      closure (Set.range fun k => (testPair ν (fun _ => 1) (a k)).snd) := by
  have he : pointGradientSpan ν =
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
  rw [he]
  apply closure_minimal _ isClosed_closure
  rintro d ⟨p, hp, rfl⟩
  have hc := (WithLp.sndL 2 ℝ (FormSp ℝ ν 0) (FormSp ℝ ν 1)).continuous
  have h := hc.continuousWithinAt.mem_closure_image (ha hp)
  rw [← Set.range_comp] at h
  exact h

private theorem core_mem_span (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (a : Smooth ℝ ι n 0) :
    (testPair ν (fun _ => 1) a).snd ∈ pointGradientSpan ν :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span
    ⟨(testPair ν (fun _ => 1) a).fst, (testPair_class ν (fun _ => 1) a).2.2⟩)

local instance (ν : Measure (Config ι n)) : CompleteSpace (pointGradientSpan ν) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private theorem score_identity {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [S.HasOrthogonalProjection] (u v : E) (hv : v ∈ S) :
    2 * ⟪u,v⟫_ℝ - ‖v‖^2 = ‖S.starProjection u‖^2 - ‖S.starProjection u - v‖^2 := by
  have hi : ⟪S.starProjection u,v⟫_ℝ = ⟪u,v⟫_ℝ := by
    rw [S.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hv]
  rw [← hi, norm_sub_sq_real]
  ring

private theorem near_score {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [S.HasOrthogonalProjection] (u : E) (v : ℕ → E)
    (hv : ∀ k, v k ∈ S) (hd : (S : Set E) ⊆ closure (Set.range v))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k, ‖S.starProjection u‖^2 - ε^2 < 2 * ⟪u,v k⟫_ℝ - ‖v k‖^2 := by
  have hp := hd (S.starProjection_apply_mem u)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp hp ε hε
  refine ⟨k, ?_⟩
  rw [score_identity S u (v k) (hv k)]
  have hd' : ‖S.starProjection u - v k‖ < ε := by
    simpa only [dist_eq_norm, norm_sub_rev] using hk
  nlinarith [norm_nonneg (S.starProjection u - v k)]

private theorem gradientProjection_approx
    (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ]
    (hκ : ∀ η, IsFiniteMeasure (κ η))
    (W : X × Config ι n → Idx ι n 1 → ℝ) (hW : Measurable W) :
    ∃ (a : ℕ → Smooth ℝ ι n 0) (s : ℕ → X → ℕ),
      (∀ j, Measurable (s j)) ∧
      (∀ η j, IsClass ((testPair (κ η) (fun _ => 1) (a (s j η))).snd)
        ((a (s j η)).ext (fun _ => 1))) ∧
      ∀ η j, ‖(pointGradientSpan (κ η)).starProjection
        (cls (κ η) (fun q => W (η,q))) -
        (testPair (κ η) (fun _ => 1) (a (s j η))).snd‖ ≤ (1/2 : ℝ)^j := by
  classical
  let instF (η : X) : IsFiniteMeasure (κ η) := hκ η
  obtain ⟨a, ha⟩ := exists_common_core (𝕜 := ℝ) (ι := ι) (n := n) (p := 0) (fun _ => 1)
  let U := fun η => cls (κ η) fun q => W (η,q)
  let P := fun η => (pointGradientSpan (κ η)).starProjection (U η)
  let v (η : X) (k : ℕ) := (testPair (κ η) (fun _ => 1) (a k)).snd
  have hclass (η : X) (k : ℕ) : IsClass (v η k) ((a k).ext (fun _ => 1)) :=
    (testPair_class (κ η) (fun _ => 1) (a k)).2.1
  have hD (k : ℕ) : Measurable fun z : X × Config ι n => (a k).ext (fun _ => 1) z.2 := by
    rw [← Smooth.val_d]
    exact (SmoothFormClass.proof ℝ ι n 1 ((a k).d (fun _ => 1)) (fun _ => 1)).2.1.measurable.comp
      measurable_snd
  let f (k : ℕ) (η : X) := 2 * ⟪U η, v η k⟫_ℝ - ‖v η k‖ ^ 2
  have hf (k : ℕ) : Measurable (f k) := by
    have hi := measurable_inner_cls_of_class κ W _ hW (hD k) _ (fun η => hclass η k)
    have hm := measurable_norm_of_class κ _ _ (hD k) (fun η => hclass η k)
    exact (measurable_const.mul hi).sub (hm.pow_const 2)
  have he (η : X) (k : ℕ) : f k η = ‖P η‖^2 - ‖P η - v η k‖^2 :=
    score_identity (pointGradientSpan (κ η)) (U η) (v η k) (core_mem_span (κ η) (a k))
  have hPm : Measurable fun η => ‖P η‖ :=
    FieldLiftSums.measurable_gradient_projection_norm κ hκ W hW
  have hex (j : ℕ) (η : X) : ∃ k, ‖P η‖^2 - ((1/2 : ℝ)^j)^2 < f k η :=
    near_score (pointGradientSpan (κ η)) (U η) (v η)
      (fun k => core_mem_span (κ η) (a k)) (gradient_core (κ η) a (ha (κ η)))
      _ (by positivity)
  let s (j : ℕ) (η : X) := Nat.find (hex j η)
  have hs (j : ℕ) : Measurable (s j) :=
    measurable_find (hex j) (fun k => measurableSet_lt
      ((hPm.pow_const 2).sub measurable_const) (hf k))
  have herr (η : X) (j : ℕ) : ‖P η - v η (s j η)‖ ≤ (1/2 : ℝ)^j := by
    have hh := Nat.find_spec (hex j η)
    change ‖P η‖^2 - ((1/2 : ℝ)^j)^2 < f (s j η) η at hh
    rw [he] at hh
    exact (le_of_lt (lt_of_not_ge fun hh' => by
      have h := pow_le_pow_left₀ (show 0 ≤ (1/2 : ℝ)^j by positivity) hh' 2
      linarith only [hh, h]))
  exact ⟨a, s, hs, fun η j => hclass η (s j η), herr⟩

private theorem measurable_grad (a : Smooth ℝ ι n 0) :
    Measurable (a.ext (fun _ => 1)) := by
  rw [← Smooth.val_d]
  exact (SmoothFormClass.proof ℝ ι n 1 (a.d (fun _ => 1)) (fun _ => 1)).2.1.measurable

private theorem measurable_selected {Y E : Type} [MeasurableSpace Y] [MeasurableSpace E]
    (a : ℕ → Y → E) (ha : ∀ k, Measurable (a k)) (s : X → ℕ) (hs : Measurable s) :
    Measurable (fun z : X × Y => a (s z.1) z.2) := by
  have hm : Measurable (fun z : ℕ × Y => a z.1 z.2) :=
    measurable_from_prod_countable_right ha
  exact hm.comp ((hs.comp measurable_fst).prodMk measurable_snd)

private theorem representative_of_limit (ν : X → Measure (Config ι n))
    (F : ℕ → X × Config ι n → Idx ι n 1 → ℝ) (hF : ∀ j, Measurable (F j))
    (P : ∀ η, FormSp ℝ (ν η) 1) (v : ∀ η, ℕ → FormSp ℝ (ν η) 1)
    (hclass : ∀ η j, IsClass (v η j) (fun q => F j (η,q)))
    (herr : ∀ η j, ‖P η - v η j‖ ≤ (1/2 : ℝ)^j) :
    ∃ V : X × Config ι n → Idx ι n 1 → ℝ, Measurable V ∧
      ∀ η, IsClass (P η) (fun q => V (η,q)) := by
  have hsum (η : X) : Summable fun j => ‖(v η j).val - (P η).val‖ := by
    refine (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num)).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    change ‖v η j - P η‖ ≤ _
    rw [norm_sub_rev]
    exact herr η j
  let F' (j : ℕ) : X × Config ι n → Arr ℝ ι n 1 := fun z => arr (F j z)
  have hF' (j : ℕ) : Measurable (F' j) := continuous_arr.measurable.comp (hF j)
  obtain ⟨Y, hY, heY⟩ := exists_measurable_fibre_limit ν F' hF'
    (fun η => (P η).val) (fun η j => (v η j).val) hclass hsum
  refine ⟨fun z I => Y z I, Measurable.of_eval fun I =>
    (PiLp.continuous_apply 2 _ I).measurable.comp hY, fun η => ?_⟩
  filter_upwards [heY η] with q hq
  rw [hq]
  apply PiLp.ext
  intro I
  simp [arr]

/-- The conditional gradient projection admits a jointly measurable array
representing its class for every finite fibre. -/
theorem gradientProjection_representative
    (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ]
    (hκ : ∀ η, IsFiniteMeasure (κ η))
    (W : X × Config ι n → Idx ι n 1 → ℝ) (hW : Measurable W) :
    ∃ V : X × Config ι n → Idx ι n 1 → ℝ, Measurable V ∧
      ∀ η, IsClass ((pointGradientSpan (κ η)).starProjection
        (cls (κ η) (fun q => W (η,q)))) (fun q => V (η,q)) := by
  obtain ⟨a, s, hs, hclass, herr⟩ := gradientProjection_approx κ hκ W hW
  let F (j : ℕ) (z : X × Config ι n) := (a (s j z.1)).ext (fun _ => 1) z.2
  have hF (j : ℕ) : Measurable (F j) := measurable_selected (fun k => (a k).ext (fun _ => 1))
    (fun k => measurable_grad (a k)) (s j) (hs j)
  exact representative_of_limit (fun η => κ η) F hF _ _ hclass herr

/-- Orthogonality to every smooth gradient suffices for orthogonality to the
closed gradient space. -/
theorem gradientProjection_zero_of_tests {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (u : FormSp ℝ ν 1)
    (h : ∀ a : Smooth ℝ ι n 0, ⟪u, (testPair ν (fun _ => 1) a).snd⟫_ℝ = 0) :
    (pointGradientSpan ν).starProjection u = 0 := by
  obtain ⟨a, ha⟩ := exists_common_core (𝕜 := ℝ) (ι := ι) (n := n) (p := 0) (fun _ => 1)
  apply (Submodule.starProjection_apply_eq_zero_iff _).2
  apply (Submodule.mem_orthogonal' _ _).2
  have hc : IsClosed {v : FormSp ℝ ν 1 | ⟪u, v⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hd := closure_minimal (s := Set.range fun k => (testPair ν (fun _ => 1) (a k)).snd)
    (fun v ⟨k,hk⟩ => hk ▸ h (a k)) hc
  intro v hv
  exact hd (gradient_core ν a (ha ν) hv)

end SigmaModel.FieldLiftLocalAux
