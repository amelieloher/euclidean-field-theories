module

public import SigmaModel.Proofs.Bg.Forms.FibreFields.Approximation
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Limits

/-! The conditional graph has jointly measurable representatives (L4753, L4814, L5541, L5580).
This proves `Bg.FibreField` and supplies representatives for the scalar measurability facts. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

namespace SigmaModel.Bg.FibreFields

open FormCalc

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n p : ℕ}
variable {X : Type} [MeasurableSpace X] (κ : Kernel X (Config ι n)) [IsSFiniteKernel κ]

private theorem arr_component (v : Arr 𝕜 ι n p) : arr (component v) = v := by
  have h : Real.sqrt (p.factorial : ℝ) ≠ 0 :=
    (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos p))).ne'
  apply PiLp.ext
  intro I
  simp only [arr, component, WithLp.ofLp_toLp, ← mul_assoc, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ h, RCLike.ofReal_one, one_mul]

private theorem measurable_component (g : X × Config ι n → Arr 𝕜 ι n p)
    (hg : Measurable g) : Measurable fun z => component (g z) := by
  apply Measurable.of_eval
  intro I
  exact measurable_const.mul ((PiLp.continuous_apply 2 _ I).measurable.comp hg)

private theorem measurable_selected_val (a : ℕ → Smooth 𝕜 ι n p) (s : X → ℕ)
    (hs : Measurable s) :
    Measurable fun z : X × Config ι n => arr ((a (s z.1)).val z.2) := by
  have hm : Measurable fun z : ℕ × Config ι n => arr ((a z.1).val z.2) :=
    measurable_from_prod_countable_right fun k =>
      (continuous_arr.comp (SmoothFormClass.proof 𝕜 ι n p (a k) 0).2.1).measurable
  exact hm.comp ((hs.comp measurable_fst).prodMk measurable_snd)

/-- A measurable minimal pair has representatives simultaneously on all finite-law fibres. -/
theorem exists_joint_representatives (hκ : ∀ η, IsFiniteMeasure (κ η))
    (w : ι → ℝ) (W : X × Config ι n → Idx ι n p → 𝕜) (hW : Measurable W) :
    let P := fun η => minPair (extGraph 𝕜 (κ η) w p) (cls (κ η) fun q => W (η, q))
    ∃ (Y : X × Config ι n → Idx ι n p → 𝕜)
      (T : X × Config ι n → Idx ι n (p + 1) → 𝕜),
      Measurable Y ∧ Measurable T ∧
      ∀ η, IsClass (P η).fst (fun q => Y (η, q)) ∧ IsClass (P η).snd (fun q => T (η, q)) := by
  intro P
  obtain ⟨a, s, hs, herror⟩ := exists_approximants κ hκ w W hW
  let Q := fun (η : X) (j : ℕ) => testPair (κ η) w (a (s j η))
  have hc (η : X) (j : ℕ) : IsClass (Q η j).fst (a (s j η)).val ∧
      IsClass (Q η j).snd ((a (s j η)).ext w) := by
    let _ := hκ η
    exact ⟨(testPair_class (κ η) w (a (s j η))).1,
      (testPair_class (κ η) w (a (s j η))).2.1⟩
  have hsum : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h₁ (η : X) : Summable fun j => ‖(Q η j).fst.val - (P η).fst.val‖ := by
    apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    change ‖(Q η j).fst - (P η).fst‖ ≤ _
    rw [norm_sub_rev]
    exact (WithLp.norm_fst_le _ (P η - Q η j)).trans (herror j η)
  have h₂ (η : X) : Summable fun j => ‖(Q η j).snd.val - (P η).snd.val‖ := by
    apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    change ‖(Q η j).snd - (P η).snd‖ ≤ _
    rw [norm_sub_rev]
    exact (WithLp.norm_snd_le _ (P η - Q η j)).trans (herror j η)
  obtain ⟨Y, hY, hYeq⟩ := exists_measurable_fibre_limit (fun η => κ η)
    (fun j z => arr ((a (s j z.1)).val z.2))
    (fun j => measurable_selected_val a (s j) (hs j)) (fun η => (P η).fst.val)
    (fun η j => (Q η j).fst.val) (fun η j => (hc η j).1) h₁
  obtain ⟨T, hT, hTeq⟩ := exists_measurable_fibre_limit (fun η => κ η)
    (fun j z => arr ((a (s j z.1)).ext w z.2))
    (fun j => by
      simp_rw [← Smooth.val_d]
      exact measurable_selected_val (fun k => (a k).d w) (s j) (hs j))
    (fun η => (P η).snd.val) (fun η j => (Q η j).snd.val) (fun η j => (hc η j).2) h₂
  refine ⟨fun z => component (Y z), fun z => component (T z),
    measurable_component Y hY, measurable_component T hT, fun η => ⟨?_, ?_⟩⟩
  · change (P η).fst.val =ᵐ[κ η] fun q => arr (component (Y (η, q)))
    simpa only [arr_component] using hYeq η
  · change (P η).snd.val =ᵐ[κ η] fun q => arr (component (T (η, q)))
    simpa only [arr_component] using hTeq η

end SigmaModel.Bg.FibreFields

namespace SigmaModel.Bg

theorem FibreField.proof : FibreField.Stmt := by
  intro 𝕜 _ ι _ n p X _ κ _ m _ w W hW _
  obtain ⟨Y, T, hY, hT, h⟩ :=
    FibreFields.exists_joint_representatives κ (fun _ => inferInstance) w W hW
  exact ⟨Y, T, hY, hT, Filter.Eventually.of_forall h⟩

end SigmaModel.Bg
