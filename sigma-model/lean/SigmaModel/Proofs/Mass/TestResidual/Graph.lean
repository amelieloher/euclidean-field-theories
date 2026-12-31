module

public import SigmaModel.Defs.Mass.Tests
public import SigmaModel.Proofs.Mass.TestResidual.Tile

/-! Extension of the rotation pairing to the closed real graph, L6302 and L6326. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MassTestResidual

open FormCalc Bg

noncomputable section

variable {n R : ℕ} [NeZero R] {μ : Measure (Config (Site R R) n)} [IsFiniteMeasure μ]

def weightedSource (o : Site R R) (ℓ M : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (χ : Config (Site R R) n → ℝ) (q : Config (Site R R) n) :
    Idx (Site R R) n 1 → ℝ :=
  fun I => if (I 0).1 ∈ massRotationBox o ℓ M then
    χ q * (massRotationProfile o ℓ M (I 0).1 * rotField A q (I 0).1 (I 0).2)
    else 0

private theorem weightedSource_memLp (o : Site R R) (ℓ M : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (χ : Config (Site R R) n → ℝ)
    (hχ : Measurable χ) (hχ₁ : ∀ q, |χ q| ≤ 1) :
    MemLp (fun q => arr (weightedSource o ℓ M A χ q)) 2 μ := by
  let U := fun q : Config (Site R R) n =>
    arr (weightedSource o ℓ M A (fun _ => 1) q)
  have hU : Continuous U := by
    apply FibreFields.continuous_arr.comp
    apply continuous_pi
    intro I
    unfold weightedSource
    split_ifs
    · exact continuous_const.mul (continuous_const.mul (continuous_rot_component A _ _))
    · exact continuous_const
  have he (q : Config (Site R R) n) :
      arr (weightedSource o ℓ M A χ q) = χ q • U q := by
    apply PiLp.ext
    intro I
    simp only [one_arr_apply, U, PiLp.smul_apply, smul_eq_mul, weightedSource]
    split_ifs <;> simp
  simp_rw [he]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hU.continuousOn
  apply MemLp.of_bound (hχ.aestronglyMeasurable.smul hU.aestronglyMeasurable) C
  filter_upwards [] with q
  change ‖χ q • U q‖ ≤ C
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ q)).trans (hC q (Set.mem_univ q))

omit [IsFiniteMeasure μ] in
private theorem source_inner (o : Site R R) (ℓ M : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (χ : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) (D : FormSp ℝ μ 1) :
    ⟪arr (weightedSource o ℓ M A χ q), D.val q⟫_ℝ =
      χ q * massRotationAction o ℓ M A D q := by
  classical
  rw [one_inner]
  simp only [one_arr_apply, weightedSource, massRotationAction]
  rw [Finset.mul_sum]
  rw [← show Finset.univ.filter (fun x => x ∈ massRotationBox o ℓ M) =
    massRotationBox o ℓ M by ext x; simp, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x ∈ massRotationBox o ℓ M
  · simp only [hx, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp [hx]

/-- The action on a closed graph element is the continuous Hilbert pairing with a fixed source. -/
theorem action_pair (o : Site R R) (ℓ M : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (χ : Config (Site R R) n → ℝ)
    (hχ : Measurable χ) (hχ₁ : ∀ q, |χ q| ≤ 1) (D : FormSp ℝ μ 1) :
    Integrable (fun q => χ q * massRotationAction o ℓ M A D q) μ ∧
      (∫ q, χ q * massRotationAction o ℓ M A D q ∂μ) =
        ⟪cls μ (weightedSource o ℓ M A χ), D⟫_ℝ := by
  have hU := weightedSource_memLp (μ := μ) o ℓ M A χ hχ hχ₁
  have hp := L2.integrable_inner (𝕜 := ℝ) (hU.toLp _) D.val
  have he : (fun q => ⟪(hU.toLp _) q, D.val q⟫_ℝ) =ᵐ[μ]
      (fun q => χ q * massRotationAction o ℓ M A D q) := by
    filter_upwards [hU.coeFn_toLp] with q hq
    rw [hq, source_inner]
  refine ⟨hp.congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def, cls, dite_eq_left hU]
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right D _).symm

/-- It suffices to bound the continuous pairing on the smooth gradient core. -/
theorem action_of_smooth_bound (o : Site R R) (ℓ M : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (χ : Config (Site R R) n → ℝ)
    (hχ : Measurable χ) (hχ₁ : ∀ q, |χ q| ≤ 1) (C : ℝ)
    (h : ∀ v : Smooth ℝ (Site R R) n 0,
      |∫ q, χ q * massRotationAction o ℓ M A (cls μ (v.ext (fun _ => 1))) q ∂μ| ≤
        C * ‖cls μ (v.ext (fun _ => 1))‖)
    (V : extGraph ℝ μ (fun _ => 1) 0) :
    Integrable (fun q => χ q * massRotationAction o ℓ M A V.val.snd q) μ ∧
      |∫ q, χ q * massRotationAction o ℓ M A V.val.snd q ∂μ| ≤ C * ‖V.val.snd‖ := by
  let U := cls μ (weightedSource o ℓ M A χ)
  obtain ⟨hi, he⟩ := action_pair o ℓ M A χ hχ hχ₁ V.val.snd
  refine ⟨hi, ?_⟩
  rw [he]
  let S : Set (WithLp 2 (FormSp ℝ μ 0 × FormSp ℝ μ 1)) :=
    {P | |⟪U, P.snd⟫_ℝ| ≤ C * ‖P.snd‖}
  have hclosed : IsClosed S := isClosed_le
    (continuous_const.inner (WithLp.sndL 2 ℝ (FormSp ℝ μ 0) (FormSp ℝ μ 1)).continuous).abs
    (continuous_const.mul (WithLp.sndL 2 ℝ (FormSp ℝ μ 0) (FormSp ℝ μ 1)).continuous.norm)
  have hcore : Set.range (FibreFields.testPair μ (fun _ => 1) :
      Smooth ℝ (Site R R) n 0 → _) ⊆ S := by
    rintro _ ⟨v, rfl⟩
    have hc := (FibreFields.testPair_class μ (fun _ => 1) v).2.1
    have hc' := ((SmoothFormClass.proof ℝ (Site R R) n 0 v (fun _ => 1)).2.2 μ).2.1
    have hv : (FibreFields.testPair μ (fun _ => 1) v).snd = cls μ (v.ext (fun _ => 1)) :=
      Subtype.ext (Lp.ext (hc.trans hc'.symm))
    change |⟪U, (FibreFields.testPair μ (fun _ => 1) v).snd⟫_ℝ| ≤ _
    rw [hv]
    rw [← (action_pair o ℓ M A χ hχ hχ₁ (cls μ (v.ext (fun _ => 1)))).2]
    exact h v
  have hv := V.property
  change V.val ∈ (extGraph ℝ μ (fun _ => 1) 0 : Set _) at hv
  rw [FibreFields.extGraph_eq_closure] at hv
  exact closure_minimal hcore hclosed hv

end

end SigmaModel.MassTestResidual
