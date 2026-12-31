module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.Orthogonality
public import SigmaModel.Proofs.FieldLimit.LiftLocal.CellGradient
public import SigmaModel.Proofs.FieldLimit.LiftLocal.CopyEstimate

/-! FieldLiftLocal, L8019–L8034: sum the scaled projected cell residuals. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

open FormCalc

variable {n R : ℕ} [NeZero R]

local notation "Ω" => Config (Site R R) n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

omit [NeZero R] in
/-- The restriction of a uniformly bounded measurable array has finite moments
on every finite probability fibre. -/
theorem bounded_box_memLp (hn : 0 < n) (β : ℝ) (Q : Finset (Site R R))
    (U : Field) (hU : Measurable U) (hbound : ∃ C : ℝ, ∀ q I, ‖U q I‖ ≤ C)
    (η : Ω) : MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η) := by
  obtain ⟨C,hC⟩ := hbound
  let : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw hn β Q η
  apply MemLp.of_eval_piLp
  intro I
  apply MemLp.of_bound
  · have h := ((measurable_pi_apply (fun k => ((I k).1.val,(I k).2))).comp
      (hU.comp (continuous_glue Q η).measurable)).aestronglyMeasurable
      (μ := condLaw β Q η)
    simpa [arr,boxArr,Function.comp_def] using h
  · exact Filter.Eventually.of_forall fun q => by
      simpa [arr, boxArr] using hC (glue Q q η) (fun k => ((I k).1.val,(I k).2))

omit [NeZero R] in
/-- The point projection is linear on fields with square integrable fibres. -/
theorem projection_sub_scaled (β : ℝ) (Q : Finset (Site R R))
    (U V : Field) (a b : ℝ) (η : Ω)
    (hU : MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η))
    (hV : MemLp (fun q => arr (boxArr Q V η q)) 2 (condLaw β Q η)) :
    pointProjection β Q (a • U - b • V) η =
      a • pointProjection β Q U η - b • pointProjection β Q V η := by
  have hm (W : Field) (c : ℝ)
      (h : MemLp (fun q => arr (boxArr Q W η q)) 2 (condLaw β Q η)) :
      MemLp (fun q => arr (boxArr Q (c • W) η q)) 2 (condLaw β Q η) := by
    have he : (fun q => arr (boxArr Q (c • W) η q)) =
        c • (fun q => arr (boxArr Q W η q)) := by
      funext q
      apply PiLp.ext
      intro I
      simp [arr,boxArr,mul_left_comm]
    rw [he]
    exact h.const_smul c
  unfold pointProjection boxCls
  rw [show boxArr Q (a • U - b • V) η =
    boxArr Q (a • U) η - boxArr Q (b • V) η from rfl,
    FieldLiftSums.cls_sub (hm U a hU) (hm V b hV)]
  rw [show boxArr Q (a • U) η = a • boxArr Q U η from rfl,
    show boxArr Q (b • V) η = b • boxArr Q V η from rfl,
    CostFixedRotation.cls_smul _ _ hU, CostFixedRotation.cls_smul _ _ hV, map_sub, map_smul,
    map_smul]

/-- Assemble the residuals using the exact gradient on the outer box. -/
theorem cell_sum_error (hn : 0 < n) (β p : ℝ) (hβ : 0 < β) (hp : 2 ≤ p)
    {I : Type} [Fintype I] (Q : Finset (Site R R)) (Z : I → Finset (Site R R))
    (hZ : ∀ i, Z i ⊆ Q) (hd : Pairwise fun i j => Disjoint (Z i) (Z j))
    (w : I → ℝ) (U V : I → Field) (a b : ℝ)
    (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (hUb : ∀ i, ∃ C : ℝ, ∀ q J, ‖U i q J‖ ≤ C)
    (hVb : ∀ i, ∃ C : ℝ, ∀ q J, ‖V i q J‖ ≤ C)
    (hsU : ∀ i q x, x ∉ Z i → ∀ j, U i q (fun _ => (x,j)) = 0)
    (hsV : ∀ i q x, x ∉ Z i → ∀ j, V i q (fun _ => (x,j)) = 0)
    (hfixed : ∀ i η, pointProjection β (Z i) (V i) η = boxCls β (Z i) (V i) η)
    (A : I → ℝ) (hA : ∀ i, 0 ≤ A i ∧ eLpNorm
      (fun η => ‖a • pointProjection β (Z i) (U i) η - b • boxCls β (Z i) (V i) η‖)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (A i)) :
    eLpNorm (pointProjectionNorm β Q (fun q J => ∑ i, w i * (a*U i q J-b*V i q J)))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (Real.sqrt (∑ i, w i^2*A i^2)) := by
  let W (i : I) : Field := a • U i - b • V i
  have hW (i : I) : Measurable (W i) := (hU i).const_smul a |>.sub ((hV i).const_smul b)
  have hWb (i : I) : ∃ C : ℝ, ∀ q J, ‖W i q J‖ ≤ C := by
    obtain ⟨C,hC⟩ := hUb i
    obtain ⟨D,hD⟩ := hVb i
    refine ⟨|a| * max C 0 + |b| * max D 0, fun q J => ?_⟩
    change ‖a*U i q J-b*V i q J‖ ≤ _
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hu : |U i q J| ≤ C := by simpa [Real.norm_eq_abs] using hC q J
    have hv : |V i q J| ≤ D := by simpa [Real.norm_eq_abs] using hD q J
    exact add_le_add (mul_le_mul_of_nonneg_left (hu.trans (le_max_left _ _)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hv.trans (le_max_left _ _)) (abs_nonneg _))
  have hsW (i : I) (q : Ω) (x : Site R R) (hx : x ∉ Z i) (j : Fin n) :
      W i q (fun _ => (x,j)) = 0 := by
    simp [W, hsU i q x hx j, hsV i q x hx j]
  have hmW (i : I) : MemLp (NormDualTools.localArray Q (W i)) 2 (torusLaw β R R n) := by
    let : IsProbabilityMeasure (torusLaw β R R n) := isProbabilityMeasure_torusLaw hn β R R
    obtain ⟨C,hC⟩ := hWb i
    apply MemLp.of_eval_piLp
    intro J
    have h := MemLp.of_bound ((measurable_pi_apply (NormDualTools.boxIndex Q J)).comp
      (hW i)).aestronglyMeasurable C (μ := torusLaw β R R n) (p := 2)
      (.of_forall fun q => hC q (NormDualTools.boxIndex Q J))
    simpa [NormDualTools.localArray,arr,Function.comp_def] using h
  have hpW (i : I) (η : Ω) := bounded_box_memLp hn β (Z i) (W i) (hW i) (hWb i) η
  have he (i : I) (η : Ω) : pointProjectionNorm β (Z i) (W i) η =
      ‖a • pointProjection β (Z i) (U i) η - b • boxCls β (Z i) (V i) η‖ := by
    unfold pointProjectionNorm W
    rw [projection_sub_scaled β (Z i) (U i) (V i) a b η
      (bounded_box_memLp hn β _ _ (hU i) (hUb i) η)
      (bounded_box_memLp hn β _ _ (hV i) (hVb i) η), hfixed i η]
  exact projected_cell_sum hn β p hβ hp Q Z hZ hd w W hW hsW hmW hpW A
    (fun i => ⟨(hA i).1, (eLpNorm_congr_ae (Filter.Eventually.of_forall (he i))).trans_le
      (hA i).2⟩)

/-- The cell-sum bound expressed as the difference between the projected rotation
and the gradient of the full weighted scalar test. -/
theorem weighted_gradient_residual (hn : 0 < n) (β p : ℝ) (hβ : 0 < β) (hp : 2 ≤ p)
    {I : Type} [Fintype I] (Q : Finset (Site R R)) (Z : I → Finset (Site R R))
    (hZ : ∀ i, Z i ⊆ Q) (hd : Pairwise fun i j => Disjoint (Z i) (Z j))
    (w : I → ℝ) (U : I → Field) (F : I → (Site R R → Amb n) → ℝ)
    (hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i)) (a b : ℝ)
    (hU : ∀ i, Measurable (U i))
    (hUb : ∀ i, ∃ C : ℝ, ∀ q J, ‖U i q J‖ ≤ C)
    (hsU : ∀ i q x, x ∉ Z i → ∀ j, U i q (fun _ => (x,j)) = 0)
    (hsF : ∀ i q x, x ∉ Z i → ∀ j, fieldGradient (F i) q (fun _ => (x,j)) = 0)
    (A : I → ℝ) (hA : ∀ i, 0 ≤ A i ∧ eLpNorm
      (fun η => ‖a • pointProjection β (Z i) (U i) η -
        b • boxCls β (Z i) (fieldGradient (F i)) η‖)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (A i)) :
    eLpNorm (fun η => ‖a • pointProjection β Q (fun q J => ∑ i, w i * U i q J) η -
      b • boxCls β Q (fieldGradient (fun q => ∑ i, w i * F i q)) η‖)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (Real.sqrt (∑ i, w i^2*A i^2)) := by
  let V (i : I) := fieldGradient (F i)
  let Ftot := fun q => ∑ i, w i * F i q
  let Utot : Field := fun q J => ∑ i, w i * U i q J
  have hFtot : ContDiff ℝ (⊤ : ℕ∞) Ftot :=
    ContDiff.sum fun i _ => contDiff_const.mul (hF i)
  have hVc (i : I) : Continuous (V i) := FieldCellResidual.continuous_gradArray _ (hF i)
  have hV (i : I) : Measurable (V i) := (hVc i).measurable
  have hVb (i : I) : ∃ C : ℝ, ∀ q J, ‖V i q J‖ ≤ C := by
    classical
    have h (J : Idx (Site R R) n 1) := isCompact_univ.exists_bound_of_continuousOn
      ((continuous_apply J).comp (hVc i)).continuousOn
    choose C hC using h
    exact ⟨Finset.univ.sum (fun J => max 0 (C J)), fun q J =>
      (hC J q trivial).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_univ J)))⟩
  have hf i η := fieldGradient_box_fixed hn β (Z i) (F i) (hF i) η
  have hh := cell_sum_error hn β p hβ hp Q Z hZ hd w U V a b hU hV hUb hVb hsU hsF hf A hA
  have hUt : Measurable Utot := Measurable.of_eval fun J =>
    Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply J).comp (hU i))
  have hUtb : ∃ C : ℝ, ∀ q J, ‖Utot q J‖ ≤ C := by
    choose C hC using hUb
    refine ⟨∑ i, |w i| * max 0 (C i), fun q J => ?_⟩
    unfold Utot
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC i q J).trans (le_max_right _ _)) (abs_nonneg _)
  have hVtc : Continuous (fieldGradient Ftot) :=
    FieldCellResidual.continuous_gradArray _ hFtot
  have hVtb : ∃ C : ℝ, ∀ q J, ‖fieldGradient Ftot q J‖ ≤ C := by
    classical
    have h (J : Idx (Site R R) n 1) := isCompact_univ.exists_bound_of_continuousOn
      ((continuous_apply J).comp hVtc).continuousOn
    choose C hC using h
    exact ⟨Finset.univ.sum (fun J => max 0 (C J)), fun q J =>
      (hC J q trivial).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_univ J)))⟩
  have he : (fun q J => ∑ i, w i * (a*U i q J-b*V i q J)) =
      a • Utot - b • fieldGradient Ftot := by
    funext q J
    change _ = a * Utot q J - b * fieldGradient Ftot q J
    unfold Utot Ftot
    rw [fieldGradient_sum F (fun i => (hF i).differentiable (by simp)) w q J]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [V]
    ring
  rw [he] at hh
  have hp' (η : Ω) : pointProjectionNorm β Q (a • Utot - b • fieldGradient Ftot) η =
      ‖a • pointProjection β Q Utot η - b • boxCls β Q (fieldGradient Ftot) η‖ := by
    unfold pointProjectionNorm
    rw [projection_sub_scaled β Q Utot (fieldGradient Ftot) a b η
      (bounded_box_memLp hn β Q Utot hUt hUtb η)
      (bounded_box_memLp hn β Q _ hVtc.measurable hVtb η),
      fieldGradient_box_fixed hn β Q Ftot hFtot η]
  rw [show pointProjectionNorm β Q (a • Utot - b • fieldGradient Ftot) =
    _ from funext hp'] at hh
  exact hh

end SigmaModel.FieldLiftLocalAux
