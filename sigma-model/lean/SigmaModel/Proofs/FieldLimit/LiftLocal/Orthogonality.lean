module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.CellProjection
public import SigmaModel.Proofs.Bg.Forms.Fibres.SmoothFormFix
public import SigmaModel.Proofs.FormCalc.Subdivision.Integral
public import SigmaModel.Proofs.FieldLimit.CellSum.Proof
public import SigmaModel.Proofs.Cost.Budget.BoxPairingTools
public import SigmaModel.Proofs.Cost.FixedRotation.Norm
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! FieldLiftLocal, L8024–L8028: conditional orthogonality on nested Gibbs regions. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace SigmaModel.FieldLiftLocalAux

open FormCalc Bg Bg.FibreFields FormCalc.Subdivision FormCalc.NormDualTools FieldCellSum

variable {n R : ℕ}

local notation "Ω" => Config (Site R R) n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

private theorem arr_one_inner {ι : Type} [Fintype ι] (W V : Idx ι n 1 → ℝ) :
    ⟪arr W, arr V⟫_ℝ = ∑ I, W I * V I := by
  simp [PiLp.inner_apply, RCLike.inner_apply, arr, mul_comm]

private theorem cell_inner {Z Q : Finset (Site R R)} (hZ : Z ⊆ Q)
    (U : Field) (hs : ∀ q x, x ∉ Z → ∀ i, U q (fun _ => (x,i)) = 0)
    (D : Idx Q n 1 → ℝ) (q : Ω) :
    let e : Z → Q := fun x => ⟨x.val,hZ x.property⟩
    ⟪localArray Q U q, arr D⟫_ℝ =
      ⟪localArray Z U q, arr (fun I => D (fun k => (e (I k).1,(I k).2)))⟫_ℝ := by
  intro e
  simp only [localArray, arr_one_inner, sum_one_index]
  let f (x : Q) := ∑ j : Fin n, U q (fun _ => (x.val,j)) * D (fun _ => (x,j))
  change ∑ x : Q, f x = ∑ x : Z, f (e x)
  rw [← Finset.sum_image (s := Finset.univ) (f := f)
    (show Function.Injective e from fun x y h =>
      Subtype.ext (congrArg (fun y : Q => y.val) h)).injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  have hx' : x.val ∉ Z := by
    intro h
    exact hx (Finset.mem_image.mpr ⟨⟨x.val,h⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
  simp [f, hs q x.val hx']

private theorem cell_test_orthogonal (hn : 0 < n) (β : ℝ) (Z : Finset (Site R R))
    (U : Field) (η : Ω) (hU : MemLp (fun q => arr (boxArr Z U η q)) 2 (condLaw β Z η))
    (hproj : pointProjection β Z U η = 0) (a : Smooth ℝ Z n 0) :
    (∫ q, ⟪arr (boxArr Z U η q), arr (a.ext (fun _ => 1) q)⟫_ℝ ∂condLaw β Z η) = 0 := by
  let ν := condLaw β Z η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Z η
  let : CompleteSpace (pointGradientSpan ν) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let D := (testPair ν (fun _ => 1) a).snd
  have hD : D ∈ pointGradientSpan ν :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨(testPair ν (fun _ => 1) a).fst, (testPair_class ν (fun _ => 1) a).2.2⟩)
  have hi := FibreFields.inner_cls_of_class (boxArr Z U η) (a.ext (fun _ => 1)) D
    (testPair_class ν (fun _ => 1) a).2.1
  rw [ite_eq_left hU] at hi
  rw [← hi]
  have h := (pointGradientSpan ν).inner_starProjection_left_eq_right
    (boxCls β Z U η) D
  rw [(pointGradientSpan ν).starProjection_eq_self_iff.mpr hD] at h
  change ⟪pointProjection β Z U η,D⟫_ℝ = ⟪boxCls β Z U η,D⟫_ℝ at h
  rw [hproj, inner_zero_left] at h
  exact h.symm

private theorem outer_test_orthogonal (hn : 0 < n) (β : ℝ)
    {Z Q : Finset (Site R R)} (hZ : Z ⊆ Q) (U : Field) (hU : Measurable U)
    (hs : ∀ q x, x ∉ Z → ∀ i, U q (fun _ => (x,i)) = 0)
    (η : Ω) (hη : MemLp (fun q => localArray Q U (glue Q q η)) 2 (condLaw β Q η))
    (hproj : ∀ θ, pointProjection β Z U θ = 0) (a : Smooth ℝ Q n 0) :
    ⟪boxCls β Q U η, (testPair (condLaw β Q η) (fun _ => 1) a).snd⟫_ℝ = 0 := by
  have hUarr := localArray_measurable (Q := Q) U hU
  let ν := condLaw β Q η
  let ν' := condUpdate β Q η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  let : IsProbabilityMeasure ν' := by unfold ν' condUpdate; infer_instance
  have hν' : ν'.bind (condUpdate β Z) = ν' := (CondTower.proof n R R hn β Z Q hZ η).1
  have hmem' : MemLp (localArray Q U) 2 ν' :=
    (memLp_map_measure_iff hUarr.aestronglyMeasurable
      (continuous_glue Q η).measurable.aemeasurable).2 hη
  have hmemZ := memLp_restrict_subset hZ U hU hmem'
  have hcell := ConditionalWave.ae_memLp_glue hn Z hν' _
    (localArray_measurable (Q := Z) U hU) hmemZ
  let D := a.ext (fun _ => 1)
  let f (θ : Ω) := ⟪localArray Q U θ, arr (D (Q.restrict θ))⟫_ℝ
  have hd : Continuous D := by
    rw [show D = a.ext (fun _ => 1) from rfl, ← Smooth.val_d]
    exact (SmoothFormClass.proof ℝ Q n 1 (a.d (fun _ => 1)) (fun _ => 1)).2.1
  have hDc : Continuous (fun θ : Ω => arr (D (Q.restrict θ))) :=
    FibreFields.continuous_arr.comp (hd.comp (continuous_pi fun x => continuous_apply x.val))
  have hf : Measurable f := hUarr.inner hDc.measurable
  have hfi : Integrable f ν' := by
    have hDmem := hDc.memLp_of_hasCompactSupport (μ := ν')
      (p := 2) (HasCompactSupport.of_compactSpace _)
    apply (L2.integrable_inner (hmem'.toLp _) (hDmem.toLp _)).congr
    filter_upwards [hmem'.coeFn_toLp, hDmem.coeFn_toLp] with θ h1 h2
    rw [h1,h2]
  have ht := (CondLawFubini.proof n R R hn β ν' Z hν' ℝ f hfi).2.2
  have hzero : ∀ᵐ θ ∂ν', (∫ r, f (glue Z r θ) ∂condLaw β Z θ) = 0 := by
    filter_upwards [hcell] with θ hθ
    let e : Z → Q := fun x => ⟨x.val,hZ x.property⟩
    let j (r : Config Z n) := Q.restrict (glue Z r θ)
    have hj (r : Config Z n) (x : Z) : j r (e x) = r x := glue_of_mem r θ x.property
    have hj' (r : Config Z n) (x : Q) (hx : x ∉ Set.range e) : j r x = Q.restrict θ x := by
      apply glue_of_notMem
      intro h
      exact hx ⟨⟨x.val,h⟩,Subtype.ext rfl⟩
    obtain ⟨a', _, hd'⟩ := SmoothFormFix.proof ℝ Q Z n 0 e
      (fun x y h => Subtype.ext (congrArg (fun z : Q => z.val) h)) (Q.restrict θ) j hj hj' a
    have he (r : Config Z n) : f (glue Z r θ) =
        ⟪arr (boxArr Z U θ r), arr (a'.ext (fun _ => 1) r)⟫_ℝ := by
      dsimp only [f]
      rw [cell_inner hZ U hs _ _]
      rw [show (fun I : Idx Z n 1 => D (j r) (fun k => (e (I k).1,(I k).2))) =
        a'.ext (fun _ => 1) r from funext fun I => (hd' (fun _ => 1) r I).symm]
      rfl
    simp_rw [he]
    exact cell_test_orthogonal hn β Z U θ hθ (hproj θ) a'
  rw [integral_congr_ae hzero, integral_zero] at ht
  have he : (∫ q, f q ∂ν') = ∫ q, f (glue Q q η) ∂ν :=
    integral_map (continuous_glue Q η).measurable.aemeasurable hf.aestronglyMeasurable
  rw [he] at ht
  have hi := FibreFields.inner_cls_of_class (boxArr Q U η) D (testPair ν (fun _ => 1) a).snd
    (testPair_class ν (fun _ => 1) a).2.1
  have hη' : MemLp (fun q => arr (boxArr Q U η q)) 2 ν := hη
  rw [ite_eq_left hη'] at hi
  change ⟪cls ν (boxArr Q U η), (testPair ν (fun _ => 1) a).snd⟫_ℝ = 0
  rw [hi, ht]
  apply integral_congr_ae
  filter_upwards [] with q
  dsimp only [f]
  rw [restrict_glue η q]
  rfl

/-- A field supported on a cell whose conditional gradient projection vanishes
also has zero conditional gradient projection on every containing box, almost surely. -/
theorem cellProjection_zero_outer [NeZero R] (hn : 0 < n) (β : ℝ)
    {Z Q : Finset (Site R R)} (hZ : Z ⊆ Q) (U : Field) (hU : Measurable U)
    (hs : ∀ q x, x ∉ Z → ∀ i, U q (fun _ => (x,i)) = 0)
    (hmem : MemLp (localArray Q U) 2 (torusLaw β R R n))
    (hproj : ∀ η, pointProjection β Z U η = 0) :
    ∀ᵐ η ∂torusLaw β R R n, pointProjection β Q U η = 0 := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  have hG := (TorusDisintegration.proof n hn β R R).2 Q
  have hUarr := localArray_measurable (Q := Q) U hU
  filter_upwards [ConditionalWave.ae_memLp_glue hn Q hG _ hUarr hmem] with η hη
  let : IsProbabilityMeasure (condLaw β Q η) := isProbabilityMeasure_condLaw hn β Q η
  unfold pointProjection
  exact gradientProjection_zero_of_tests (boxCls β Q U η)
    (outer_test_orthogonal hn β hZ U hU hs η hη hproj)

/-- Enlarging the component array of a supported field preserves its L² norm. -/
theorem localArray_memLp_of_support {Z Q : Finset (Site R R)} (hZ : Z ⊆ Q)
    (U : Field) (hU : Measurable U)
    (hs : ∀ q x, x ∉ Z → ∀ i, U q (fun _ => (x,i)) = 0)
    (μ : Measure Ω) (hm : MemLp (localArray Z U) 2 μ) :
    MemLp (localArray Q U) 2 μ := by
  apply hm.of_le (localArray_measurable U hU).aestronglyMeasurable
  exact .of_forall fun q => by
    have he : ‖localArray Q U q‖^2 = ‖localArray Z U q‖^2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact cell_inner hZ U hs (fun I => U q (boxIndex Q I)) q
    exact le_of_sq_le_sq he.le (norm_nonneg _)

/-- Replacing the field on one cell by its conditional gradient representative
does not change its projection on the enclosing box. -/
theorem cellProjection_replace_outer [NeZero R] (hn : 0 < n) (β : ℝ)
    {Z Q : Finset (Site R R)} (hZ : Z ⊆ Q) (U V : Field)
    (hU : Measurable U) (hV : Measurable V)
    (hsU : ∀ q x, x ∉ Z → ∀ i, U q (fun _ => (x,i)) = 0)
    (hsV : ∀ q x, x ∉ Z → ∀ i, V q (fun _ => (x,i)) = 0)
    (hmemU : MemLp (localArray Q U) 2 (torusLaw β R R n))
    (hmemV : MemLp (localArray Q V) 2 (torusLaw β R R n))
    (hU₂ : ∀ η, MemLp (fun q => arr (boxArr Z U η q)) 2 (condLaw β Z η))
    (hrep : ∀ η, IsClass (pointProjection β Z U η) (boxArr Z V η)) :
    ∀ᵐ η ∂torusLaw β R R n, pointProjection β Q U η = pointProjection β Q V η := by
  let W := U - V
  have hW : Measurable W := hU.sub hV
  have hsW (q : Ω) (x : Site R R) (hx : x ∉ Z) (i : Fin n) :
      W q (fun _ => (x,i)) = 0 := by simp [W, hsU q x hx i, hsV q x hx i]
  have he : localArray Q W = localArray Q U - localArray Q V := by
    funext q
    apply PiLp.ext
    intro I
    simp [localArray, W, arr]
  have hm : MemLp (localArray Q W) 2 (torusLaw β R R n) := he ▸ hmemU.sub hmemV
  have hp (η : Ω) : pointProjection β Z W η = 0 := by
    let S := pointGradientSpan (condLaw β Z η)
    let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    have hV₂ := class_memLp (hrep η)
    have hcls : boxCls β Z V η = pointProjection β Z U η :=
      cls_eq_of_class (hrep η)
    change S.starProjection (boxCls β Z W η) = 0
    have he : boxCls β Z W η = boxCls β Z U η - boxCls β Z V η :=
      FieldLiftSums.cls_sub (hU₂ η) hV₂
    rw [he, map_sub, hcls]
    change S.starProjection (boxCls β Z U η) -
      S.starProjection (S.starProjection (boxCls β Z U η)) = 0
    rw [S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem _), sub_self]
  have hG := (TorusDisintegration.proof n hn β R R).2 Q
  filter_upwards [cellProjection_zero_outer hn β hZ W hW hsW hm hp,
    ConditionalWave.ae_memLp_glue hn Q hG _ (localArray_measurable U hU) hmemU,
    ConditionalWave.ae_memLp_glue hn Q hG _ (localArray_measurable V hV) hmemV] with η hh h1 h2
  have he' : boxCls β Q W η = boxCls β Q U η - boxCls β Q V η :=
    FieldLiftSums.cls_sub h1 h2
  unfold pointProjection at hh ⊢
  rw [he', map_sub, sub_eq_zero] at hh
  exact hh

/-- Subdivision estimate for projected cell fields. The unprojected cell-sum
inequality applies to their measurable representatives. -/
theorem projected_cell_sum [NeZero R] (hn : 0 < n) (β p : ℝ) (hβ : 0 < β) (hp : 2 ≤ p)
    {I : Type} [Fintype I] (Q : Finset (Site R R)) (Z : I → Finset (Site R R))
    (hZ : ∀ i, Z i ⊆ Q) (hd : Pairwise fun i j => Disjoint (Z i) (Z j))
    (w : I → ℝ) (U : I → Field) (hU : ∀ i, Measurable (U i))
    (hs : ∀ i q x, x ∉ Z i → ∀ j, U i q (fun _ => (x,j)) = 0)
    (hm : ∀ i, MemLp (localArray Q (U i)) 2 (torusLaw β R R n))
    (hf : ∀ i η, MemLp (fun q => arr (boxArr (Z i) (U i) η q)) 2 (condLaw β (Z i) η))
    (A : I → ℝ) (hA : ∀ i, 0 ≤ A i ∧
      eLpNorm (pointProjectionNorm β (Z i) (U i)) (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (A i)) :
    eLpNorm (pointProjectionNorm β Q (fun q J => ∑ i, w i * U i q J))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤
        ENNReal.ofReal (Real.sqrt (∑ i, w i^2 * A i^2)) := by
  let μ := torusLaw β R R n
  choose V hV hsV hrep using fun i => cellProjection_representative hn β (Z i) (U i) (hU i)
  have hmV i : MemLp (localArray Q (V i)) 2 μ :=
    localArray_memLp_of_support (hZ i) (V i) (hV i) (hsV i) μ
      (cellProjection_memLp hn β (Z i) (U i) (V i) (hU i) (hV i)
        (memLp_restrict_subset (hZ i) (U i) (hU i) (hm i)) (hrep i))
  have hlocal i η : boxCls β (Z i) (V i) η = pointProjection β (Z i) (U i) η :=
    cls_eq_of_class (hrep i η)
  have hbound := FieldLiftCellSum.proof n R β p hβ hp I Q Z hZ hd w V
    (fun i => ⟨hV i, hsV i, by rw [show (fun q => arr (boxArr Q (V i) q (Q.restrict q))) =
      localArray Q (V i) from funext fun q => by rw [restrictField_boxArr]; rfl]; exact hmV i⟩)
    A (fun i => ⟨(hA i).1, by simp_rw [hlocal]; exact (hA i).2⟩)
  have hG := (TorusDisintegration.proof n hn β R R).2 Q
  have hrep' := ae_all_iff.2 fun i =>
    cellProjection_replace_outer hn β (hZ i) (U i) (V i) (hU i) (hV i)
      (hs i) (hsV i) (hm i) (hmV i) (hf i) (hrep i)
  have h1 := ae_all_iff.2 fun i =>
    ConditionalWave.ae_memLp_glue hn Q hG _ (localArray_measurable (U i) (hU i)) (hm i)
  have h2 := ae_all_iff.2 fun i =>
    ConditionalWave.ae_memLp_glue hn Q hG _ (localArray_measurable (V i) (hV i)) (hmV i)
  have he : pointProjectionNorm β Q (fun q J => ∑ i, w i * U i q J) =ᵐ[μ]
      pointProjectionNorm β Q (fun q J => ∑ i, w i * V i q J) := by
    filter_upwards [hrep',h1,h2] with η hη hu hv
    have hsum (F : I → Field)
        (hF : ∀ i, MemLp (fun q => arr (boxArr Q (F i) η q)) 2 (condLaw β Q η)) :
        pointProjection β Q (fun q J => ∑ i, w i * F i q J) η =
          ∑ i, w i • pointProjection β Q (F i) η := by
      unfold pointProjection boxCls
      rw [show boxArr Q (fun q J => ∑ i, w i * F i q J) η =
        fun q J => ∑ i, (w i • boxArr Q (F i) η) q J from rfl]
      rw [CostBudget.cls_finsetSum Finset.univ _ (fun i _ => by
        have he : (fun q => arr ((w i • boxArr Q (F i) η) q)) =
            w i • (fun q => arr (boxArr Q (F i) η q)) := by
          funext q
          apply PiLp.ext
          intro J
          simp [arr, mul_left_comm]
        rw [he]
        exact (hF i).const_smul (w i))]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [CostFixedRotation.cls_smul _ _ (hF i), map_smul]
    unfold pointProjectionNorm
    rw [hsum U hu, hsum V hv]
    simp_rw [hη]
  rw [eLpNorm_congr_ae he]
  exact hbound

end SigmaModel.FieldLiftLocalAux
