module
public import SigmaModel.Proofs.Screen.Decrease.Adjoint
public import SigmaModel.Proofs.Screen.CommTwo.AssemblyField
public import SigmaModel.Proofs.Screen.CommOne.Score
public import SigmaModel.Proofs.Screen.PairScore.VarianceBound
public import SigmaModel.Proofs.Screen.Wave.Projection
public import SigmaModel.Proofs.Cost.TraceLow.Fields
public import SigmaModel.Proofs.Screen.Commutators.Bracket
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances

/-! The two-form and the two parts of the commutator score of L6026–L6049. -/

public section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SigmaModel.ScreenDecrease
open FormCalc Bg ScreenWaveProof

variable {n t w : ℕ}

noncomputable section

/-- The commutator in the full-lattice notation required by the inverse norm. -/
@[expose] def commTwoSource (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    (A : Fin n × Fin n)
    (q : Config (Site t w) n) (I : Idx (Site t w) n 2) : ℂ :=
  ∑ P ∈ planes n ×ˢ planes n, ScreenCommTwo.commCoeff A P *
    ScreenCommTwo.wedgeField X f (planeGen P.1.1 P.1.2) (planeGen P.2.1 P.2.2) q I

theorem commTwoSource_continuous (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    (A : Fin n × Fin n) (I : Idx (Site t w) n 2) :
    Continuous (fun q => commTwoSource X f A q I) :=
  continuous_finsetSum _ fun _P _ => continuous_const.mul
    (ScreenCommTwo.wedgeField_continuous X f _ _ I)

theorem commTwoSource_box (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    (A : Fin n × Fin n) (η : Config (Site t w) n) :
    boxArr X (commTwoSource X f A) η =
      fun q I => (screenCommForm (fun x y : X => f x y) (planeGen A.1 A.2) q I : ℂ) := by
  funext q I
  exact ScreenCommTwo.commField_box X f A η q I

/-- For a given set of retained labels, the corresponding part of the score. -/
@[expose] def commOneSource (β : ℝ) (X : Finset (Site t w)) (f : Site t w → Site t w → ℝ)
    (A : Fin n × Fin n) (P : Set (Site t w))
    (q : Config (Site t w) n) (I : Idx (Site t w) n 1) : ℝ :=
  open Classical in
  if (I 0).1 ∈ P then ∑ b ∈ planes n,
    screenBoxScore β X (planeGen b.1 b.2) (fun x => f x (I 0).1) q *
      rotField (screenComm (planeGen A.1 A.2) (planeGen b.1 b.2)) q (I 0).1 (I 0).2
  else 0

theorem commOneSource_continuous (β : ℝ) (X : Finset (Site t w))
    (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n) (P : Set (Site t w))
    (I : Idx (Site t w) n 1) : Continuous fun q => commOneSource β X f A P q I := by
  classical
  unfold commOneSource
  split_ifs
  · apply continuous_finsetSum
    intro b _
    exact (ScreenCommOne.continuous_score β X _ _).mul
      ((PiLp.continuous_apply 2 _ _).comp (ScreenCommutators.rotField_continuous _ _))
  · exact continuous_const

theorem commOneSource_box (β : ℝ) (X : Finset (Site t w))
    (f : Site t w → Site t w → ℝ) (A : Fin n × Fin n) (P : Set (Site t w))
    (η : Config (Site t w) n) (q : Config X n) (I : Idx X n 1) :
    boxArr X (commOneSource β X f A P) η q I =
      open Classical in
      if (I 0).1.val ∈ P then
        (screenCommScore β (bondCount Subtype.val) (exteriorField X η)
          (fun x y : X => f x y) (planeGen A.1 A.2) q (I 0).1) (I 0).2
      else 0 := by
  classical
  unfold boxArr commOneSource
  split_ifs
  · unfold screenCommScore
    let L : Amb n →ₗ[ℝ] ℝ := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) (I 0).2).toLinearMap
    change _ = L (∑ b ∈ planes n, _)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_smul, smul_eq_mul]
    rw [ScreenPairScore.box_score_glue]
    congr 1
    unfold rotField
    rw [glue_of_mem q η (I 0).1.property]
    rfl
  · rfl

/-- Continuous real or complex array sources have square-integrable classes. -/
theorem continuous_array_memLp {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι]
    {p : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (W : Config ι n → Idx ι n p → 𝕜) (hW : ∀ I, Continuous fun q => W q I) :
    MemLp (fun q => arr (W q)) 2 ν := by
  have h : Continuous fun q => arr (W q) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I => continuous_const.mul (hW I))
  exact h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Projection onto tangential forms preserves support in a set of site labels. -/
theorem cls_supported {ι : Type} [Fintype ι] {ν : Measure (Config ι n)}
    (W : Config ι n → Idx ι n 1 → ℂ) (hW : MemLp (fun q => arr (W q)) 2 ν)
    (S : Set ι) (hS : ∀ q I, (I 0).1 ∉ S → W q I = 0) :
    cls ν W ∈ retained S := by
  classical
  let F := cls ν W
  let R := (retained S).starProjection F
  have he : ⟪F, F-R⟫_ℂ = 0 := by
    rw [inner_cls_array hW]
    apply integral_eq_zero_of_ae
    filter_upwards [retained_projection_apply S F, Lp.coeFn_sub F.val R.val] with q hq hsub
    change ⟪arr (W q), (F.val-R.val) q⟫_ℂ = 0
    rw [hsub, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    apply Finset.sum_eq_zero
    intro I _
    by_cases hi : (I 0).1 ∈ S
    · simp [R, PiLp.sub_apply, hq I, hi]
    · have hz := hS q I hi
      simp [arr, hz]
  have ho := (retained S).starProjection_inner_eq_zero F R
    ((retained S).starProjection_apply_mem F)
  change ⟪F-R,R⟫_ℂ = 0 at ho
  have hp : ⟪R,F-R⟫_ℂ = 0 := by rw [← inner_conj_symm, ho]; simp
  have hzero : F-R = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left, he, hp, sub_self]
  change F ∈ retained S
  rw [show F = R from sub_eq_zero.mp hzero]
  exact (retained S).starProjection_apply_mem _

/-- A uniform array bound also bounds the projected Hilbert norm. -/
theorem cls_norm_le {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {p : ℕ}
    {ν : Measure (Config ι n)} [IsProbabilityMeasure ν]
    (W : Config ι n → Idx ι n p → 𝕜) (hW : MemLp (fun q => arr (W q)) 2 ν)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ q, ‖arr (W q)‖ ≤ D) :
    ‖cls ν W‖ ≤ D := by
  let F := hW.toLp _
  have hp : ‖F‖ ≤ D := by
    have h' := Lp.norm_le_of_ae_bound hD (f := F) (by
      filter_upwards [hW.coeFn_toLp] with q hq
      exact hq ▸ h q)
    simpa [measureUnivNNReal] using h'
  unfold cls
  rw [dite_eq_left hW]
  exact ((formSpace 𝕜 ν p).norm_orthogonalProjectionOnto_apply_le F).trans hp

end
end SigmaModel.ScreenDecrease
