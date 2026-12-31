module

public import SigmaModel.Proofs.Lift.UncutEquivariance.ChartJets
public import SigmaModel.Proofs.Lift.FlatScore.ParentGeometry
public import SigmaModel.Proofs.Lift.Range.ChartRead
public import SigmaModel.Proofs.Lift.Range.GaussianLocal
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff

/-! Polynomial jets from smoothness of a function of the clipped chart, L4411.
Outside the clipping radius a whole site may be set to zero locally. -/

public section

open scoped RealInnerProductSpace Topology
open Filter
namespace SigmaModel

open Bg LiftFlatScore

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] {n : ℕ}

noncomputable section

namespace PinUncutLocal

private theorem clip_zero_of_large (e : Sph n) {σ : ℝ} (hσ : 0 < σ)
    (v : SpinTangent e) (hv : 2 * σ ^ 20 ≤ ‖v‖) : spinChartClip σ v = 0 := by
  obtain ⟨_, _, hc⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, _, _, hzero, _⟩ := hc 1 2 (by norm_num)
  unfold spinChartClip
  rw [hzero _ ((le_div_iff₀ (pow_pos hσ _)).mpr hv), zero_smul]

private def maskProject (D : LiftChart X Y n) (V : Config Y n) (A : Finset X) :
    (X × Fin n → ℝ) →L[ℝ] (X × Fin n → ℝ) := by
  exact ContinuousLinearMap.pi fun i =>
    if i.1 ∈ A then (EuclideanSpace.proj i.2).comp
      (((Bg.SpinTangent (V (D.parent i.1))).subtypeL.comp
        (SpinOutput.project (V (D.parent i.1)))).comp (siteVector i.1))
    else 0

omit [Fintype Y] in
private theorem maskProject_apply (D : LiftChart X Y n) (V : Config Y n) (A : Finset X)
    (z : X × Fin n → ℝ) (i : X × Fin n) :
    maskProject D V A z i = if i.1 ∈ A then
      ((spinChartProject (V (D.parent i.1)) z i.1 : Amb n) i.2) else 0 := by
  classical
  unfold maskProject
  rw [ContinuousLinearMap.pi_apply]
  split <;> rename_i h
  · have he : siteVector i.1 z = WithLp.toLp 2 (fun j => z (i.1,j)) := by
      ext j
      exact siteVector_apply _ _ _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, he]
    rfl
  · rfl

omit [Fintype Y] in
private theorem project_mask (D : LiftChart X Y n) (V : Config Y n) (A : Finset X)
    (z : X × Fin n → ℝ) (x : X) :
    spinChartProject (V (D.parent x)) (maskProject D V A z) x =
      if x ∈ A then spinChartProject (V (D.parent x)) z x else 0 := by
  classical
  let e := V (D.parent x)
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx]
    have he : WithLp.toLp 2 (fun j : Fin n => maskProject D V A z (x,j)) =
        (spinChartProject e z x : Amb n) := by
      ext j
      exact (maskProject_apply D V A z (x,j)).trans (by simp [hx, e])
    apply Subtype.ext
    change spinProj e (WithLp.toLp 2 (fun j => maskProject D V A z (x,j))) = _
    rw [he]
    have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (spinChartProject e z x).property
    simp [spinProj, hv, e]
  · rw [ite_eq_right hx]
    have he : WithLp.toLp 2 (fun j : Fin n => maskProject D V A z (x,j)) =
        (0 : Amb n) := by
      ext j
      exact (maskProject_apply D V A z (x,j)).trans (by simp [hx])
    apply Subtype.ext
    change spinProj e (WithLp.toLp 2 (fun j => maskProject D V A z (x,j))) = 0
    rw [he]
    simp [spinProj]

omit [Fintype Y] in
private theorem read_mask (D : LiftChart X Y n) (V : Config Y n) (A : Finset X)
    (hs : 0 < Real.log D.strength) (z : X × Fin n → ℝ)
    (ha : ∀ x ∉ A, 2 * (Real.log D.strength ^ 3)^20 ≤
      ‖spinChartProject (V (D.parent x)) z x‖) :
    D.read V (maskProject D V A z) = D.read V z := by
  classical
  funext x
  unfold LiftChart.read
  rw [project_mask]
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx]
    unfold spinChartPoint
    rw [clip_zero_of_large _ (pow_pos hs 3) _ (ha x hx)]
    simp [spinChartClip]

omit [Fintype Y] [DecidableEq X] in
private theorem project_continuous (D : LiftChart X Y n) (V : Config Y n) (x : X) :
    Continuous (fun z : X × Fin n → ℝ => spinChartProject (V (D.parent x)) z x) := by
  have he : (fun z : X × Fin n → ℝ => spinChartProject (V (D.parent x)) z x) =
      (SpinOutput.project (V (D.parent x))) ∘ siteVector x := by
    funext z
    apply Subtype.ext
    have he : siteVector x z = WithLp.toLp 2 (fun j => z (x,j)) := by
      ext j
      exact siteVector_apply _ _ _
    change _ = (SpinOutput.project (V (D.parent x)) (siteVector x z) : Amb n)
    rw [he]
    rfl
  rw [he]
  exact (SpinOutput.project _).continuous.comp (siteVector x).continuous

omit [Fintype Y] in
private theorem bounded_mask (D : LiftChart X Y n) (V : Config Y n)
    (hs : 0 < Real.log D.strength) (z : X × Fin n → ℝ) :
    let R := 2 * (Real.log D.strength ^ 3)^20
    ∃ A : Finset X, maskProject D V A z ∈ Metric.closedBall 0 R ∧
      ∀ᶠ y in 𝓝 z, D.read V (maskProject D V A y) = D.read V y := by
  classical
  intro R
  have hR : 0 ≤ R := by positivity
  let A := Finset.univ.filter fun x => ‖spinChartProject (V (D.parent x)) z x‖ ≤ R
  have hA (x : X) : x ∈ A ↔ ‖spinChartProject (V (D.parent x)) z x‖ ≤ R := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨A, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [maskProject_apply D V A]
    split <;> rename_i hi
    · exact (PiLp.norm_apply_le _ i.2).trans ((hA i.1).mp hi)
    · simpa using hR
  · have hlocal (x : X) : ∀ᶠ y in 𝓝 z, x ∉ A →
        R ≤ ‖spinChartProject (V (D.parent x)) y x‖ := by
      by_cases hx : x ∈ A
      · exact Filter.Eventually.of_forall fun _ hn => False.elim (hn hx)
      · have ht : R < ‖spinChartProject (V (D.parent x)) z x‖ :=
          lt_of_not_ge (fun h => hx ((hA x).mpr h))
        filter_upwards [(project_continuous D V x).norm.continuousAt.eventually
          (lt_mem_nhds ht)] with y hy _
        exact hy.le
    filter_upwards [Filter.eventually_all.mpr hlocal] with y hy
    exact read_mask D V A hs y hy

private theorem norm_comp_le {I : Type} [Fintype I]
    (f : (I → ℝ) → ℝ) (hf : ContDiff ℝ (⊤ : ENat) f)
    (T : (I → ℝ) →L[ℝ] (I → ℝ)) (z : I → ℝ) (r : ℕ)
    (B M : ℝ) (hB : 0 ≤ B) (hT : ‖T‖ ≤ M)
    (hb : ‖iteratedFDeriv ℝ r f (T z)‖ ≤ B) :
    ‖iteratedFDeriv ℝ r (f ∘ T) z‖ ≤ B * M ^ r := by
  rw [T.iteratedFDeriv_comp_right hf _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hT r) (by positivity) hB

omit [Fintype Y] in
/-- Any smooth scalar depending only on the radially clipped parent readout has bounded
derivatives at every order, even in the unused normal directions. -/
theorem read_polynomialJets_of_smooth (D : LiftChart X Y n) (V : Config Y n)
    (hs : 0 < Real.log D.strength) (f : (X × Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ (⊤ : ENat) f)
    (hread : ∀ z z', D.read V z = D.read V z' → f z = f z') :
    HasPolynomialJets f := by
  classical
  let R := 2 * (Real.log D.strength ^ 3)^20
  refine ⟨hf, fun r => ?_⟩
  obtain ⟨B, hB, hb⟩ := JetAt.compact (r := r)
    (isCompact_closedBall (0 : X × Fin n → ℝ) R)
    (fun y _ => (hf.of_le (by simp)).contDiffAt)
  let M := ∑ A : Finset X, ‖maskProject D V A‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B * M ^ r, 0, mul_nonneg (by linarith) (pow_nonneg hM _), fun z => ?_⟩
  obtain ⟨A, hz, hA⟩ := bounded_mask D V hs z
  let T := maskProject D V A
  have hT : ‖T‖ ≤ M := by
    change ‖maskProject D V A‖ ≤ ∑ B : Finset X, ‖maskProject D V B‖
    exact Finset.single_le_sum (f := fun B : Finset X => ‖maskProject D V B‖)
      (s := Finset.univ) (fun B _ => norm_nonneg (maskProject D V B)) (Finset.mem_univ A)
  have he : f =ᶠ[𝓝 z] f ∘ T := by
    filter_upwards [hA] with y hy
    exact hread _ _ hy.symm
  have hbound : ‖iteratedFDeriv ℝ r f (T z)‖ ≤ B := (hb _ hz).norm_le r le_rfl
  have hjet := norm_comp_le f hf T z r B M (by linarith [hB]) hT hbound
  simp only [pow_zero, mul_one]
  calc
    _ = ‖iteratedFDeriv ℝ r (f ∘ T) z‖ := congrArg norm (he.iteratedFDeriv ℝ r).eq_of_nhds
    _ ≤ _ := hjet

end PinUncutLocal
end
end SigmaModel


