module

public import SigmaModel.Proofs.Exp.FarResidual.LocalAction
public import SigmaModel.Proofs.Exp.FarResidual.RelativeJets

/-!
# Transfer the affine cancellation to rotation jets (FarResidual, L1386–L1395)

The local field has finite support. Its linear affine discrepancy is a continuous
linear map, whose operator norm is controlled by the cut kernel errors.
-/

public section

namespace SigmaModel.FarResidual

open LiftFlatProof ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem point_pi {I E F : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {x : E} {B : ℝ} {f : E → I → F}
    (hB : 0 ≤ B) (hf : ∀ i, PointJets r x B (fun z => f z i)) : PointJets r x B f := by
  have hs : ContDiffAt ℝ r f x := contDiffAt_pi.mpr fun i => (hf i).smooth
  refine ⟨hs, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he := (proj (R := ℝ) (φ := fun _ : I => F) i).iteratedFDeriv_comp_left hs hj'
  have hv := DFunLike.congr_fun he v
  change iteratedFDeriv ℝ j (fun y => f y i) x v = iteratedFDeriv ℝ j f x v i at hv
  rw [← hv]
  exact ((iteratedFDeriv ℝ j (fun y => f y i) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hf i).bound j hj) (by positivity))

private noncomputable def extendLin (S : Finset G') (Y : G') :
    (S → Amb n) →L[ℝ] Amb n := by
  classical
  exact if h : Y ∈ S then proj ⟨Y,h⟩ else 0

omit [AddCommGroup G'] in
private theorem extendLin_bound (S : Finset G') (Y : G') (v : S → Amb n) :
    ‖extendLin S Y v‖ ≤ ‖v‖ := by
  classical
  by_cases h : Y ∈ S
  · simp only [extendLin, h, dite_true, proj_apply]
    exact norm_le_pi_norm v ⟨Y,h⟩
  · simp [extendLin, h]

private theorem affineLinear_apply {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : G' → U →L[ℝ] V)
    (h : RowOf G ⊕ G') (z : U) :
    affineLinear X s L h z = affineLinear X s (fun Y => L Y z) h := by
  classical
  unfold affineLinear
  simp only [sub_apply, sum_apply, smul_apply]
  congr 1
  · cases h with
    | inl r =>
      rcases r with ⟨i,e⟩
      by_cases hi : i = 0 <;>
        simp [fineLinear, hi, vectorDiff, parentField, sub_apply, sum_apply, smul_apply]
    | inr Y => simp [fineLinear]
  · apply Finset.sum_congr rfl
    intro r _
    congr 1
    by_cases hi : r.1 = 0 <;>
      simp [coarseLinear, hi, vectorDiff, sub_apply, sum_apply, smul_apply]

private theorem predictorChange_apply {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (o : G') (L : G' → U →L[ℝ] V) (x : G) (z : U) :
    predictorChange X o L x z = predictorChange X o (fun Y => L Y z) x := by
  simp [predictorChange, parentField, sub_apply, sum_apply, smul_apply]

theorem affine_source_jet {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg) (o : G')
    (hM : 1000 * ((X.g.side : ℝ) + 2) ≤ X.M)
    (hB : wide X.g X.T' X.M 1 {o} ⊆ s.B)
    (hfar : ¬ X.Near s.m 4 (X.g.blockPlace (X.T'.lift o)))
    (hc₀ : 0 ≤ X.S.c₀) (hc₀' : X.S.c₀ ≤ 1)
    {C ε B P : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε) (hB' : 0 ≤ B) (hP : 0 ≤ P)
    (hfull : FullKernelFacts X.T X.T' (X.O.fold X.T X.T') X.S.c₀)
    (hr : CutBudget (X.O.fold X.T X.T').root X.ker.root C ε)
    (hr' : CutBudget (X.O.fold X.T X.T').root' X.ker.root' C ε)
    (hM' : CutBudget (X.O.fold X.T X.T').isoM X.ker.isoM C ε)
    (hpred : RowBudget X.ker.pred P) {h : RowOf G ⊕ G'}
    (hh : X.T.placeDist (X.g.blockPlace (X.T'.lift o)) (row_location X h) ≤ X.M / 10)
    (hrow : h ∈ X.rows s.B s.m) {m : ℕ} (A : Fin m → G' → Skew n)
    (hv : ∀ Y, PointJets 8 0 B (fun z => relativeField X o (rotateSpins A z s.V) Y)) :
    PointJets 8 0 (ε * (2 * (2 + 2 * C + P)) * B)
      (fun z => X.affine {s with V := rotateSpins A z s.V} h -
        ∑ x ∈ X.free s.B s.m, X.rowK h x •
          predictorChange X o (relativeField X o (rotateSpins A z s.V)) x) := by
  classical
  let S := readSet X o
  let L : (S → Amb n) →L[ℝ] Amb n :=
    affineLinear X s (extendLin S) h -
      ∑ x ∈ X.free s.B s.m, X.rowK h x • predictorChange X o (extendLin S) x
  have hL (v : S → Amb n) : L v =
      affineLinear X s (fun Y => extendLin S Y v) h -
        ∑ x ∈ X.free s.B s.m, X.rowK h x • predictorChange X o (fun Y => extendLin S Y v) x := by
    simp [L, sub_apply, sum_apply, smul_apply, affineLinear_apply, predictorChange_apply]
  have hnorm : ‖L‖ ≤ ε * (2 * (2 + 2 * C + P)) := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    rw [hL]
    exact affine_source_value_error X s hg hc havg o hM hB hfar hc₀ hc₀' hC hε
      (norm_nonneg v) hP hfull hr hr' hM' hpred (fun Y => extendLin S Y v)
      (fun Y => extendLin_bound S Y v) (fun Y hY => by simp [S, extendLin, hY])
      h hh
  let f := fun z (Y : S) => relativeField X o (rotateSpins A z s.V) Y
  have hf : PointJets 8 0 B f := point_pi hB' (fun Y => hv Y)
  have he (z : Fin m → ℝ) (Y : G') : extendLin S Y (f z) =
      relativeField X o (rotateSpins A z s.V) Y := by
    by_cases hY : Y ∈ S
    · simp [extendLin, f, hY]
    · simp [extendLin, f, hY, S, relativeField]
  have h := (hf.linear L).weaken (mul_le_mul_of_nonneg_right hnorm hB')
  convert h using 1
  funext z
  rw [hL]
  simp only [he]
  rw [affine_local_eq X s hg hc havg o _ hM hfar hh hrow]

end SigmaModel.FarResidual
