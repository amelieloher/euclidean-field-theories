module

public import SigmaModel.Proofs.Exp.TransferBound.MovingDom

/-! # Joint smoothness of the common-chart log density (L7085–L7092).
The transport and mean arguments are adapted from the same repository,
`SigmaModel/Proofs/Exp/TransferBound/MovingDom.lean`. -/

public section

namespace SigmaModel.WeightLaw

open GaussianCoordinates DensityTransferBound Matrix Bg
open scoped Matrix
local notation "PointJet" => LiftFlatScore.JetAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
private theorem mean_joint_smooth (r : ℕ) (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n)
    (m : E → ι → Amb n) (v : ι → Amb n)
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0)
    (hm : ContDiffAt ℝ r m 0) :
    ContDiffAt ℝ r (fun p : E × (ι → Amb n) => frameMean (R p.1) (m p.1)) (0,v) := by
  rw [contDiffAt_pi]
  intro i
  exact ((hR i).comp (0,v) contDiffAt_fst).clm_apply
    (((contDiffAt_pi.mp hm) i).comp (0,v) contDiffAt_fst)

/-- Joint smoothness on the held-spin cylinder for the logarithmic expression. -/
theorem moving_log_joint_smooth (r : ℕ) (T : ι → Sph n) (S : Finset ι)
    (R : E → ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : E → ι → Amb n)
    (g : ℝ) (C : Matrix ι ι ℝ)
    (hR₀ : ∀ i, R 0 i = LinearIsometryEquiv.refl ℝ (Amb n))
    (hR : ∀ i, ContDiffAt ℝ r
      (fun z => (R z i).symm.toContinuousLinearEquiv.toContinuousLinearMap) 0)
    (hm : ContDiffAt ℝ r m 0)
    (hlog : ContDiffAt ℝ r (fun z => Real.log (extendedCov T (R z) C).det) 0)
    (hinv : ∀ i j, ContDiffAt ℝ r (fun z => (extendedCov T (R z) C)⁻¹ i j) 0)
    (v : ι → Amb n) (hv : v ∈ transportDomain T S) :
    ContDiffAt ℝ r (fun p : E × (ι → Amb n) =>
      movingExponent T S (R p.1) (m p.1) g C p.2 + chartLogWeight T S R p.2 p.1) (0,v) := by
  let V := ι → Amb n
  have hw (i : ι) : ‖tangL (T i : Amb n) (v i)‖ ≤ 1/2 ∨ i ∉ S := by
    by_cases hi : i ∈ S
    · exact Or.inl ((hv i hi).le.trans (by norm_num))
    · exact Or.inr hi
  have hT : ContDiffAt ℝ r (fun p : E × V => transportField T S (R p.1) p.2) (0,v) := by
    rw [contDiffAt_pi]
    intro i
    have hi : ContDiffAt ℝ r (fun p : E × V => p.2 i) (0,v) :=
      (ContinuousLinearMap.proj i : V →L[ℝ] Amb n).contDiff.contDiffAt.comp _ contDiffAt_snd
    by_cases hs : i ∈ S
    · simp only [transportField, hs, ite_true, heldCoordinate]
      have hr : ContDiffAt ℝ r
          (fun p : E × V => (R p.1 i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
          (0,v) := (hR i).comp ((0 : E),v) contDiffAt_fst
      have hq := chartSpin_smooth_along (T i) hi
        (((hw i).resolve_right (not_not_intro hs)).trans_lt (by norm_num))
      exact ((tangL (T i : Amb n)).contDiff.contDiffAt.comp (0,v) (hr.clm_apply hq)).add
        ((radialMap (T i : Amb n)).contDiff.contDiffAt.comp (0,v) hi)
    · simpa only [transportField,hs,ite_false] using hi
  have hm' := mean_joint_smooth r R m v hR hm
  let y := fun p : E × V => flatten
    (fun i => g⁻¹ • (transportField T S (R p.1) p.2 i - frameMean (R p.1) (m p.1) i))
  have hy (i : AmbientIndex ι n) : ContDiffAt ℝ r (fun p => y p i) (0,v) := by
    have h := ((contDiffAt_pi.mp hT i.1).sub (contDiffAt_pi.mp hm' i.1)).const_smul g⁻¹
    exact ((ContinuousLinearMap.proj i.2 : (Fin n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp
      (0,v) ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).contDiff.contDiffAt.comp
        (0,v) h))
  have hExp : ContDiffAt ℝ r (fun p : E × V => movingExponent T S (R p.1) (m p.1) g C p.2)
      (0,v) := by
    unfold movingExponent
    dsimp only
    change ContDiffAt ℝ r (fun p : E × V => -(1/2:ℝ)*
      (Real.log (extendedCov T (R p.1) C).det +
        y p ⬝ᵥ ((extendedCov T (R p.1) C)⁻¹ *ᵥ y p))) (0,v)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hlog' : ContDiffAt ℝ r (fun p : E × V => Real.log (extendedCov T (R p.1) C).det)
        (0,v) := hlog.comp (0,v) contDiffAt_fst
    have hinv' (i j : AmbientIndex ι n) : ContDiffAt ℝ r
        (fun p : E × V => (extendedCov T (R p.1) C)⁻¹ i j) (0,v) :=
      (hinv i j).comp (0,v) contDiffAt_fst
    exact contDiffAt_const.mul (hlog'.add (ContDiffAt.sum fun i _ =>
      ContDiffAt.sum fun j _ => (hy i).mul ((hinv' i j).mul (hy j))))
  have hChart : ContDiffAt ℝ r (fun p : E × V => chartLogWeight T S R p.2 p.1) (0,v) := by
    obtain ⟨J,hJ,hJb⟩ := holdLogJacobian_budget n r
    unfold chartLogWeight
    apply ContDiffAt.sum
    intro i hi
    let F := fun p : E × V => ((R p.1 i).symm.toContinuousLinearEquiv.toContinuousLinearMap,
      (T i : Amb n), tangL (T i : Amb n) (p.2 i))
    have hF₁ : ContDiffAt ℝ r
        (fun p : E × V => (R p.1 i).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        (0,v) := (hR i).comp ((0 : E),v) contDiffAt_fst
    have hF₂ : ContDiffAt ℝ r (fun p : E × V => tangL (T i : Amb n) (p.2 i)) (0,v) :=
      (((tangL (T i : Amb n)).comp
        (ContinuousLinearMap.proj i : V →L[ℝ] Amb n)).contDiff.contDiffAt.comp
        ((0 : E),v) contDiffAt_snd)
    have hF : ContDiffAt ℝ r F (0,v) :=
      hF₁.prodMk ((contDiffAt_const (c := (T i : Amb n))).prodMk hF₂)
    have h0 : F (0,v) = (1,(T i : Amb n),tangL (T i : Amb n) (v i)) := by
      simp [F,hR₀,ContinuousLinearMap.one_def]
    exact ((h0.symm ▸ hJb _ _ (by simp) ((hw i).resolve_right (not_not_intro hi))).smooth).comp _ hF
  exact hExp.add hChart

end SigmaModel.WeightLaw



