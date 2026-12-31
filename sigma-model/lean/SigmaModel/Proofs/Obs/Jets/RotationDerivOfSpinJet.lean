module

public import SigmaModel.Proofs.Obs.Jets.Chart
public import SigmaModel.Proofs.Bg.Gauss.Jets.SpinReindex

/-!
# RotationDerivOfSpinJet

The scaled affine chart converts the rotation paths of L1074–L1078 to the spin jet.
The generator sum is rescaled before applying the chain rule at L1818.
-/

public section

namespace SigmaModel.ObsJets

open Bg ContinuousLinearMap NormedSpace Filter
open scoped Topology

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem spin_scale {r : ℕ} (a : ℝ) (w : ι → ℝ) (q : Config ι n)
    (f : (ι → Amb n) → ℝ) (hf : ContDiffAt ℝ r (f ∘ moveSpins w q) 0) :
    ContDiffAt ℝ r (f ∘ moveSpins (fun i => w i * a) q) 0 := by
  let L := a • ContinuousLinearMap.id ℝ (ι → Amb n)
  have hf' : ContDiffAt ℝ r (f ∘ moveSpins w q) (L 0) := by simpa only [map_zero] using hf
  have h := hf'.comp 0 L.contDiff.contDiffAt
  convert h using 1
  funext v
  apply congrArg f
  funext i
  simp [L, moveSpins, mul_smul]

theorem matrixEnd_skew (A : Skew n) : SpinSkew (matrixEnd n A) := by
  have h : star (matrixEnd n A) = -(matrixEnd n A) := by
    rw [← matrixEnd_star, skewAdjoint.mem_iff.mp A.2, map_neg]
  intro v u
  rw [← adjoint_inner_right, ← star_eq_adjoint, h, neg_apply, inner_neg_right]

def parameterGenerator {m : ℕ} (A : Fin m → Skew n) (c : ℝ) :
    (Fin m → ℝ) →L[ℝ] SpinEnd n :=
  ∑ j, (proj j).smulRight (c • matrixEnd n (A j))

theorem parameterGenerator_apply {m : ℕ} (A : Fin m → Skew n) (c : ℝ)
    (z : Fin m → ℝ) :
    parameterGenerator A c z = ∑ j, (z j * c) • matrixEnd n (A j) := by
  simp only [parameterGenerator, sum_apply, smulRight_apply, proj_apply, smul_smul]

theorem parameterGenerator_skew {m : ℕ} (A : Fin m → Skew n) (c : ℝ)
    (z : Fin m → ℝ) : SpinSkew (parameterGenerator A c z) := by
  have h := matrixEnd_skew (∑ j, (z j * c) • A j)
  simpa only [parameterGenerator_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
    using h

private theorem parameterGenerator_norm {m : ℕ} (A : Fin m → Skew n) {w : ℝ}
    (hw : 0 < w) (hA : ∀ j, ‖matrixEnd n (A j)‖ ≤ w) :
    ‖parameterGenerator A (w * (m + 1))⁻¹‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro z
  rw [parameterGenerator_apply, one_mul]
  have hm : (0 : ℝ) < m + 1 := by positivity
  calc
    _ ≤ ∑ j, ‖(z j * (w * (m + 1))⁻¹) • matrixEnd n (A j)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖z‖ * (m + 1 : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro j _
      have hz : ‖z j‖ ≤ ‖z‖ := norm_le_pi_norm z j
      calc
        _ ≤ ‖z j * (w * (m + 1))⁻¹‖ * ‖matrixEnd n (A j)‖ := norm_smul_le _ _
        _ ≤ (‖z‖ * (w * (m + 1))⁻¹) * w := by
          rw [norm_mul, Real.norm_eq_abs ((w * (m + 1))⁻¹),
            abs_of_pos (inv_pos.mpr (mul_pos hw hm))]
          gcongr
          exact hA j
        _ = _ := by field_simp
    _ ≤ ‖z‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        _ = ‖z‖ * ((m : ℝ) / (m + 1)) := by ring
        _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hm).mpr (by linarith))

omit [Fintype ι] in
private theorem scaled_rotation {m : ℕ} (A : Fin m → ι → Skew n)
    (q : Config ι n) {w : ι → ℝ} {K : ℝ} (hw : ∀ i, 0 < w i) (hK : 0 < K)
    (z : Fin m → ℝ) (i : ι) :
    rotated (w i * K⁻¹) (q i) (parameterGenerator (fun j => A j i) (w i * (m + 1))⁻¹)
      ((K * (m + 1)) • z) = (rotateSpins A z q i : Amb n) := by
  rw [rotateSpins_ambient, rotated, parameterGenerator_apply, Finset.smul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  congr 1
  change (w i * K⁻¹) * (K * (m + 1) * z j * (w i * (m + 1))⁻¹) = z j
  have hm : (0 : ℝ) < m + 1 := by positivity
  field_simp [(hw i).ne', hK.ne', hm.ne']

end

end SigmaModel.ObsJets

namespace SigmaModel

open Bg ObsJets ContinuousLinearMap Filter
open scoped Topology

private theorem rotationDerivOfSpinJet_core : RotationDerivOfSpinJet.Stmt := by
  intro m r hmr
  obtain ⟨D, hD, hd⟩ := rotationChart_bound m
  obtain ⟨C, hC, hc⟩ := JetNormComp.proof m
  let C₀ := (m.factorial : ℝ) * (C * (1 + (m + 1 : ℕ) * D) ^ m) * (m + 1 : ℝ) ^ m
  refine ⟨C₀, by unfold C₀; positivity, ?_⟩
  intro ι _ n w K q f A hK hw hA hf
  have hKp : 0 < K := zero_lt_one.trans_le hK
  let u := fun i => w i * K⁻¹
  have hu (i : ι) : 0 < u i ∧ u i ≤ 1 := by
    refine ⟨mul_pos (hw i).1 (inv_pos.mpr hKp), ?_⟩
    exact (mul_le_mul_of_nonneg_right (hw i).2 (by positivity)).trans_eq
      (mul_inv_cancel₀ hKp.ne')
  let B := fun i => parameterGenerator (fun j => A j i) (w i * (m + 1))⁻¹
  have hB (i : ι) : ‖B i‖ ≤ 1 := by
    apply parameterGenerator_norm _ (hw i).1
    intro j
    apply opNorm_le_bound _ (hw i).1.le
    intro v
    rw [matrixEnd_apply]
    exact hA j i v
  let T := fun (z : Fin m → ℝ) i => rotationChart (u i) (q i) (B i) z
  let S := f ∘ moveSpins u q
  have hT0 : T 0 = 0 := funext fun i => rotationChart_zero _ _ _
  have hT : ContDiffAt ℝ r T 0 := contDiffAt_pi.mpr fun i => rotationChart_smooth _ _ _
  have hS : ContDiffAt ℝ r S 0 := spin_scale K⁻¹ w q f hf
  have hTS : ContDiffAt ℝ r (S ∘ T) 0 :=
    (show ContDiffAt ℝ r S (T 0) by rwa [hT0]).comp 0 hT
  have he : (fun z : Fin m → ℝ => moveSpins u q (T z)) =ᶠ[𝓝 0]
      fun z i => rotated (u i) (q i) (B i) z := by
    have h (i : ι) := rotationChart_spec (hu i).1 (q i) (B i)
      (parameterGenerator_skew (fun j => A j i) _)
    filter_upwards [Filter.eventually_all.mpr fun i => h i] with z hz
    exact funext hz
  let L := (K * (m + 1)) • ContinuousLinearMap.id ℝ (Fin m → ℝ)
  let F := fun z : Fin m → ℝ => f fun i => (rotateSpins A z q i : Amb n)
  have hF : F =ᶠ[𝓝 0] (S ∘ T) ∘ L := by
    have hL : Tendsto L (𝓝 0) (𝓝 0) := by
      have ht : Tendsto L (𝓝 0) (𝓝 (L 0)) := L.continuous.continuousAt
      simpa only [map_zero] using ht
    filter_upwards [he.comp_tendsto hL] with z hz
    symm
    change f (moveSpins u q (T (L z))) = _
    apply congrArg f
    exact hz.trans (funext fun i => scaled_rotation A q (fun i => (hw i).1) hKp z i)
  have hFsm : ContDiffAt ℝ r F 0 :=
    ((show ContDiffAt ℝ r (S ∘ T) (L 0) by simpa only [map_zero] using hTS).comp 0
      L.contDiff.contDiffAt).congr_of_eventuallyEq hF
  refine ⟨hFsm, ?_⟩
  have hm : (m : WithTop ℕ∞) ≤ r := by exact_mod_cast hmr
  have hTj : jetNorm m T 0 ≤ (m + 1 : ℕ) * D := by
    apply jet_le_of_derivatives
    intro j hj
    have hjr : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj.trans hmr
    exact norm_iterated_pi_le hD (hT.of_le hjr) (fun i => hd (hu i).1 (hu i).2 _ _ (hB i) j hj)
  have hJ := hc T S 0 (hT.of_le hm) (by simpa only [hT0] using hS.of_le hm)
  rw [hT0, show (fun z => T z - (0 : ι → Amb n)) = T from funext fun _ => sub_zero _] at hJ
  have hSu : jetNorm m S 0 ≤ spinJetNorm r w q f := by
    have hweight := SpinJetChangeWeights.proof n m w (fun _ => K⁻¹) q f 1 le_rfl
      (fun _ => by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hK)
      (hf.of_le hm)
    have hjet : spinJetNorm m u q f ≤ spinJetNorm m w q f := by
      simpa only [one_pow, one_mul] using hweight
    refine hjet.trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hmr)) (fun _ _ _ => by positivity)
  let e : Fin m → Fin m → ℝ := fun j => Pi.single j 1
  have he1 : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    by_cases h : i = j
    · simp [e, h]
    · simp [e, h]
  have hnorm := (iteratedFDeriv ℝ m (S ∘ T) 0).unit_le_opNorm he1
  change |iteratedFDeriv ℝ m F 0 e| ≤ _
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hF m).eq_of_nhds]
  have hscale := iterated_smul_precomp (K * (m + 1)) (hTS.of_le hm) e
  change iteratedFDeriv ℝ m ((S ∘ T) ∘ L) 0 e = _ at hscale
  rw [hscale, ← Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (K * (m + 1 : ℝ)) ^ m)]
  calc
    _ ≤ (K * (m + 1 : ℝ)) ^ m *
        (m.factorial * (C * spinJetNorm r w q f * (1 + (m + 1 : ℕ) * D) ^ m)) := by
      gcongr
      exact hnorm.trans ((norm_iterated_le_jet le_rfl _ _).trans
        (mul_le_mul_of_nonneg_left (hJ.trans (by
          have h0 := JetNormNonneg.proof m T 0
          exact mul_le_mul (mul_le_mul_of_nonneg_left hSu hC.le)
            (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hTj) _)
            (by positivity) (mul_nonneg hC.le (JetNormNonneg.proof _ _ _)))) (by positivity)))
    _ = _ := by rw [mul_pow]; unfold C₀; ring

theorem RotationDerivOfSpinJet.proof : RotationDerivOfSpinJet.Stmt :=
  rotationDerivOfSpinJet_core

end SigmaModel
