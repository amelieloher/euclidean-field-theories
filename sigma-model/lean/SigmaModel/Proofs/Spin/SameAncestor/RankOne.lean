module

public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import SigmaModel.Proofs.Spin.Source.Leading
public import SigmaModel.Proofs.Spin.Source.RowBilinear
public import SigmaModel.Proofs.Spin.Source.ExpectedLeading
public import SigmaModel.Proofs.Spin.SameAncestor.ConditionalL2
public import SigmaModel.Statements.Spin.Covariance

/-! L3688–L3691: the degree-one readout and the tangent trace. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg SpinSource SpinContraction MeasureTheory CostAngleChord Filter
open scoped RealInnerProductSpace Topology

/-- Rank-one identification as a linear isometry. -/
noncomputable def rankOneIso (n : ℕ) : Tensor n 1 ≃ₗᵢ[ℝ] Amb n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin n))

theorem rankOne_eq_iso {n : ℕ} (v : Tensor n 1) :
    spinRankOne v = rankOneIso n v := by
  ext j
  rfl

/-- The degree-one harmonic is the normalized ambient direction. -/
theorem harmonic_one_normalized {n : ℕ} (v : Amb n) (hv : v ≠ 0) :
    harmonic 1 v = degreeOneIso n (‖v‖⁻¹ • v) := by
  let q : Sph n := ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  rw [← harmonic_one_eq n q]
  exact (harmonic_pos_smul 1 (s := ‖v‖⁻¹) (inv_pos.mpr (norm_pos_iff.mpr hv)) v).symm

/-- The differential of degree one on tangent vectors is the degree-one
isometry. -/
theorem tangent_harmonic_one {n : ℕ} (hn : 2 ≤ n) (e : Sph n) (v : Amb n)
    (hv : inner ℝ (e : Amb n) v = 0) :
    fderiv ℝ (harmonic 1) (e : Amb n) v = degreeOneIso n v := by
  let line := fun t : ℝ => (e : Amb n) + t • v
  have hline : HasDerivAt line v 0 := by
    simpa [line] using (hasDerivAt_id (0:ℝ)).smul_const v |>.const_add (e : Amb n)
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have h0 : line 0 = (e : Amb n) := by simp [line]
  have hnormSq : HasDerivAt (fun t => ‖line t‖^2) 0 0 := by
    have h := hline.norm_sq
    simpa [h0,hv,real_inner_comm] using h
  have hnorm : HasDerivAt (fun t => ‖line t‖) 0 0 := by
    have h := (Real.hasDerivAt_sqrt (show ‖line 0‖^2 ≠ 0 by simp [h0,he])).comp 0 hnormSq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h
  have hnormInv : HasDerivAt (fun t => ‖line t‖⁻¹) 0 0 := by
    convert hnorm.inv (by simp [h0,he]) using 1
    simp
  have hnormalize : HasDerivAt (fun t => ‖line t‖⁻¹ • line t) v 0 := by
    convert hnormInv.smul hline using 1
    simp [h0,he]
  let I := (degreeOneIso n).toContinuousLinearEquiv.toContinuousLinearMap
  have hI := I.hasFDerivAt.comp_hasDerivAt 0 hnormalize
  have heq : (fun t => harmonic 1 (line t)) =ᶠ[𝓝 0]
      fun t => I (‖line t‖⁻¹ • line t) := by
    have H : ∀ᶠ t in 𝓝 (0:ℝ), line t ≠ 0 :=
      hline.continuousAt.eventually_ne (by
        rw [h0]; exact norm_ne_zero_iff.mp (by rw [he]; norm_num))
    filter_upwards [H] with t ht
    exact harmonic_one_normalized (line t) ht
  have hH := (harmonic_smooth_at_pole (l := 1) hn (by norm_num) e).differentiableAt
    (by norm_num)
  rw [← h0] at hH
  have hh := hH.hasFDerivAt.comp_hasDerivAt 0 hline
  have heq' : harmonic 1 ∘ line =ᶠ[𝓝 0] I ∘ (fun t => ‖line t‖⁻¹ • line t) := heq
  rw [← h0,← hh.deriv,heq'.deriv_eq,hI.deriv]
  rfl

private theorem tangent_orthogonal {n : ℕ} (e : Sph n) (v : Amb n) :
    inner ℝ (e : Amb n) (spinProj e v) = 0 := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  rw [spinProj,inner_sub_right,real_inner_smul_right,he,mul_one,sub_self]

private theorem tangent_trace {n : ℕ} (e : Sph n) :
    (∑ j : Fin n, inner ℝ
      (spinProj e (WithLp.toLp 2 (Pi.single j 1)))
      (spinProj e (WithLp.toLp 2 (Pi.single j 1)))) = (n : ℝ)-1 := by
  classical
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hh (j : Fin n) : inner ℝ (spinProj e (B j)) (spinProj e (B j)) =
      1-inner ℝ (e : Amb n) (B j)^2 := by
    rw [real_inner_self_eq_norm_sq,spinProj,norm_sub_sq_real,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,real_inner_comm (B j) (e : Amb n),
      he,B.orthonormal.norm_eq_one]
    ring
  have hsum : (∑ j : Fin n, inner ℝ (e : Amb n) (B j)^2) = 1 := by
    have H := B.sum_inner_mul_inner (e : Amb n) (e : Amb n)
    simp_rw [real_inner_comm (B _) (e : Amb n),← pow_two] at H
    simpa [real_inner_comm (B _) (e : Amb n),real_inner_self_eq_norm_sq,he] using H
  have H : (∑ j, inner ℝ (spinProj e (B j)) (spinProj e (B j))) = (n : ℝ)-1 := by
    rw [Finset.sum_congr rfl (fun j _ => hh j),Finset.sum_sub_distrib,hsum]
    simp
  simpa [B,EuclideanSpace.basisFun_apply,EuclideanSpace.single] using H

/-- The first coefficient of a signed row has the exact Gaussian variance
of its tangent projection, independently of the Gaussian mean. -/
theorem tangent_row_covariance {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (hn : 2 ≤ n) (e : Sph n) (C : X → X → ℝ) (hP : (spinCovCoords n C).PosSemidef)
    (u : X × Fin n → ℝ) (p : X → ℝ) :
    let μ := gaussianCoords u (spinCovCoords n C)
    let G := fun z => fderiv ℝ (harmonic 1) (e : Amb n)
      (spinProj e (WithLp.toLp 2 (coordinateRow p z)))
    spinContractedCovariance μ G G = ((n : ℝ)-1)*(∑ x, ∑ y, p x*C x y*p y) := by
  intro μ G
  let R := projectedRowCLM e p
  let L := (degreeOneIso n).toContinuousLinearEquiv.toContinuousLinearMap.comp R
  let T := (SpinActionExpansion.chartTangentCLM e).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  let D := (innerSL ℝ (E := Amb n)).bilinearComp T T
  have hG : G = L := by
    funext z
    change fderiv ℝ (harmonic 1) (e : Amb n)
      (spinProj e (WithLp.toLp 2 (coordinateRow p z))) = L z
    rw [tangent_harmonic_one hn e _ (tangent_orthogonal e _)]
    change _ = degreeOneIso n (R z)
    rw [projectedRowCLM_apply]
  have hD (z w : X × Fin n → ℝ) :
      inner ℝ (L z) (L w) = D (coordinateRow p z) (coordinateRow p w) := by
    change inner ℝ (degreeOneIso n (R z)) (degreeOneIso n (R w)) = _
    rw [(degreeOneIso n).inner_map_map,projectedRowCLM_apply,projectedRowCLM_apply]
    simp only [D,ContinuousLinearMap.bilinearComp_apply,innerSL_apply_apply,T,
      ContinuousLinearMap.comp_apply,SpinActionExpansion.chartTangentCLM_apply]
    rfl
  have htr : (∑ j : Fin n, D (Pi.single j 1) (Pi.single j 1)) = (n : ℝ)-1 := by
    simp only [D,ContinuousLinearMap.bilinearComp_apply,innerSL_apply_apply,T,
      ContinuousLinearMap.comp_apply,SpinActionExpansion.chartTangentCLM_apply]
    exact tangent_trace e
  rw [hG]
  unfold spinContractedCovariance
  rw [gaussian_linear_mean]
  have I : MemLp (L : (X × Fin n → ℝ) → Tensor n 1) 2 μ := by
    exact L.lipschitzWith.comp_memLp (by simp) (ProbabilityTheory.IsGaussian.memLp_id _ 2
      (by simp))
  have hEq : (∫ z, inner ℝ (L z-L u) (L z-L u) ∂μ) =
      (∫ z, inner ℝ (L z) (L z) ∂μ)-inner ℝ (L u) (L u) := by
    have hI := (integral_inner_bound I I).1
    have hJ := (integral_inner_bound I (memLp_const (L u))).1
    have hK := (integral_inner_bound (memLp_const (L u)) I).1
    simp_rw [inner_sub_left,inner_sub_right]
    have hIJ : Integrable (fun z => inner ℝ (L z) (L z)-inner ℝ (L z) (L u)) μ := hI.sub hJ
    have hKK : Integrable (fun z => inner ℝ (L u) (L z)-inner ℝ (L u) (L u)) μ :=
      hK.sub (integrable_const _)
    rw [integral_sub hIJ hKK,
      integral_sub hI hJ,integral_sub hK (integrable_const _),
      integral_const,probReal_univ,one_smul]
    have h₁ := (innerSL ℝ (L u)).integral_comp_comm (I.integrable (by norm_num))
    change (∫ z, inner ℝ (L u) (L z) ∂μ) = inner ℝ (L u) (∫ z, L z ∂μ) at h₁
    rw [gaussian_linear_mean] at h₁
    have h₂ : (∫ z, inner ℝ (L z) (L u) ∂μ) = inner ℝ (L u) (L u) := by
      simpa only [real_inner_comm (L u) (L _)] using h₁
    rw [h₁,h₂]
    ring
  rw [hEq]
  simp_rw [hD]
  rw [coordinateRow_bilinear C hP u p D,htr]
  simp
  ring

end SigmaModel.SpinSameAncestor
