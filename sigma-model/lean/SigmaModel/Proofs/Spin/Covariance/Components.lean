module

public import SigmaModel.Proofs.Spin.Covariance.CenteredMoments
public import SigmaModel.Proofs.Spin.Covariance.Compare
public import SigmaModel.Proofs.Spin.Covariance.CompanionDerivative

/-! L3673–L3715. Componentwise weak transfers contract to the tensor covariance. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-- Contracted covariance in finite Euclidean coordinates is a finite sum
of scalar covariances. -/
theorem contracted_components {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F G : Ω → EuclideanSpace ℝ J)
    (hf : MemLp F 2 μ) (hg : MemLp G 2 μ) :
    spinContractedCovariance μ F G =
      ∑ j, spinContractedCovariance μ (fun z => F z j) (fun z => G z j) := by
  have hF := hf.integrable (by norm_num)
  have hG := hg.integrable (by norm_num)
  have hcoordF (j : J) : (∫ z, F z ∂μ) j = ∫ z, F z j ∂μ :=
    ((EuclideanSpace.proj j).integral_comp_comm hF).symm
  have hcoordG (j : J) : (∫ z, G z ∂μ) j = ∫ z, G z j ∂μ :=
    ((EuclideanSpace.proj j).integral_comp_comm hG).symm
  unfold spinContractedCovariance
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,PiLp.sub_apply,
    hcoordF,hcoordG]
  rw [integral_finsetSum]
  intro j _
  let E : EuclideanSpace ℝ J →L[ℝ] ℝ := EuclideanSpace.proj j
  have hjf : MemLp (fun z => F z j) 2 μ := E.comp_memLp' hf
  have hjg : MemLp (fun z => G z j) 2 μ := E.comp_memLp' hg
  exact (hjg.sub (memLp_const _)).integrable_mul (hjf.sub (memLp_const _))

/-- Scalar projection of a C¹ tensor-valued readout is C¹ on the spin product. -/
theorem component_cOne {I : Type} [Fintype I] {n l : ℕ}
    (F : (I → Amb n) → Tensor n l) (hF : SpinCOne F) (j : Fin l → Fin n) :
    SpinCOne (fun v => F v j) := by
  obtain ⟨U,hU,hF,hmem⟩ := hF
  let E : Tensor n l →L[ℝ] ℝ := EuclideanSpace.proj j
  exact ⟨U,hU,E.contDiff.contDiffOn.comp hF (fun _ _ => Set.mem_univ _),hmem⟩

/-- Two bounded scalar readouts can be multiplied before the transfer. -/
theorem product_site_bound {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
    (F G : (I → Amb n) → ℝ) (hF : SpinCOne F) (hG : SpinCOne G)
    (q : Config I n) (i : I) (A B u v : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : |F (Bg.ambientConfig q)| ≤ A) (hg : |G (Bg.ambientConfig q)| ≤ B)
    (h₁ : spinSiteDeriv F q i ≤ ENNReal.ofReal u)
    (h₂ : spinSiteDeriv G q i ≤ ENNReal.ofReal v) :
    spinSiteDeriv (fun z => F z*G z) q i ≤ ENNReal.ofReal (B*u+A*v) := by
  have hF' := SpinGrouped.cOne_diff hF q
  have hG' := SpinGrouped.cOne_diff hG q
  unfold spinSiteDeriv
  refine iSup_le fun z => iSup_le fun hz => iSup_le fun ht => ?_
  have hu' := (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le ht le_rfl))).trans h₁
  have hv' := (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le ht le_rfl))).trans h₂
  have ha : ‖fderiv ℝ F (Bg.ambientConfig q) (Pi.single i z)‖ ≤ u :=
    (ENNReal.ofReal_le_ofReal_iff hu).1 hu'
  have hb : ‖fderiv ℝ G (Bg.ambientConfig q) (Pi.single i z)‖ ≤ v :=
    (ENNReal.ofReal_le_ofReal_iff hv).1 hv'
  change ENNReal.ofReal ‖fderiv ℝ (F*G) (Bg.ambientConfig q) (Pi.single i z)‖ ≤ _
  rw [fderiv_mul hF' hG']
  apply ENNReal.ofReal_le_ofReal
  simp only [add_apply,smul_apply,smul_eq_mul]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Real.norm_eq_abs] at *
  have h₃ := mul_le_mul hf hb (abs_nonneg _) hA
  have h₄ := mul_le_mul hg ha (abs_nonneg _) hB
  linarith

theorem product_cOne {I : Type} [Fintype I] {n : ℕ}
    (F G : (I → Amb n) → ℝ) (hF : SpinCOne F) (hG : SpinCOne G) :
    SpinCOne (fun z => F z*G z) := by
  obtain ⟨U,hU,hF,hFmem⟩ := hF
  obtain ⟨V,hV,hG,hGmem⟩ := hG
  exact ⟨U ∩ V,hU.inter hV,(hF.mono Set.inter_subset_left).mul
    (hG.mono Set.inter_subset_right),fun q => ⟨hFmem q,hGmem q⟩⟩

end SigmaModel.SpinCovarianceProof
