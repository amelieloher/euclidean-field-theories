module

public import SigmaModel.Proofs.Spin.Linear.Selected
public import SigmaModel.Proofs.Spin.Contraction.HarmonicReadout
public import SigmaModel.Proofs.Spin.ErrorFields.Readout
public import SigmaModel.Proofs.Spin.Prediction.TestBounds

/-! L3673 and L3699–L3702. The companion test and its component products
have derivatives supported on their restored rows. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinContraction SpinLinearBounds SpinErrorFieldsBounds
open scoped ENNReal

/-- Derivative of a harmonic readout with an absolute row mass budget. -/
theorem companion_site_bound (n : ℕ) (hn : 2 ≤ n) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
      (p : I → ℝ), (∑ i, |p i|) ≤ B →
      let F := spinLinear (n := n) 1 p
      SpinCOne F ∧ (∀ q : Config I n, ‖F (ambientConfig q)‖ ≤ 1) ∧
      ∀ (q : Config I n) (i : I),
        spinSiteDeriv F q i ≤ ENNReal.ofReal (C*|p i|) := by
  obtain ⟨C,hC,H⟩ := selected_deriv_bound (n := n) 1 hn B
  refine ⟨C,hC,?_⟩
  intro I _ _ p hp F
  have hFc := spinLinear_smooth (n := n) (l := 1) hn p
  refine ⟨⟨Set.univ,isOpen_univ,hFc.contDiffOn,fun _ => Set.mem_univ _⟩,?_,?_⟩
  · intro q
    unfold F spinLinear
    rw [norm_smul,Real.norm_of_nonneg (SelectorFlatDeriv.proof.2.1 _).1]
    exact (mul_le_mul_of_nonneg_left (norm_harmonic_le _ _)
      (SelectorFlatDeriv.proof.2.1 _).1).trans (by simpa using (SelectorFlatDeriv.proof.2.1 _).2)
  · intro q i
    let A : (I → Amb n) →L[ℝ] Amb n := ∑ v, p v • ContinuousLinearMap.proj v
    have hA (v : I → Amb n) : A v = ∑ j, p j • v j := by simp [A]
    have hcomp : F = selectedHarmonic 1 ∘ A := by
      funext v
      simp [F,spinLinear,selectedHarmonic,hA,Function.comp_apply]
    have hm : ‖A (ambientConfig q)‖ ≤ B := by
      rw [hA]
      exact (norm_sum_le _ _).trans (by simpa [ambientConfig,norm_smul,Real.norm_eq_abs] using hp)
    unfold spinSiteDeriv
    refine iSup_le fun v => iSup_le fun hv => iSup_le fun _ => ?_
    rw [hcomp,fderiv_comp _ ((selected_smooth 1 hn).differentiable one_ne_zero _)
      A.differentiableAt,A.fderiv,ContinuousLinearMap.comp_apply]
    have he : A (Pi.single i v) = p i • v := by
      rw [hA]
      simp [Pi.single_apply]
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ‖fderiv ℝ (selectedHarmonic 1) (A (ambientConfig q))‖*‖p i • v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C*|p i| := by
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul (H _ hm) (mul_le_of_le_one_right (abs_nonneg _) hv)
          (by positivity) hC.le)

/-- Component projection is a contraction for the tangent seminorm. -/
theorem component_site_bound {I : Type} [Fintype I] [DecidableEq I] {n l : ℕ}
    (F : (I → Amb n) → Tensor n l) (hF : SpinCOne F) (q : Config I n)
    (j : Fin l → Fin n) (i : I) :
    spinSiteDeriv (fun v => F v j) q i ≤ spinSiteDeriv F q i := by
  let E : Tensor n l →L[ℝ] ℝ := EuclideanSpace.proj j
  have he : (fun v => F v j) = E ∘ F := rfl
  unfold spinSiteDeriv
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ?_
  rw [he,fderiv_comp _ E.differentiableAt (SpinGrouped.cOne_diff hF q),E.fderiv,
    ContinuousLinearMap.comp_apply]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le ht le_rfl)))
  exact PiLp.norm_apply_le _ _

end SigmaModel.SpinCovarianceProof
