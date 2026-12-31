module

public import SigmaModel.Proofs.Spin.Covariance.ConditionalTransfer
public import SigmaModel.Proofs.Spin.Covariance.TransferredMoments
public import SigmaModel.Proofs.Spin.ErrorFields.JointMoments

/-! L3673 and L3708. A transferred scalar test with its actual joint
residual, weak identity and deterministic spatial field bound. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory ProbabilityTheory SpinPredictionBounds SpinErrorFieldsBounds
open scoped ENNReal

/-- Data from a single scalar call of the divergence transfer. -/
structure ScalarTransfer {I Y : Type} [Fintype I] [MeasurableSpace Y] {n : ℕ}
    (μ : Measure Y) (π : Kernel Y (Config I n)) (f : Config I n → ℝ)
    (Q : Y → ℝ) (w : I → ℝ) (ε : ℝ) where
  field : Y × Config I n → I → Amb n
  error : Y × Config I n → ℝ
  errorIntegrable : Integrable error (μ ⊗ₘ π)
  errorBound : (∫ z, |error z| ∂(μ ⊗ₘ π)) ≤ ε
  weak : ∀ V, SpinWeakDivergence (π V) (fun q => field (V,q))
    (fun q => f q-Q V-error (V,q))
  envelope : ∀ V q y, ‖field (V,q) y‖ ≤ w y

/-- Convert a finite L¹ bound into the absolute integral budget. -/
theorem lp_one_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (A : ℝ) (hA : 0 ≤ A) (hf : SpinLpLe μ 1 f A) :
    Integrable f μ ∧ (∫ x, |f x| ∂μ) ≤ A := by
  have hB : eLpNorm f 1 μ ≤ ENNReal.ofReal A := hf.2
  have hLp := memLp_iff.mpr (hB.trans_lt ENNReal.ofReal_lt_top)
  have hi := memLp_one_iff_integrable.mp hLp
  refine ⟨hi,?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hf.1.aestronglyMeasurable] at hB
  simp_rw [← ofReal_norm,Real.norm_eq_abs] at hB
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun x => abs_nonneg _)] at hB
  exact (ENNReal.ofReal_le_ofReal_iff hA).1 hB

/-- Reorder the variables of a scalar transfer from the history convention
to the kernel-product convention used for conditional covariance. -/
theorem scalar_transfer_of_joint {n i : ℕ} {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hX : X.IsCompatible g (i+1))
    (hr : ∀ k < i+1, (g k).IsRegular Ag ∧ 0 < b k)
    (f : Config (X.Grp i) n → ℝ) (Q : Config (X.Grp (i+1)) n → ℝ)
    (U : Config (X.Grp i) n × Config (X.Grp (i+1)) n → X.Grp i → Amb n)
    (err : Config (X.Grp i) n × Config (X.Grp (i+1)) n → ℝ)
    (w : X.Grp i → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (herr : SpinLpLe (X.spinJoint g b β i) 1 err ε)
    (hw : ∀ V, SpinWeakDivergence (X.locBelow g b β i V) (fun q => U (q,V))
      (fun q => f q-Q V-err (q,V)))
    (hU : ∀ q V y, ‖U (q,V) y‖ ≤ w y) :
    Nonempty (ScalarTransfer (X.locMarginal g b β (i+1))
      (LocHistoryProof.bayesKernel X g b β i) f Q w ε) := by
  let μ := X.locMarginal (n := n) g b β (i+1)
  let π := LocHistoryProof.bayesKernel (n := n) X g b β i
  have hswap := joint_swap (β := β) hn hX hr
  have hLp : SpinLpLe (μ ⊗ₘ π) 1 (err ∘ Prod.swap) ε := by
    refine ⟨herr.1.comp_measurable measurable_swap,?_⟩
    rw [eLpNorm_comp_measurePreserving herr.1.aestronglyMeasurable hswap]
    exact herr.2
  obtain ⟨hi,hbound⟩ := lp_one_integral (μ ⊗ₘ π) _ ε he hLp
  refine ⟨⟨U ∘ Prod.swap,err ∘ Prod.swap,hi,hbound,?_,fun V q y => hU q V y⟩⟩
  intro V
  rw [LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by omega) hr i (by omega)]
  exact hw V

/-- The residual budget controls the error of the auxiliary first moment. -/
theorem ScalarTransfer.expectation {I Y : Type} [Fintype I] [MeasurableSpace Y] {n : ℕ}
    {μ : Measure Y} [IsProbabilityMeasure μ] {π : Kernel Y (Config I n)} [IsMarkovKernel π]
    {f : Config I n → ℝ} {Q : Y → ℝ} {w : I → ℝ} {ε : ℝ}
    (H : ScalarTransfer μ π f Q w ε) (A : ℝ)
    (hf : StronglyMeasurable f) (hA : ∀ q, |f q| ≤ A) :
    (∫ V, |(∫ q, f q ∂π V)-Q V| ∂μ) ≤ ε :=
  (conditional_expectation_transfer μ π f Q A hf hA H.error H.errorIntegrable
    H.field H.weak).2.trans H.errorBound

end SigmaModel.SpinCovarianceProof
