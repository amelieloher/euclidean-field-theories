module

public import SigmaModel.Proofs.Spin.Accumulation.Telescope
public import SigmaModel.Proofs.Spin.Accumulation.WeightedArray
public import SigmaModel.Proofs.Spin.Covariance.Leading

/-! The one-step conditional variance telescope, L3747–L3755. -/

public section

namespace SigmaModel.SpinAccumulation

open MeasureTheory ProbabilityTheory SpinPredictionBounds SpinSameAncestor
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

variable {n m : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β : ℝ}
  {X : TorusChain} {D : SpinPredictionData n 1 g b 0}

/-- A local mean and its predicted next test have a small squared-moment defect. -/
theorem weighted_variance_step {S T E : Type} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure S) [IsProbabilityMeasure μ] (π : Kernel S T) [IsMarkovKernel π]
    (ν : Measure T) (hν : (μ ⊗ₘ π).map Prod.snd = ν)
    (f : boundedTests T E) (g : boundedTests S E)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hf : ∀ q, ‖f.val q‖ ≤ K) (hg : ∀ q, ‖g.val q‖ ≤ K)
    (hdef : SpinLpLe μ 2 ((kernelMap π f).val-g.val) ε) :
    |(∫ q, ‖f.val q‖^2 ∂ν) - (∫ q, ‖g.val q‖^2 ∂μ) -
      ∫ s, spinContractedCovariance (π s) f.val f.val ∂μ| ≤ 2*K*ε := by
  have hmean (s : S) : ‖(kernelMap π f).val s‖ ≤ K :=
    (norm_integral_le_of_norm_le_const (ae_of_all (π s) hf)).trans_eq (by simp)
  have hf' := MemLp.of_bound (kernelMap π f).property.1.aestronglyMeasurable K (ae_of_all _ hmean)
    (p := 2) (μ := μ)
  have hg' := MemLp.of_bound g.property.1.aestronglyMeasurable K (ae_of_all _ hg)
    (p := 2) (μ := μ)
  have hl (v : S → E) (hv : StronglyMeasurable v) (hb : ∀ q, ‖v q‖ ≤ K) :
      (eLpNorm v 2 μ).toReal ≤ K := by
    have h := (SpinLpLe.uniform (p := 2) (μ := μ) hv hb).2
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hK)
  have hfK := hl _ (kernelMap π f).property.1 hmean
  have hgK := hl _ g.property.1 hg
  have hd := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdef.2).trans_eq
    (ENNReal.toReal_ofReal hε)
  have h := square_moment_difference hf' hg' hfK hgK hd
  rw [kernel_variance μ π ν hν f]
  convert h using 1 <;> ring

/-- The covariance of the prediction combination is its weighted pair sum. -/
theorem weighted_covariance_identity {i : ℕ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hr : ∀ k < m, (g k).IsRegular Ag ∧ 0 < b k)
    (hX : X.IsCompatible g m) (hi : 0+i < m)
    (u : Lattice →₀ ℝ) (s : ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hF : ∀ x, StronglyMeasurable (D.eval (X.per (0+i)) i x))
    (hB : ∀ x q, ‖D.eval (X.per (0+i)) i x q‖ ≤ A) :
    (∫ V, spinContractedCovariance (LocHistoryProof.bayesKernel X g b β (0+i) V)
      (predSum D X u s i) (predSum D X u s i) ∂X.locMarginal g b β (0+i+1)) =
      spinQuadratic (fun x y => (D.amplitude i x/s)*(D.amplitude i y/s)*
        spinConditionalCov X g b β
          (fun q => spinRankOne (D.eval (X.per (0+i)) i x q))
          (fun q => spinRankOne (D.eval (X.per (0+i)) i y q))) u := by
  let π := LocHistoryProof.bayesKernel (n := n) X g b β (0+i)
  let μ := X.locMarginal (n := n) g b β (0+i+1)
  let : IsMarkovKernel π := LocHistoryProof.bayes_markov X g b β BlockKernel.proof Ag
    (by omega) hr (0+i) hi
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g Ag b β m X hX hr).2
    ⟨0+i+1, by omega⟩ |>.2.2.1
  let v := weightArray u (fun x => D.amplitude i x/s)
  have h := spin_covariance_sum μ π v (fun x => D.eval (X.per (0+i)) i x)
    A hA (fun x _ => hF x) (fun x _ => hB x)
  have he (q : Config (X.Grp (0+i)) n) : v.sum (fun x a => a • D.eval (X.per (0+i)) i x q) =
      predSum D X u s i q := by
    rw [weightArray_sum _ _ _ (by simp)]
    rfl
  simp_rw [he] at h
  have hπ (V : Config (X.Grp (0+i+1)) n) : π V = X.locBelow g b β (0+i) V :=
    LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof Ag (by omega) hr (0+i) hi V
  simp_rw [show ∀ V, π V = X.locBelow g b β (0+i) V from hπ] at h
  rw [← quadratic_weightArray]
  change (∫ V, spinContractedCovariance (π V) _ _ ∂μ) = _
  simp_rw [hπ]
  unfold spinQuadratic spinConditionalCov spinContractedCovariance
  exact h

end

end SigmaModel.SpinAccumulation
