module

public import SigmaModel.Proofs.Loc.History.Kernels
public import SigmaModel.Proofs.Tools.History.Jensen

/-! The marginal laws of one level and of two adjacent levels identify their L^p norms
under the history law (L2721–L2726, L3807–L3813). Use the reverse Bayes kernel for
adjacent-level tests and `LocHistoryKernels.proof` for conditioning on the full future. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Tools

variable {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    {A : ℕ → ℝ}

/-- Reading one level of a regular history preserves its specified marginal law. -/
theorem history_level_measurePreserving (hn : 3 ≤ n) (hcompat : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin (J + 1)) :
    MeasurePreserving (fun q : X.LocHistory J n => q i)
      (X.locHistoryLaw g b β J) (X.locMarginal g b β i) :=
  ⟨measurable_pi_apply _, (LocHistoryMarginals.proof n hn g A b β J X hcompat hr).2 i |>.2.2.2⟩

/-- The L^p norm of a one-level test can be computed under its marginal law. -/
theorem history_level_eLpNorm {E : Type*} [NormedAddCommGroup E]
    (hn : 3 ≤ n) (hcompat : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin (J + 1))
    (p : ℝ≥0∞) (f : Config (X.Grp i) n → E)
    (hf : AEStronglyMeasurable f (X.locMarginal g b β i)) :
    eLpNorm (fun q : X.LocHistory J n => f (q i)) p (X.locHistoryLaw g b β J) =
      eLpNorm f p (X.locMarginal g b β i) := by
  have h := history_level_measurePreserving (β := β) hn hcompat hr i
  rw [← h.map_eq] at hf ⊢
  exact (eLpNorm_map_measure hf h.measurable.aemeasurable).symm

/-- Adjacent levels in output-input order have the marginal times the Bayes kernel as law. -/
theorem history_adjacent_measurePreserving (hn : 3 ≤ n) (hcompat : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J) :
    MeasurePreserving (fun q : X.LocHistory J n => (q i.succ, q i.castSucc))
      (X.locHistoryLaw g b β J)
      ((X.locMarginal g b β (i + 1)) ⊗ₘ LocHistoryProof.bayesKernel X g b β i) := by
  let μ := X.locHistoryLaw (n := n) g b β J
  let I := {k : Fin (J + 1) // i.succ ≤ k}
  let o : I := ⟨i.succ, le_rfl⟩
  let future : X.LocHistory J n → (∀ k : I, Config (X.Grp k.val.val) n) :=
    fun q k => q k.val
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  have hfuture : Measurable future := Measurable.of_eval fun _ => measurable_pi_apply _
  have he : Measurable (fun V : (∀ k : I, Config (X.Grp k.val.val) n) => V o) :=
    measurable_pi_apply _
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn g A b β J X hcompat hr).1
  let : IsProbabilityMeasure (X.locMarginal (n := n) g b β (i + 1)) :=
    (LocHistoryMarginals.proof n hn g A b β J X hcompat hr).2 i.succ |>.2.2.1
  let : IsMarkovKernel B :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof A (by omega) hr i i.isLt
  obtain ⟨_, R, hR, hRV, hmap⟩ :=
    LocHistoryKernels.proof n hn g A b β J X hcompat hr i
  change (μ.map future) ⊗ₘ R = μ.map (fun q => (future q, q i.castSucc)) at hmap
  let : IsMarkovKernel R := hR
  have hread := (measurable_pi_apply (X := fun k : Fin (J + 1) =>
    Config (X.Grp k.val) n) i.succ).prodMk (measurable_pi_apply i.castSucc)
  refine ⟨hread, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  let f := fun z : (∀ k : I, Config (X.Grp k.val.val) n) × Config (X.Grp i) n =>
    F (z.1 o, z.2)
  have hf : Measurable f := hF.comp ((he.comp measurable_fst).prodMk measurable_snd)
  have hproj : (μ.map future).map (fun V => V o) = X.locMarginal g b β (i + 1) := by
    rw [Measure.map_map he hfuture]
    exact (history_level_measurePreserving hn hcompat hr i.succ).map_eq
  have hFint : Measurable (fun V => ∫⁻ q, F (V, q) ∂B V) :=
    hF.lintegral_kernel_prod_right'
  change (∫⁻ z, F z ∂μ.map (fun q => (q i.succ, q i.castSucc))) =
    ∫⁻ z, F z ∂(X.locMarginal g b β (i + 1) ⊗ₘ B)
  rw [lintegral_map hF hread]
  rw [Measure.lintegral_compProd (μ := X.locMarginal g b β (i + 1)) (κ := B) hF]
  change _ = ∫⁻ V, (∫⁻ q, F (V, q) ∂B V) ∂X.locMarginal g b β (i + 1)
  rw [← hproj, lintegral_map hFint he]
  have hleft : (∫⁻ q, F (q i.succ, q i.castSucc) ∂μ) =
      ∫⁻ z, f z ∂(μ.map (fun q => (future q, q i.castSucc))) := by
    exact (lintegral_map (μ := μ) hf
      (hfuture.prodMk (measurable_pi_apply i.castSucc))).symm
  rw [hleft, ← hmap]
  calc
    _ = ∫⁻ V, (∫⁻ q, f (V, q) ∂R V) ∂μ.map future :=
      Measure.lintegral_compProd hf
    _ = _ := by
      refine lintegral_congr fun V => ?_
      rw [hRV V, ← LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega)
        hr i i.isLt (V o)]

/-- A two-level L^p norm is computed under the marginal times the Bayes kernel. -/
theorem history_adjacent_eLpNorm {E : Type*} [NormedAddCommGroup E]
    (hn : 3 ≤ n) (hcompat : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J)
    (p : ℝ≥0∞) (f : Config (X.Grp (i + 1)) n × Config (X.Grp i) n → E)
    (hf : AEStronglyMeasurable f
      ((X.locMarginal g b β (i + 1)) ⊗ₘ LocHistoryProof.bayesKernel X g b β i)) :
    eLpNorm (fun q : X.LocHistory J n => f (q i.succ, q i.castSucc)) p (X.locHistoryLaw g b β J) =
      eLpNorm f p ((X.locMarginal g b β (i + 1)) ⊗ₘ LocHistoryProof.bayesKernel X g b β i) := by
  have h := history_adjacent_measurePreserving (β := β) hn hcompat hr i
  rw [← h.map_eq] at hf ⊢
  exact (eLpNorm_map_measure hf h.measurable.aemeasurable).symm

end SigmaModel.Tools

