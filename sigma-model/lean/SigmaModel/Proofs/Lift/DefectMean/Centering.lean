module

public import SigmaModel.Proofs.Lift.DefectMean.Mean
public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Statements.Lift.Assembly

/-! Removing the output term in a one-step defect approximation, L4069. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal
namespace SigmaModel
namespace LiftDefectMean

open Tools LiftTwisted

/-- The conditional mean of a smooth lift defect vanishes on every reverse fibre. -/
theorem defect_integral_zero {n J : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ)
    (hc : X.IsCompatible g J) (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n) (hU : LiftSmoothKernel U)
    (a : LiftLabel (X.Grp (i + 1)) n → ℝ) (V : Config (X.Grp (i + 1)) n) :
    let π := X.locBelow g b β i V
    let Z := fun q => X.liftError g b β i U a q V
    Integrable Z π ∧ (∫ q, Z q ∂π) = 0 := by
  obtain ⟨hi, ho, hi0, ho0⟩ :=
    LiftDefectMeanZero.proof n hn g A b β J X hc hr i i.isLt U hU V a
  dsimp only
  unfold TorusChain.liftError liftJointDiv
  exact ⟨hi.add ho, by rw [integral_add hi ho, hi0, ho0, add_zero]⟩

/-- A centered joint test approximated by a function of the first coordinate has norm
at most twice the residual norm, on any probability-kernel composition product. -/
theorem compProd_centered_bound {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Measure S) [SFinite ν] (B : Kernel S T) [IsMarkovKernel B]
    (p : ℝ≥0) (hp : 1 ≤ p) (Z : S × T → ℝ)
    (hzero : ∀ v, Integrable (fun q => Z (v, q)) (B v) ∧
      (∫ q, Z (v, q) ∂B v) = 0)
    (out : S → ℝ) (hout : MemLp out (p : ℝ≥0∞) ν) :
    let μ := ν ⊗ₘ B
    let d := out ∘ Prod.fst
    MemLp (Z - d) (p : ℝ≥0∞) μ →
      MemLp Z (p : ℝ≥0∞) μ ∧
      eLpNorm Z (p : ℝ≥0∞) μ ≤ 2 * eLpNorm (Z - d) (p : ℝ≥0∞) μ := by
  intro μ d hr
  have hm : MeasurePreserving Prod.fst μ ν :=
    ⟨measurable_fst, Measure.fst_compProd ν B⟩
  have hd := hout.comp_measurePreserving hm
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hr' : MemLp (Z - d) (ENNReal.ofReal (p : ℝ)) μ := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hr
  obtain ⟨_, _, hj⟩ := compProd_jensen ν B (p : ℝ) hp' (Z - d) hr'
  have hmean (v : S) : (∫ q, (Z - d) (v, q) ∂B v) = -out v := by
    change (∫ q, Z (v, q) - out v ∂B v) = _
    rw [integral_sub (hzero v).1 (integrable_const _), (hzero v).2, integral_const]
    simp
  rw [show (fun v => ∫ q, (Z - d) (v, q) ∂B v) = -out from funext hmean,
    eLpNorm_neg, ENNReal.ofReal_coe_nnreal] at hj
  have hdNorm : eLpNorm d (p : ℝ≥0∞) μ ≤ eLpNorm (Z - d) (p : ℝ≥0∞) μ := by
    have hh := hout.aestronglyMeasurable
    rw [← hm.map_eq] at hh
    rw [show eLpNorm d (p : ℝ≥0∞) μ = eLpNorm out (p : ℝ≥0∞) ν from
      (eLpNorm_map_measure hh hm.measurable.aemeasurable).symm.trans
        (congrArg (fun m => eLpNorm out (p : ℝ≥0∞) m) hm.map_eq)]
    exact hj
  have he : Z - d + d = Z := by abel
  have hp'' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  constructor
  · rw [← he]
    exact hr.add hd
  · calc
      eLpNorm Z (p : ℝ≥0∞) μ = eLpNorm (Z - d + d) (p : ℝ≥0∞) μ :=
        congrArg (fun f => eLpNorm f (p : ℝ≥0∞) μ) he.symm
      _ ≤ eLpNorm (Z - d) (p : ℝ≥0∞) μ + eLpNorm d (p : ℝ≥0∞) μ :=
        eLpNorm_add_le hp''
      _ ≤ 2 * eLpNorm (Z - d) (p : ℝ≥0∞) μ := by
        rw [two_mul]
        exact add_le_add_right hdNorm _

/-- Transport the centered bound along a measurable reading of a joint law. -/
theorem compProd_centered_bound_comp {S T Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace Ω]
    (ν : Measure S) [SFinite ν] (B : Kernel S T) [IsMarkovKernel B]
    (μ : Measure Ω) (e : Ω → S × T) (he : MeasurePreserving e μ (ν ⊗ₘ B))
    (p : ℝ≥0) (hp : 1 ≤ p) (Z : S × T → ℝ) (hz : Measurable Z)
    (hzero : ∀ v, Integrable (fun q => Z (v, q)) (B v) ∧
      (∫ q, Z (v, q) ∂B v) = 0)
    (out : S → ℝ) (hout : MemLp out (p : ℝ≥0∞) ν) :
    let f := Z - out ∘ Prod.fst
    MemLp (f ∘ e) (p : ℝ≥0∞) μ →
      MemLp (Z ∘ e) (p : ℝ≥0∞) μ ∧
      eLpNorm (Z ∘ e) (p : ℝ≥0∞) μ ≤ 2 * eLpNorm (f ∘ e) (p : ℝ≥0∞) μ := by
  intro f hres
  have hd : AEStronglyMeasurable (out ∘ Prod.fst) (ν ⊗ₘ B) := by
    have hm : MeasurePreserving Prod.fst (ν ⊗ₘ B) ν :=
      ⟨measurable_fst, Measure.fst_compProd ν B⟩
    exact (hout.comp_measurePreserving hm).aestronglyMeasurable
  have hf : AEStronglyMeasurable f (ν ⊗ₘ B) := hz.aestronglyMeasurable.sub hd
  rw [← he.map_eq] at hf
  have hres' := (memLp_map_measure_iff hf he.measurable.aemeasurable).2 hres
  rw [he.map_eq] at hres'
  obtain ⟨hL, hbound⟩ := compProd_centered_bound ν B p hp Z hzero out hout hres'
  refine ⟨hL.comp_measurePreserving he, ?_⟩
  rw [← eLpNorm_map_measure hz.aestronglyMeasurable he.measurable.aemeasurable,
    ← eLpNorm_map_measure hf he.measurable.aemeasurable, he.map_eq]
  exact hbound

/-- Centering a one-step lift defect costs at most twice the approximation norm. -/
theorem history_centered_bound {n J : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ)
    (hc : X.IsCompatible g J) (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (i : Fin J) (U : LiftKernel (X.Grp i) (X.Grp (i + 1)) n) (hU : LiftSmoothKernel U)
    (a : LiftLabel (X.Grp (i + 1)) n → ℝ) (p : ℝ≥0) (hp : 1 ≤ p)
    (out : Config (X.Grp (i + 1)) n → ℝ)
    (hout : MemLp out (p : ℝ≥0∞) (X.locMarginal g b β (i + 1))) :
    let μ := X.locHistoryLaw (n := n) g b β J
    let z := fun q : X.LocHistory J n => X.liftError g b β i U a (q i.castSucc) (q i.succ)
    let d := fun q : X.LocHistory J n => out (q i.succ)
    MemLp (z - d) (p : ℝ≥0∞) μ →
      MemLp z (p : ℝ≥0∞) μ ∧
      eLpNorm z (p : ℝ≥0∞) μ ≤ 2 * eLpNorm (z - d) (p : ℝ≥0∞) μ := by
  intro μ z d hres
  let ν := X.locMarginal (n := n) g b β (i + 1)
  let B := LocHistoryProof.bayesKernel (n := n) X g b β i
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g A b β J X hc hr).2 i.succ |>.2.2.1
  let : IsMarkovKernel B :=
    LocHistoryProof.bayes_markov X g b β BlockKernel.proof A (by omega) hr i i.isLt
  let Z := fun vq : Config (X.Grp (i + 1)) n × Config (X.Grp i) n =>
    X.liftError g b β i U a vq.2 vq.1
  have hD := reverse_smooth (n := n) (by omega) X g A b β i
    (fun k hk => hr k (by have := i.isLt; omega))
  have hs : Smooth (X.liftError g b β i U a) := jointDiv_smooth hU a hD
  have hmeas : Measurable (Function.uncurry (X.liftError g b β i U a)) :=
    hs.continuous.measurable
  have hz : Measurable Z := by
    change Measurable (Function.uncurry (X.liftError g b β i U a) ∘ Prod.swap)
    exact hmeas.comp measurable_swap
  have hmap := history_adjacent_measurePreserving (n := n) (β := β) hn hc hr i
  have hzero (V : Config (X.Grp (i + 1)) n) :
      Integrable (fun q => Z (V, q)) (B V) ∧ (∫ q, Z (V, q) ∂B V) = 0 := by
    rw [LocHistoryProof.bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i i.isLt]
    exact defect_integral_zero hn X g A b β hc hr i U hU a V
  exact compProd_centered_bound_comp ν B μ _ hmap p hp Z hz hzero out hout hres

end LiftDefectMean
end SigmaModel
