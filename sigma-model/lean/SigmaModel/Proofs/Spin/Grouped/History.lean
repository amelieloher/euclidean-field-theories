module

public import SigmaModel.Proofs.Spin.Prediction.StepDefect
public import SigmaModel.Proofs.Spin.Grouped.Lp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Reading the input and the full future in the weak energy identity, L3593–L3597. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.SpinGrouped

noncomputable section

variable {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)
    (i : Fin J)

abbrev Future := ∀ k : {k : Fin (J+1) // i.succ ≤ k}, Config (X.Grp k.val.val) n

@[expose] def readFuture (q : X.LocHistory J n) : Future (n := n) X i := fun k => q k.val

@[expose] def readPair (q : X.LocHistory J n) : Config (X.Grp i) n × Future (n := n) X i :=
  (q i.castSucc, readFuture (n := n) X i q)

@[expose] def readNext (q : Config (X.Grp i) n × Future (n := n) X i) :
    Config (X.Grp i) n × Config (X.Grp (i+1)) n :=
  (q.1, q.2 ⟨i.succ, le_rfl⟩)

@[expose] def futureLaw : Measure (Config (X.Grp i) n × Future (n := n) X i) :=
  (X.locHistoryLaw g b β J).map (readPair (n := n) X i)

theorem readPair_measurable : Measurable (readPair (n := n) X i) :=
  (measurable_pi_apply i.castSucc).prodMk (Measurable.of_eval fun _ => measurable_pi_apply _)

theorem readNext_measurable : Measurable (readNext (n := n) X i) :=
  measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd)

theorem readPair_preserving :
    MeasurePreserving (readPair (n := n) X i) (X.locHistoryLaw g b β J)
      (futureLaw X g b β i) := ⟨readPair_measurable X i, rfl⟩

theorem futureLaw_probability {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) :
    IsProbabilityMeasure (futureLaw (n := n) X g b β i) := by
  let : IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β J) :=
    (LocHistoryMarginals.proof n hn g A b β J X hcomp hr).1
  exact (Measure.isProbabilityMeasure_map_iff (readPair_measurable (n := n) X i).aemeasurable).2
    inferInstance

theorem readNext_preserving {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) :
    MeasurePreserving (readNext (n := n) X i) (futureLaw X g b β i)
      (X.spinJoint g b β i) := by
  have h := Tools.history_adjacent_measurePreserving (β := β) hn hcomp hr i
  have hswap := SpinPredictionBounds.joint_swap (X := X) (g := g) (b := b) (β := β)
    hn (fun k hk => hcomp k (by omega)) (fun k hk => hr k (by omega))
    (i := i.val)
  refine ⟨readNext_measurable X i, ?_⟩
  unfold futureLaw
  rw [Measure.map_map (readNext_measurable X i) (readPair_measurable X i)]
  exact (hswap.comp h).map_eq

theorem futureLaw_fubini {A : ℕ → ℝ}
    (hn : 3 ≤ n) (hcomp : X.IsCompatible g J)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (f : Config (X.Grp i) n × Future (n := n) X i → ℝ)
    (hf : Integrable f (futureLaw X g b β i)) :
    (∫ q, f q ∂futureLaw X g b β i) =
      ∫ v, (∫ q, f (q,v) ∂X.locBelow g b β i (v ⟨i.succ,le_rfl⟩))
        ∂(futureLaw (n := n) X g b β i).map Prod.snd := by
  let μ := X.locHistoryLaw (n := n) g b β J
  let ν := μ.map (readFuture (n := n) X i)
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn g A b β J X hcomp hr).1
  have hF : Measurable (readFuture (n := n) X i) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  obtain ⟨_, R, hR, hbelow, hmap⟩ := LocHistoryKernels.proof n hn g A b β J X hcomp hr i
  let : IsMarkovKernel R := hR
  change ν ⊗ₘ R = μ.map (fun q => (readFuture (n := n) X i q, q i.castSucc)) at hmap
  have hswap : (ν ⊗ₘ R).map Prod.swap = futureLaw (n := n) X g b β i := by
    have hm : Measurable (fun q : X.LocHistory J n => (readFuture X i q, q i.castSucc)) :=
      hF.prodMk (measurable_pi_apply i.castSucc)
    rw [hmap, Measure.map_map measurable_swap hm]
    rfl
  have hnuf : (futureLaw (n := n) X g b β i).map Prod.snd = ν := by
    unfold futureLaw
    rw [Measure.map_map measurable_snd (readPair_measurable X i)]
    rfl
  rw [← hswap] at hf
  rw [hnuf, ← hswap, integral_map measurable_swap.aemeasurable hf.aestronglyMeasurable]
  have hf' : Integrable (f ∘ Prod.swap) (ν ⊗ₘ R) :=
    (integrable_map_measure hf.aestronglyMeasurable measurable_swap.aemeasurable).mp hf
  change (∫ x, (f ∘ Prod.swap) x ∂ν ⊗ₘ R) = _
  rw [Measure.integral_compProd hf']
  simp_rw [hbelow]
  rfl

theorem lp_comp {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] {μ : Measure Ω} {ν : Measure Ω'} {f : Ω' → E} {r : Ω → Ω'}
    {p : ℝ≥0} {C : ℝ} (h : SpinLpLe ν p f C) (hr : MeasurePreserving r μ ν) :
    SpinLpLe μ p (f ∘ r) C :=
  ⟨h.1.comp_measurable hr.measurable, (eLpNorm_comp_measurePreserving
    h.1.aestronglyMeasurable hr).le.trans h.2⟩

end

end SigmaModel.SpinGrouped

