module

public import SigmaModel.Proofs.Tools.History.Norms
public import SigmaModel.Proofs.Tools.History.ReverseIBP

/-! The adjacent pair law with its smooth joint action, L4100. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LiftOffsetNear

open LocDerivative LocHistoryProof Bg

/-- A regular history admits smooth ambient extensions of the one-level actions. -/
theorem action_smooth {n : ℕ} (hn : 2 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hr : ∀ k < i, (g k).IsRegular A ∧ 0 < b k) :
    ∃ F : (X.Grp i → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) F ∧
      ∀ q : Config (X.Grp i) n, F (ambientConfig q) = X.locAction g b β i q := by
  obtain ⟨hs, hp⟩ := ambientDensity_smooth_pos (n := n) X BlockKernel.proof hn g b β A i hr
  let Z := periodPartition (X.per 0).proj n β
  have hZ : 0 < Z := partition_pos X (by omega) β
  refine ⟨fun v => -Real.log (ambientDensity X g b β i v / Z),
    ((hs.div_const Z).log (fun v => (div_pos (hp v) hZ).ne')).neg, ?_⟩
  intro q
  dsimp only
  rw [ambientDensity_eq]
  rfl

/-- The joint negative log density, represented on the sum of the two spin sets. -/
theorem jointAction_smooth {n : ℕ} (hn : 2 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (i : ℕ)
    (hr : ∀ k ≤ i, (g k).IsRegular A ∧ 0 < b k) :
    ∃ F : (X.Grp (i + 1) ⊕ X.Grp i → Amb n) → ℝ, ContDiff ℝ (⊤ : ENat) F ∧
      ∀ q V, F (ambientConfig (Sum.elim V q)) =
        X.locAction g b β i q - Real.log (X.locTransition g b i q V) := by
  obtain ⟨F, hs, he⟩ := action_smooth hn X g A b β i (fun k hk => hr k hk.le)
  let T := ambientTransition (n := n) X (g i) (b i) i
  have ht : ContDiff ℝ (⊤ : ENat) T :=
    ambientTransition_smooth X BlockKernel.proof hn (hr i le_rfl).1 (hr i le_rfl).2 i
  have hp (p : (X.Grp (i + 1) → Amb n) × (X.Grp i → Amb n)) : 0 < T p := by
    unfold T ambientTransition
    exact Finset.prod_pos fun _ _ => blockKernel_pos (by omega)
      (hr i le_rfl).1 _ _ _
  let R (p : X.Grp (i + 1) ⊕ X.Grp i → Amb n) := (p ∘ Sum.inl, p ∘ Sum.inr)
  have hR : ContDiff ℝ (⊤ : ENat) R :=
    (contDiff_pi.mpr fun _ => by fun_prop).prodMk (contDiff_pi.mpr fun _ => by fun_prop)
  refine ⟨fun p => F (R p).2 - Real.log (T (R p)), ?_, ?_⟩
  · exact (hs.comp (contDiff_snd.comp hR)).sub ((ht.comp hR).log fun p => (hp _).ne')
  · intro q V
    change F (ambientConfig q) - Real.log (T (ambientConfig V, ambientConfig q)) = _
    rw [he]
    rfl

/-- The sum-indexed adjacent configuration has the joint negative log density as its law. -/
theorem history_pair_measurePreserving {n J : ℕ} (hn : 3 ≤ n) (X : TorusChain)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ)
    (hc : X.IsCompatible g J) (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (i : Fin J)
    (F : (X.Grp (i.val + 1) ⊕ X.Grp i → Amb n) → ℝ)
    (hF : Continuous F)
    (he : ∀ q V, F (ambientConfig (Sum.elim V q)) =
      X.locAction g b β i q - Real.log (X.locTransition g b i q V)) :
    MeasurePreserving (fun h : X.LocHistory J n => Sum.elim (h i.succ) (h i.castSucc))
      (X.locHistoryLaw g b β J)
      ((productUnif (X.Grp (i.val + 1) ⊕ X.Grp i) n).withDensity
        fun q => ENNReal.ofReal (Real.exp (-F (ambientConfig q)))) := by
  classical
  let μ := X.locHistoryLaw (n := n) g b β J
  let I := X.Grp (i.val + 1) ⊕ X.Grp i
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : I => Sph n)
  let ν := X.locMarginal (n := n) g b β (i.val + 1)
  let B := bayesKernel (n := n) X g b β i
  let m := productUnif I n
  let m₀ := productUnif (X.Grp i) n
  let m₁ := productUnif (X.Grp (i.val + 1)) n
  let d (q : Config I n) := ENNReal.ofReal (Real.exp (-F (ambientConfig q)))
  have hd : Measurable d :=
    (Real.continuous_exp.comp (hF.neg.comp ambientConfig_continuous)).measurable.ennreal_ofReal
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure m₀ := by dsimp [m₀, productUnif]; infer_instance
  let : IsProbabilityMeasure ν :=
    (LocHistoryMarginals.proof n hn g A b β J X hc hr).2 i.succ |>.2.2.1
  let : IsMarkovKernel B := bayes_markov X g b β BlockKernel.proof A (by omega) hr i i.isLt
  have hpair := Tools.history_adjacent_measurePreserving hn hc hr i (β := β)
  have hprod : MeasurePreserving e.symm (m₁.prod m₀) m :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : I => sphUnif n)
  have hread : Measurable (fun h : X.LocHistory J n => Sum.elim (h i.succ) (h i.castSucc)) :=
    e.symm.measurable.comp hpair.measurable
  refine ⟨hread, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hread]
  change (∫⁻ h, f (Sum.elim (h i.succ) (h i.castSucc)) ∂μ) = ∫⁻ q, f q ∂m.withDensity d
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf]
  have hmap := hpair.lintegral_comp (f := fun z => f (e.symm z)) (hf.comp e.symm.measurable)
  change (∫⁻ h, f (e.symm (h i.succ, h i.castSucc)) ∂μ) =
    ∫⁻ q, d q * f q ∂m
  rw [hmap]
  change (∫⁻ z, (f ∘ e.symm) z ∂ν ⊗ₘ B) = ∫⁻ q, d q * f q ∂m
  rw [Measure.lintegral_compProd (hf.comp e.symm.measurable)]
  have hdf : Measurable (fun q : Config I n => d q * f q) := hd.mul hf
  rw [← hprod.lintegral_comp hdf,
    lintegral_prod (fun z => d (e.symm z) * f (e.symm z))
      (hdf.comp e.symm.measurable).aemeasurable]
  have hν : ν = m₁.withDensity (fun V => ENNReal.ofReal (X.locDensity g b β (i.val+1) V)) := rfl
  rw [hν, lintegral_withDensity_eq_lintegral_mul _
    ((density_regularity X g b β BlockKernel.proof A (by omega) hr (i.val + 1)
      (by omega)).1.measurable.ennreal_ofReal)
    ((hf.comp e.symm.measurable).lintegral_kernel_prod_right')]
  apply lintegral_congr
  intro V
  change ENNReal.ofReal (X.locDensity g b β (i.val + 1) V) *
      (∫⁻ q, f (Sum.elim V q) ∂B V) = ∫⁻ q, d (Sum.elim V q) * f (Sum.elim V q) ∂m₀
  rw [lintegral_bayes X g b β BlockKernel.proof A (by omega) hr i i.isLt V
    (fun q => f (Sum.elim V q))
    (hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))]
  apply lintegral_congr
  intro q
  have hq := (density_regularity X g b β BlockKernel.proof A (by omega) hr i i.isLt.le).2 q
  have ht := transition_pos X g b BlockKernel.proof A (by omega) i (hr i i.isLt).1
    (hr i i.isLt).2 q V
  dsimp [d]
  rw [he, TorusChain.locAction, neg_sub, sub_neg_eq_add, Real.exp_add,
    Real.exp_log ht, Real.exp_log hq, ENNReal.ofReal_mul ht.le]
  ring

end SigmaModel.LiftOffsetNear
