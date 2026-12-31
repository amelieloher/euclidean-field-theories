module

public import SigmaModel.Proofs.Loc.History.Restriction

/-! The joint law has the normalized observation marginals (L2721, L2765). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocHistoryProof

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)

private theorem history_terminal_zero (hn : 0 < n) :
    (X.locHistoryLaw (n := n) g b β 0).map (fun q => q 0) = X.locMarginal g b β 0 := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  let : ∀ k : Fin 1, IsProbabilityMeasure (productUnif (X.Grp k) n) := fun _ => by
    unfold productUnif
    infer_instance
  let f (q : Config (X.Grp 0) n) := ENNReal.ofReal (X.locDensity g b β 0 q)
  have hf : Measurable f := (density_zero (n := n) X g b β hn).1.measurable.ennreal_ofReal
  have he := measurePreserving_piUnique (fun k : Fin 1 => productUnif (X.Grp k) n)
  have he' : MeasurePreserving (fun q : X.LocHistory 0 n => q 0)
      (Measure.pi fun k : Fin 1 => productUnif (X.Grp k) n) (productUnif (X.Grp 0) n) := he
  have hμ : X.locHistoryLaw (n := n) g b β 0 =
      (Measure.pi fun k : Fin 1 => productUnif (X.Grp k) n).withDensity (fun q => f (q 0)) := by
    unfold TorusChain.locHistoryLaw f
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF he'.measurable, hμ]
  change (∫⁻ q, F (q 0) ∂(Measure.pi fun k : Fin 1 => productUnif (X.Grp k) n).withDensity
      (fun q => f (q 0))) = ∫⁻ q, F q ∂(productUnif (X.Grp 0) n).withDensity f
  have hF' : Measurable (fun q : X.LocHistory 0 n => F (q 0)) := hF.comp he'.measurable
  have hf' : Measurable (fun q : X.LocHistory 0 n => f (q 0)) := hf.comp he'.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hf' hF',
    lintegral_withDensity_eq_lintegral_mul _ hf hF]
  exact he'.lintegral_comp (hf.mul hF)

theorem history_terminal (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) :
    (X.locHistoryLaw (n := n) g b β J).map (fun q => q (Fin.last J)) =
      X.locMarginal g b β J := by
  induction J with
  | zero => exact history_terminal_zero X g b β (by omega)
  | succ J ih =>
      let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
      let : IsProbabilityMeasure (productUnif (X.Grp (J + 1)) n) := by
        unfold productUnif
        infer_instance
      let μ := X.locHistoryLaw (n := n) g b β J
      let ρ := productUnif (X.Grp (J + 1)) n
      have hm : μ.map (fun q => q (Fin.last J)) = X.locMarginal g b β J :=
        ih fun i hi => hr i (by omega)
      have hc := (density_regularity (n := n) X g b β hBlock A hn hr J (by omega)).1
      have hc' := (density_regularity (n := n) X g b β hBlock A hn hr (J + 1) le_rfl).1
      let : IsFiniteMeasure μ :=
        history_finite X g b β hBlock A hn (fun i hi => hr i (by omega))
      refine Measure.ext_of_lintegral _ fun F hF => ?_
      have hlast : Measurable (fun q : X.LocHistory (J + 1) n => q (Fin.last (J + 1))) :=
        measurable_pi_apply _
      have hJ := hr J (Nat.lt_succ_self J)
      have ht := transition_continuous (n := n) X g b hBlock A hn J hJ.1 hJ.2
      let t (q : Config (X.Grp J) n) (V : Config (X.Grp (J + 1)) n) :=
        ENNReal.ofReal (X.locTransition g b J q V)
      have htm : Measurable (Function.uncurry t) := ht.measurable.ennreal_ofReal
      have he : Measurable (fun p : X.LocHistory J n × Config (X.Grp (J + 1)) n =>
          (p.1 (Fin.last J), p.2)) :=
        ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
      have hfun : Measurable (fun p : X.LocHistory J n × Config (X.Grp (J + 1)) n =>
          t (p.1 (Fin.last J)) p.2 * F p.2) := (htm.comp he).mul (hF.comp measurable_snd)
      have hread : Measurable (fun q : X.LocHistory (J + 1) n => F (q (Fin.last (J + 1)))) :=
        hF.comp hlast
      rw [lintegral_map hF hlast, lintegral_history_succ X g b β hBlock A hn hr _ hread]
      simp only [Fin.snoc_last]
      change (∫⁻ p, ∫⁻ V, t (p (Fin.last J)) V * F V ∂ρ ∂μ) = _
      rw [lintegral_lintegral_swap hfun.aemeasurable, TorusChain.locMarginal]
      change _ = ∫⁻ V : Config (X.Grp (J + 1)) n, F V
        ∂ρ.withDensity (fun V => ENNReal.ofReal (X.locDensity g b β (J + 1) V))
      rw [lintegral_withDensity_eq_lintegral_mul _ hc'.measurable.ennreal_ofReal hF]
      refine lintegral_congr fun V => ?_
      have heval : Measurable (fun p : X.LocHistory J n => p (Fin.last J)) :=
        measurable_pi_apply _
      have htV : Measurable (fun q => t q V) := Measurable.of_uncurry_right htm
      have hp : Measurable (fun p : X.LocHistory J n => t (p (Fin.last J)) V) :=
        htV.comp heval
      rw [lintegral_mul_const _ hp, ← lintegral_map htV heval, hm]
      rw [TorusChain.locMarginal, lintegral_withDensity_eq_lintegral_mul _
        hc.measurable.ennreal_ofReal htV]
      simp only [Pi.mul_apply,
        density_lintegral_succ X g b β hBlock A hn hr J (Nat.lt_succ_self J) V, t]

end SigmaModel.LocHistoryProof

namespace SigmaModel

open LocHistoryProof

theorem LocHistoryMarginals.proof : LocHistoryMarginals.Stmt := by
  have hBlock := BlockKernel.proof
  intro n hn g A b β J X hcompat hr
  have h0 := (density_zero (n := n) X g b β (by omega)).2.2
  have hprob0 : IsProbabilityMeasure (X.locMarginal (n := n) g b β 0) := by
    constructor
    simpa only [TorusChain.locMarginal, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using h0
  have hprob : IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β J) := by
    have hrest := LocHistoryRestriction.proof n hn g A b β J X hcompat hr 0 (by omega)
    have hterm := history_terminal (n := n) X g b β hBlock A (by omega)
      (J := 0) (fun i hi => hr i (by omega))
    let : IsProbabilityMeasure (X.locHistoryLaw (n := n) g b β 0) := by
      rw [← hterm] at hprob0
      exact Measure.isProbabilityMeasure_of_map
        (μ := X.locHistoryLaw (n := n) g b β 0) (measurable_pi_apply (Fin.last 0)).aemeasurable
    have hrestrict : Measurable (fun (q : X.LocHistory J n) (k : Fin 1) =>
        q (Fin.castLE (Nat.succ_le_succ (Nat.zero_le J)) k)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    rw [← hrest] at this
    exact Measure.isProbabilityMeasure_of_map hrestrict.aemeasurable
  refine ⟨hprob, fun i => ?_⟩
  have hi : i.val ≤ J := by omega
  obtain ⟨hc, hp⟩ := density_regularity (n := n) X g b β hBlock A (by omega) hr i hi
  have hrest := LocHistoryRestriction.proof n hn g A b β J X hcompat hr i hi
  have hterm := history_terminal (n := n) X g b β hBlock A (by omega)
    (J := i.val) (fun k hk => hr k (by omega))
  have he : (X.locHistoryLaw (n := n) g b β J).map (fun q => q i) =
      X.locMarginal g b β i := by
    have hf : Measurable (fun q : X.LocHistory i.val n => q (Fin.last i.val)) :=
      measurable_pi_apply _
    have hg : Measurable (fun (q : X.LocHistory J n) (k : Fin (i.val + 1)) =>
        q (Fin.castLE (Nat.succ_le_succ hi) k)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    rw [← hterm, ← hrest, Measure.map_map hf hg]
    rfl
  refine ⟨hc, hp, ?_, he⟩
  rw [← he]
  infer_instance

end SigmaModel
