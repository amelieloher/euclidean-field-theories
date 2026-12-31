module

public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Loc.History.Bayes

/-! Forward and pointwise reverse kernels, with the reverse law over the whole future
(L2721, L3046–L3049, L3078–L3082). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LocHistoryProof

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)

private abbrev readLevel {J : ℕ} (q : X.LocHistory J n) (i : ℕ) (hi : i ≤ J) :
    Config (X.Grp i) n :=
  q ⟨i, Nat.lt_succ_of_le hi⟩

private theorem measurable_read {J : ℕ} (i : ℕ) (hi : i ≤ J) :
    Measurable (fun q : X.LocHistory J n => readLevel X q i hi) :=
  measurable_pi_apply _

private abbrev appendHistory {J : ℕ} (p : X.LocHistory J n)
    (V : Config (X.Grp (J + 1)) n) : X.LocHistory (J + 1) n :=
  Fin.snoc p V

private abbrev FutureTest (J i : ℕ) (F : X.LocHistory J n × Config (X.Grp i) n → ℝ≥0∞) :=
  ∀ p q : X.LocHistory J n, (∀ k : Fin (J + 1), i < k.val → p k = q k) →
    ∀ x, F (p, x) = F (q, x)

private abbrev ReverseTests (J i : ℕ) (hi : i < J) :=
  ∀ (F : X.LocHistory J n × Config (X.Grp i) n → ℝ≥0∞),
    Measurable F → FutureTest X J i F →
    ∫⁻ q, F (q, readLevel X q i hi.le) ∂X.locHistoryLaw g b β J =
      ∫⁻ q, ∫⁻ x, F (q, x) ∂bayesKernel X g b β i (readLevel X q (i + 1) hi)
        ∂X.locHistoryLaw g b β J

private theorem bayes_pair_test (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n)
    {J : ℕ} (hr : ∀ j < J + 1, (g j).IsRegular A ∧ 0 < b j)
    (H : Config (X.Grp (J + 1)) n → Config (X.Grp J) n → ℝ≥0∞)
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ q, ∫⁻ V, ENNReal.ofReal (X.locTransition g b J q V) * H V q
        ∂productUnif (X.Grp (J + 1)) n ∂X.locMarginal g b β J =
      ∫⁻ V, ∫⁻ q, H V q ∂bayesKernel X g b β J V ∂X.locMarginal g b β (J + 1) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let ρ := productUnif (X.Grp (J + 1)) n
  let : IsProbabilityMeasure ρ := by unfold ρ productUnif; infer_instance
  let μ := X.locMarginal (n := n) g b β J
  have hprefix (i : ℕ) (hi : i < J) := hr i (by omega)
  let : IsFiniteMeasure (X.locHistoryLaw (n := n) g b β J) :=
    history_finite X g b β hBlock A hn hprefix
  let : IsFiniteMeasure μ := by
    unfold μ
    rw [← history_terminal X g b β hBlock A hn hprefix]
    infer_instance
  let κ := bayesKernel (n := n) X g b β J
  let : IsMarkovKernel κ := bayes_markov X g b β hBlock A hn hr J (Nat.lt_succ_self J)
  have hJ := hr J (Nat.lt_succ_self J)
  let t (q : Config (X.Grp J) n) (V : Config (X.Grp (J + 1)) n) :=
    ENNReal.ofReal (X.locTransition g b J q V)
  have ht : Measurable (Function.uncurry t) :=
    (transition_continuous (n := n) X g b hBlock A hn J hJ.1 hJ.2).measurable.ennreal_ofReal
  let f (q : Config (X.Grp J) n) (V : Config (X.Grp (J + 1)) n) := t q V * H V q
  have hf : Measurable (Function.uncurry f) := ht.mul (hH.comp measurable_swap)
  change (∫⁻ q, ∫⁻ V, f q V ∂ρ ∂μ) = _
  rw [lintegral_lintegral_swap (f := f) hf.aemeasurable]
  let d (V : Config (X.Grp (J + 1)) n) := ENNReal.ofReal (X.locDensity g b β (J + 1) V)
  have hd : Measurable d :=
    (density_regularity (n := n) X g b β hBlock A hn hr (J + 1) le_rfl).1.measurable.ennreal_ofReal
  have hκ : Measurable (fun V => ∫⁻ q, H V q ∂κ V) := hH.lintegral_kernel_prod_right
  change _ = ∫⁻ V, (∫⁻ q, H V q ∂κ V) ∂ρ.withDensity d
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hκ]
  refine lintegral_congr fun V => ?_
  have hm : Measurable (fun q => f q V) := Measurable.of_uncurry_right hf
  have hdJ := (density_regularity (n := n) X g b β hBlock A hn hr J
    (Nat.le_succ J)).1.measurable.ennreal_ofReal
  unfold μ TorusChain.locMarginal
  rw [lintegral_withDensity_eq_lintegral_mul _ hdJ hm]
  exact (lintegral_bayes X g b β hBlock A hn hr J (Nat.lt_succ_self J) V (H V)
    (Measurable.of_uncurry_left hH)).symm

private theorem reverse_terminal_test (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n)
    {J : ℕ} (hr : ∀ j < J + 1, (g j).IsRegular A ∧ 0 < b j)
    (H : Config (X.Grp (J + 1)) n → Config (X.Grp J) n → ℝ≥0∞)
    (hH : Measurable (Function.uncurry H)) :
    ∫⁻ q : X.LocHistory (J + 1) n, H (q (Fin.last (J + 1))) (q (Fin.last J).castSucc)
        ∂X.locHistoryLaw g b β (J + 1) =
      ∫⁻ q : X.LocHistory (J + 1) n, ∫⁻ x, H (q (Fin.last (J + 1))) x
        ∂bayesKernel X g b β J (q (Fin.last (J + 1))) ∂X.locHistoryLaw g b β (J + 1) := by
  let ρ := productUnif (X.Grp (J + 1)) n
  let κ := bayesKernel (n := n) X g b β J
  let : IsMarkovKernel κ := bayes_markov X g b β hBlock A hn hr J (Nat.lt_succ_self J)
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure ρ := by unfold ρ productUnif; infer_instance
  have hlast : Measurable (fun q : X.LocHistory (J + 1) n => q (Fin.last (J + 1))) :=
    measurable_pi_apply _
  have hprev : Measurable (fun q : X.LocHistory J n => q (Fin.last J)) :=
    measurable_pi_apply _
  have hin : Measurable (fun q : X.LocHistory (J + 1) n => q (Fin.last J).castSucc) :=
    measurable_pi_apply _
  have hdiag : Measurable (fun q : X.LocHistory (J + 1) n =>
      H (q (Fin.last (J + 1))) (q (Fin.last J).castSucc)) := hH.comp (hlast.prodMk hin)
  rw [lintegral_history_succ X g b β hBlock A hn hr _ hdiag]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  let W (x : Config (X.Grp J) n) (V : Config (X.Grp (J + 1)) n) :=
    ENNReal.ofReal (X.locTransition g b J x V) * H V x
  have hJ := hr J (Nat.lt_succ_self J)
  have ht :=
    (transition_continuous (n := n) X g b hBlock A hn J hJ.1 hJ.2).measurable.ennreal_ofReal
  have hW : Measurable (Function.uncurry W) := ht.mul (hH.comp measurable_swap)
  have hL : Measurable (fun x => ∫⁻ V, W x V ∂ρ) := hW.lintegral_prod_right
  have hR : Measurable (fun V => ∫⁻ x, H V x ∂κ V) := hH.lintegral_kernel_prod_right
  change (∫⁻ p : X.LocHistory J n, ∫⁻ V, W (p (Fin.last J)) V ∂ρ ∂X.locHistoryLaw g b β J) =
    ∫⁻ q : X.LocHistory (J + 1) n, ∫⁻ x, H (q (Fin.last (J + 1))) x
      ∂κ (q (Fin.last (J + 1))) ∂X.locHistoryLaw g b β (J + 1)
  rw [← lintegral_map hL hprev, ← lintegral_map hR hlast,
    history_terminal X g b β hBlock A hn (J := J) (fun i hi => hr i (by omega)),
    history_terminal X g b β hBlock A hn hr]
  exact bayes_pair_test X g b β hBlock A hn hr H hH

private theorem reverse_base (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) (J : ℕ)
    (hr : ∀ i < J + 1, (g i).IsRegular A ∧ 0 < b i) :
    ReverseTests (n := n) X g b β (J + 1) J (Nat.lt_succ_self J) := by
  intro F hF hfuture
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let s := Classical.choice (nonempty_of_isProbabilityMeasure (sphUnif n))
  let p₀ : X.LocHistory J n := fun _ _ => s
  let H (V : Config (X.Grp (J + 1)) n) (x : Config (X.Grp J) n) :=
    F (appendHistory X p₀ V, x)
  have hsn := measurable_snoc (n := n) X (J := J)
  have hfill : Measurable (fun z : Config (X.Grp (J + 1)) n × Config (X.Grp J) n =>
      (p₀, z.1)) := measurable_const.prodMk measurable_fst
  have hpair : Measurable (fun z : Config (X.Grp (J + 1)) n × Config (X.Grp J) n =>
      (appendHistory X p₀ z.1, z.2)) := (hsn.comp hfill).prodMk measurable_snd
  have hH : Measurable (Function.uncurry H) := hF.comp hpair
  have hdep (q : X.LocHistory (J + 1) n) (x : Config (X.Grp J) n) :
      F (q, x) = H (q (Fin.last (J + 1))) x := by
    apply hfuture q (appendHistory X p₀ (q (Fin.last (J + 1)))) _ x
    refine fun k => Fin.lastCases ?_ (fun j hj => ?_) k
    · intro _
      simp only [appendHistory, Fin.snoc_last]
    · have hj' := j.isLt
      simp only [Fin.val_castSucc] at hj
      omega
  simp only [hdep]
  exact reverse_terminal_test X g b β hBlock A hn hr H hH

private theorem reverse_step (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J i : ℕ}
    (hi : i < J) (hr : ∀ j < J + 1, (g j).IsRegular A ∧ 0 < b j)
    (ih : ReverseTests (n := n) X g b β J i hi) :
    ReverseTests (n := n) X g b β (J + 1) i (by omega) := by
  intro F hF hfuture
  let ρ := productUnif (X.Grp (J + 1)) n
  let μ := X.locHistoryLaw (n := n) g b β J
  let κ := bayesKernel (n := n) X g b β i
  let : IsMarkovKernel κ := bayes_markov X g b β hBlock A hn hr i (by omega)
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : IsProbabilityMeasure ρ := by unfold ρ productUnif; infer_instance
  let T (p : X.LocHistory J n) (V : Config (X.Grp (J + 1)) n) :=
    ENNReal.ofReal (X.locTransition g b J (p (Fin.last J)) V)
  have hJ := hr J (Nat.lt_succ_self J)
  have ht := (transition_continuous (n := n) X g b hBlock A hn J hJ.1 hJ.2).measurable
  have hargs :
      Measurable (fun z : X.LocHistory J n × Config (X.Grp (J + 1)) n =>
        (z.1 (Fin.last J), z.2)) :=
    ((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd
  have hT : Measurable (Function.uncurry T) := (ht.comp hargs).ennreal_ofReal
  let G (p : X.LocHistory J n × Config (X.Grp i) n) :=
    ∫⁻ V, T p.1 V * F (appendHistory X p.1 V, p.2) ∂ρ
  have hsn := measurable_snoc (n := n) X (J := J)
  have hGprod : Measurable (fun z : (X.LocHistory J n × Config (X.Grp i) n) ×
      Config (X.Grp (J + 1)) n => T z.1.1 z.2 * F (appendHistory X z.1.1 z.2, z.1.2)) := by
    have hread : Measurable (fun z : (X.LocHistory J n × Config (X.Grp i) n) ×
        Config (X.Grp (J + 1)) n => (z.1.1, z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    exact (hT.comp hread).mul (hF.comp ((hsn.comp hread).prodMk measurable_fst.snd))
  have hG : Measurable G := hGprod.lintegral_prod_right'
  have hGfuture : FutureTest X J i G := by
    intro p q hpq x
    refine lintegral_congr fun V => ?_
    have hlast : p (Fin.last J) = q (Fin.last J) := hpq _ hi
    have hpV (k : Fin (J + 2)) (hk : i < k.val) :
        appendHistory X p V k = appendHistory X q V k := by
      revert hk
      refine Fin.lastCases ?_ (fun j hj => ?_) k
      · simp only [Fin.snoc_last, implies_true]
      · simpa only [Fin.snoc_castSucc] using hpq j hj
    change T p V * F (appendHistory X p V, x) = T q V * F (appendHistory X q V, x)
    rw [hfuture _ _ hpV x]
    simp only [T, hlast]
  have hbelow : Measurable (fun q : X.LocHistory (J + 1) n =>
      ∫⁻ x, F (q, x) ∂κ (readLevel X q (i + 1) (by omega))) := by
    let h := measurable_read (n := n) X (J := J + 1) (i + 1) (by omega)
    have hm := hF.lintegral_kernel_prod_right' (κ := κ.comap _ h)
    simpa only [Kernel.comap_apply] using hm
  have hdiag : Measurable (fun q : X.LocHistory (J + 1) n =>
      F (q, readLevel X q i (by omega))) :=
    hF.comp (measurable_id.prodMk (measurable_read X i (by omega)))
  rw [lintegral_history_succ X g b β hBlock A hn hr _ hdiag,
    lintegral_history_succ X g b β hBlock A hn hr _ hbelow]
  have hri (p : X.LocHistory J n) (V : Config (X.Grp (J + 1)) n) :
      readLevel X (appendHistory X p V) i (by omega) = readLevel X p i hi.le :=
    Fin.snoc_castSucc (α := fun k : Fin (J + 2) => Config (X.Grp k) n) V p ⟨i, by omega⟩
  have hro (p : X.LocHistory J n) (V : Config (X.Grp (J + 1)) n) :
      readLevel X (appendHistory X p V) (i + 1) (by omega) = readLevel X p (i + 1) hi :=
    Fin.snoc_castSucc (α := fun k : Fin (J + 2) => Config (X.Grp k) n) V p ⟨i + 1, by omega⟩
  simp only [hri, hro]
  change (∫⁻ p, G (p, readLevel X p i hi.le) ∂μ) =
    ∫⁻ p, ∫⁻ V, T p V * (∫⁻ x, F (appendHistory X p V, x) ∂κ (readLevel X p (i + 1) hi)) ∂ρ ∂μ
  rw [ih G hG hGfuture]
  refine lintegral_congr fun p => ?_
  let ν := κ (readLevel X p (i + 1) hi)
  have hslice : Measurable (fun z : Config (X.Grp i) n × Config (X.Grp (J + 1)) n =>
      ((p, z.1), z.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hsw := hGprod.comp hslice
  let L (x : Config (X.Grp i) n) (V : Config (X.Grp (J + 1)) n) :=
    T p V * F (appendHistory X p V, x)
  change Measurable (Function.uncurry L) at hsw
  change (∫⁻ x, ∫⁻ V, T p V * F (appendHistory X p V, x) ∂ρ ∂ν) =
    ∫⁻ V, T p V * (∫⁻ x, F (appendHistory X p V, x) ∂ν) ∂ρ
  rw [lintegral_lintegral_swap (f := L) hsw.aemeasurable]
  refine lintegral_congr fun V => ?_
  exact lintegral_const_mul (T p V) (hF.comp (measurable_const.prodMk measurable_id))

private theorem reverse_tests (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J i : ℕ}
    (hi : i < J) (hr : ∀ j < J, (g j).IsRegular A ∧ 0 < b j) :
    ReverseTests (n := n) X g b β J i hi := by
  induction J with
  | zero => omega
  | succ J ih =>
      by_cases h : i = J
      · subst i
        exact reverse_base X g b β hBlock A hn J hr
      · have hi' : i < J := by omega
        exact reverse_step X g b β hBlock A hn hi' hr (ih hi' fun j hj => hr j (by omega))

end SigmaModel.LocHistoryProof

namespace SigmaModel

open LocHistoryProof

private theorem history_reverse_compProd (hBlock : BlockKernel.Stmt) (n : ℕ) (hn : 2 ≤ n)
    (g : ℕ → StepGrid) (A : ℕ → ℝ) (b : ℕ → ℝ) (β : ℝ) (J : ℕ) (X : TorusChain)
    (hr : ∀ j < J, (g j).IsRegular A ∧ 0 < b j) (i : Fin J) :
    let I := {k : Fin (J + 1) // i.succ ≤ k}
    let future : X.LocHistory J n → (∀ k : I, Config (X.Grp k.val.val) n) :=
      fun q k => q k.val
    let μ := X.locHistoryLaw (n := n) g b β J
    let e : (∀ k : I, Config (X.Grp k.val.val) n) → Config (X.Grp (i + 1)) n :=
      fun V => V ⟨i.succ, le_rfl⟩
    let R := (bayesKernel (n := n) X g b β i).comap e (measurable_pi_apply _)
    (μ.map future) ⊗ₘ R = μ.map (fun q => (future q, q i.castSucc)) := by
  intro I future μ e R
  let : IsFiniteMeasure μ := history_finite X g b β hBlock A hn hr
  let κ := bayesKernel (n := n) X g b β i
  let : IsMarkovKernel κ := bayes_markov X g b β hBlock A hn hr i i.isLt
  let : IsMarkovKernel R := by
    change IsMarkovKernel (κ.comap e _)
    infer_instance
  have hf : Measurable future := Measurable.of_eval fun k => measurable_pi_apply k.val
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hFR : Measurable (fun V => ∫⁻ x, F (V, x) ∂R V) := hF.lintegral_kernel_prod_right'
  have hlast : Measurable (fun q : X.LocHistory J n => q i.castSucc) := measurable_pi_apply _
  rw [Measure.lintegral_compProd hF, lintegral_map hFR hf, lintegral_map hF (hf.prodMk hlast)]
  let G (z : X.LocHistory J n × Config (X.Grp i) n) := F (future z.1, z.2)
  have hG : Measurable G := hF.comp ((hf.comp measurable_fst).prodMk measurable_snd)
  have hGF : FutureTest X J i G := by
    intro p q hpq x
    have he : future p = future q := funext fun k => hpq k.val k.property
    change F (future p, x) = F (future q, x)
    rw [he]
  have htest := reverse_tests (n := n) X g b β hBlock A hn i.isLt hr G hG hGF
  exact htest.symm

theorem LocHistoryKernels.proof : LocHistoryKernels.Stmt := by
  intro n hn g A b β J X _ hr i
  obtain ⟨κ, hκ, hκapply⟩ := forward_kernel (n := n) X g b BlockKernel.proof A
    (by omega) i (hr i i.isLt).1 (hr i i.isLt).2
  refine ⟨⟨κ, hκ, hκapply⟩, ?_⟩
  let e (V : ∀ k : {k : Fin (J + 1) // i.succ ≤ k}, Config (X.Grp k.val.val) n) :
      Config (X.Grp (i + 1)) n := V ⟨i.succ, le_rfl⟩
  have he : Measurable e := measurable_pi_apply _
  let B := bayesKernel (n := n) X g b β i
  let : IsMarkovKernel B := bayes_markov X g b β BlockKernel.proof A (by omega) hr i i.isLt
  refine ⟨B.comap e he, inferInstance, ?_, ?_⟩
  · intro V
    rw [Kernel.comap_apply]
    exact bayes_eq_below X g b β BlockKernel.proof A (by omega) hr i i.isLt (e V)
  · exact history_reverse_compProd BlockKernel.proof n (by omega) g A b β J X hr i

end SigmaModel
