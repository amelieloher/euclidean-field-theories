module

public import SigmaModel.Proofs.Loc.History.Density
public import SigmaModel.Proofs.Loc.History.Product
public import SigmaModel.Proofs.Obs.Law.BlockKernel

/-! Last-level integration and restriction of the history law (L2721, L2765). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocHistoryProof

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ)

noncomputable def historyWeight {J : ℕ} (q : X.LocHistory J n) : ℝ :=
  X.locDensity g b β 0 (q 0) *
    ∏ i : Fin J, X.locTransition g b i (q i.castSucc) (q i.succ)

private theorem historyWeight_snoc {J : ℕ} (p : X.LocHistory J n)
    (V : Config (X.Grp (J + 1)) n) :
    historyWeight X g b β (Fin.snoc p V) =
      historyWeight X g b β p * X.locTransition g b J (p (Fin.last J)) V := by
  unfold historyWeight
  rw [Fin.prod_univ_castSucc, ← mul_assoc]
  have hz : Fin.snoc (α := fun k : Fin (J + 2) => Config (X.Grp k) n) p V 0 = p 0 :=
    Fin.snoc_castSucc (α := fun k : Fin (J + 2) => Config (X.Grp k) n) V p 0
  simp only [hz, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]

private theorem historyWeight_continuous (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n)
    {J : ℕ} (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) :
    Continuous (historyWeight (n := n) X g b β (J := J)) := by
  unfold historyWeight
  have h0 := (density_zero (n := n) X g b β (by omega)).1
  have he0 : Continuous (fun q : X.LocHistory J n => q 0) := continuous_apply _
  have hfirst := h0.comp he0
  have hstep (i : Fin J) : Continuous (fun q : X.LocHistory J n =>
      X.locTransition g b i (q i.castSucc) (q i.succ)) := by
    have ht := transition_continuous (n := n) X g b hBlock A hn i
      (hr i i.isLt).1 (hr i i.isLt).2
    have he : Continuous (fun q : X.LocHistory J n => (q i.castSucc, q i.succ)) :=
      (continuous_apply i.castSucc).prodMk (continuous_apply i.succ)
    have hc := ht.comp he
    exact hc
  exact hfirst.mul (continuous_finsetProd _ fun i _ => hstep i)

private theorem historyWeight_pos (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n)
    {J : ℕ} (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) (q : X.LocHistory J n) :
    0 < historyWeight X g b β q := by
  unfold historyWeight
  exact mul_pos ((density_zero X g b β (by omega)).2.1 (q 0))
    (Finset.prod_pos fun i _ =>
      transition_pos X g b hBlock A hn i (hr i i.isLt).1 (hr i i.isLt).2 _ _)

theorem history_finite (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n)
    {J : ℕ} (hr : ∀ i < J, (g i).IsRegular A ∧ 0 < b i) :
    IsFiniteMeasure (X.locHistoryLaw (n := n) g b β J) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : ∀ k : Fin (J + 1), IsProbabilityMeasure (productUnif (X.Grp k) n) := fun _ => by
    unfold productUnif
    infer_instance
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hw := historyWeight_continuous (n := n) X g b β hBlock A hn hr
  have hint := hw.integrable_of_hasCompactSupport
    (μ := Measure.pi fun k : Fin (J + 1) => productUnif (X.Grp k) n)
    (HasCompactSupport.of_compactSpace _)
  exact isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral

theorem measurable_snoc {J : ℕ} : Measurable
    (fun p : X.LocHistory J n × Config (X.Grp (J + 1)) n =>
      Fin.snoc (α := fun k : Fin (J + 2) => Config (X.Grp k) n) p.1 p.2) := by
  refine Measurable.of_eval fun k => Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp (measurable_fst :
      Measurable (Prod.fst : X.LocHistory J n × Config (X.Grp (J + 1)) n → _))

theorem lintegral_history_succ (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J + 1, (g i).IsRegular A ∧ 0 < b i)
    (F : X.LocHistory (J + 1) n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ q, F q ∂X.locHistoryLaw g b β (J + 1) =
      ∫⁻ p : X.LocHistory J n, ∫⁻ V, ENNReal.ofReal
        (X.locTransition g b J (p (Fin.last J)) V) * F (Fin.snoc p V)
        ∂productUnif (X.Grp (J + 1)) n ∂X.locHistoryLaw g b β J := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : ∀ k, IsProbabilityMeasure (productUnif (X.Grp k) n) := fun _ => by
    unfold productUnif
    infer_instance
  have hw := historyWeight_continuous (n := n) X g b β hBlock A hn hr
  have hprev := historyWeight_continuous (n := n) X g b β hBlock A hn
    (J := J) (fun i hi => hr i (by omega))
  let next (p : X.LocHistory J n) (V : Config (X.Grp (J + 1)) n) :=
    ENNReal.ofReal (X.locTransition g b J (p (Fin.last J)) V) * F (Fin.snoc p V)
  have ht := transition_continuous (n := n) X g b hBlock A hn J
    (hr J (Nat.lt_succ_self J)).1 (hr J (Nat.lt_succ_self J)).2
  have he : Continuous (fun p : X.LocHistory J n × Config (X.Grp (J + 1)) n =>
      (p.1 (Fin.last J), p.2)) :=
    ((continuous_apply (Fin.last J)).comp continuous_fst).prodMk continuous_snd
  have hnext : Measurable (Function.uncurry next) :=
    (ht.comp he).measurable.ennreal_ofReal.mul (hF.comp (measurable_snoc X))
  change ∫⁻ q, F q ∂(Measure.pi fun k : Fin (J + 2) => productUnif (X.Grp k) n).withDensity
    (fun q => ENNReal.ofReal (historyWeight X g b β q)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hw.measurable.ennreal_ofReal hF]
  rw [lintegral_pi_snoc _ _ (hw.measurable.ennreal_ofReal.mul hF)]
  change _ = ∫⁻ p, (∫⁻ V, next p V ∂productUnif (X.Grp (J + 1)) n)
    ∂(Measure.pi fun k : Fin (J + 1) => productUnif (X.Grp k) n).withDensity
      (fun p => ENNReal.ofReal (historyWeight X g b β p))
  have hInt : Measurable (fun p => ∫⁻ V, next p V ∂productUnif (X.Grp (J + 1)) n) :=
    hnext.lintegral_prod_right
  rw [lintegral_withDensity_eq_lintegral_mul _ hprev.measurable.ennreal_ofReal hInt]
  refine lintegral_congr fun p => ?_
  rw [Pi.mul_apply, ← lintegral_const_mul _ (Measurable.of_uncurry_left hnext)]
  refine lintegral_congr fun V => ?_
  have hp := historyWeight_pos X g b β hBlock A hn (J := J) (fun i hi => hr i (by omega)) p
  simp only [Pi.mul_apply, next, historyWeight_snoc, ENNReal.ofReal_mul hp.le, mul_assoc]

private theorem history_drop_last (hBlock : BlockKernel.Stmt) (A : ℕ → ℝ) (hn : 2 ≤ n) {J : ℕ}
    (hr : ∀ i < J + 1, (g i).IsRegular A ∧ 0 < b i) :
    (X.locHistoryLaw (n := n) g b β (J + 1)).map (fun q (k : Fin (J + 1)) => q k.castSucc) =
      X.locHistoryLaw g b β J := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hp : Measurable (fun (q : X.LocHistory (J + 1) n) (k : Fin (J + 1)) => q k.castSucc) :=
    Measurable.of_eval fun k => measurable_pi_apply k.castSucc
  rw [lintegral_map hF hp]
  have h := lintegral_history_succ X g b β hBlock A hn hr
    (fun q => F (fun k => q k.castSucc)) (hF.comp hp)
  rw [h]
  refine lintegral_congr fun p => ?_
  have heq (V : Config (X.Grp (J + 1)) n) :
      (fun k : Fin (J + 1) =>
        Fin.snoc (α := fun j : Fin (J + 2) => Config (X.Grp j) n) p V k.castSucc) = p :=
    funext fun k => Fin.snoc_castSucc (α := fun j : Fin (J + 2) => Config (X.Grp j) n) V p k
  simp only [heq]
  have hJ := hr J (Nat.lt_succ_self J)
  have ht := transition_continuous (n := n) X g b hBlock A hn J hJ.1 hJ.2
  have hpair : Continuous (fun V : Config (X.Grp (J + 1)) n => (p (Fin.last J), V)) :=
    continuous_const.prodMk continuous_id
  have hm := (ht.comp hpair).measurable.ennreal_ofReal
  change Measurable (fun V => ENNReal.ofReal (X.locTransition g b J (p (Fin.last J)) V)) at hm
  rw [lintegral_mul_const _ hm,
    transition_lintegral X g b hBlock A hn J hJ.1 hJ.2, one_mul]

end SigmaModel.LocHistoryProof

namespace SigmaModel

open LocHistoryProof

theorem LocHistoryRestriction.proof : LocHistoryRestriction.Stmt := by
  have hBlock := BlockKernel.proof
  intro n hn g A b β J X hcompat hr j hj
  induction J with
  | zero =>
      have he : j = 0 := by omega
      subst j
      exact Measure.map_id
  | succ J ih =>
      by_cases he : j = J + 1
      · subst j
        exact Measure.map_id
      · have hj' : j ≤ J := by omega
        have hcast : Measurable (fun (q : X.LocHistory J n) (k : Fin (j + 1)) =>
            q (Fin.castLE (Nat.succ_le_succ hj') k)) :=
          Measurable.of_eval fun k => measurable_pi_apply _
        have hdrop : Measurable
            (fun (q : X.LocHistory (J + 1) n) (k : Fin (J + 1)) => q k.castSucc) :=
          Measurable.of_eval fun k => measurable_pi_apply _
        rw [← ih (fun i hi => hcompat i (by omega)) (fun i hi => hr i (by omega)) hj',
          ← history_drop_last X g b β hBlock A (by omega) hr, Measure.map_map hcast hdrop]
        rfl

end SigmaModel
