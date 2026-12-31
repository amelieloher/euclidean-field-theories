module

public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Loc.History.Restriction
public import Mathlib.Probability.Kernel.Composition.Prod

/-! Conditional forward recursion used for the resampling histories, L3813, L3826. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LiftInitial

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (A : ℕ → ℝ) (hn : 2 ≤ n)

@[expose] noncomputable def forwardHist {J : ℕ} (q : Config (X.Grp 0) n) :
    Measure (X.LocHistory J n) :=
  (X.liftFutureLaw (J := J) g b q).map
    (fun V => (Fin.cases q V : X.LocHistory J n))

theorem measurable_cases {J : ℕ} :
    Measurable (fun z : Config (X.Grp 0) n ×
        (∀ j : Fin J, Config (X.Grp (j.val + 1)) n) =>
      (Fin.cases z.1 z.2 : X.LocHistory J n)) := by
  apply Measurable.of_eval
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact measurable_fst
  · exact (measurable_pi_apply k).comp measurable_snd

private noncomputable def weight {J : ℕ} (q : Config (X.Grp 0) n)
    (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) : ℝ :=
  let h : X.LocHistory J n := Fin.cases q V
  ∏ j : Fin J, X.locTransition g b j (h j.castSucc) (h j.succ)

include hn in
private theorem measurable_weight {J : ℕ} (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (q : Config (X.Grp 0) n) : Measurable (weight (J := J) X g b q) := by
  have hs (j : Fin J) : Continuous (fun h : X.LocHistory J n =>
      X.locTransition g b j (h j.castSucc) (h j.succ)) := by
    have ht := LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof A hn j
      (hr j j.isLt).1 (hr j j.isLt).2
    have he : Continuous (fun h : X.LocHistory J n => (h j.castSucc, h j.succ)) :=
      (continuous_apply j.castSucc).prodMk (continuous_apply j.succ)
    have hc := ht.comp he
    exact hc
  have hprod : Continuous (fun h : X.LocHistory J n =>
      ∏ j : Fin J, X.locTransition g b j (h j.castSucc) (h j.succ)) :=
    continuous_finsetProd _ fun j _ => hs j
  have hcase : Measurable (fun V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n =>
      (Fin.cases q V : X.LocHistory J n)) :=
    (measurable_cases (n := n) X).comp (measurable_const.prodMk measurable_id)
  exact hprod.measurable.comp hcase

private theorem cases_snoc {J : ℕ} (q : Config (X.Grp 0) n)
    (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) (W : Config (X.Grp (J + 1)) n) :
    (Fin.cases q (Fin.snoc V W) : X.LocHistory (J + 1) n) =
      Fin.snoc (Fin.cases q V) W := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · exact (Fin.snoc_castSucc (α := fun k : Fin (J + 2) => Config (X.Grp k) n)
      W (Fin.cases q V) 0).symm
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (Fin.snoc_last (α := fun j : Fin (J + 1) => Config (X.Grp (j.val + 1)) n)
        W V).trans (Fin.snoc_last (α := fun k : Fin (J + 2) => Config (X.Grp k) n)
          W (Fin.cases q V)).symm
    · change Fin.snoc (α := fun j : Fin (J + 1) => Config (X.Grp (j.val + 1)) n)
        V W i.castSucc = Fin.snoc (α := fun k : Fin (J + 2) => Config (X.Grp k) n)
          (Fin.cases q V) W i.succ.castSucc
      have hf := Fin.snoc_castSucc
        (α := fun k : Fin (J + 2) => Config (X.Grp k) n)
        W (Fin.cases q V : X.LocHistory J n) i.succ
      exact (Fin.snoc_castSucc
        (α := fun j : Fin (J + 1) => Config (X.Grp (j.val + 1)) n) W V i).trans hf.symm

private theorem weight_snoc {J : ℕ} (q : Config (X.Grp 0) n)
    (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) (W : Config (X.Grp (J + 1)) n) :
    weight X g b q (Fin.snoc V W) =
      weight X g b q V * X.locTransition g b J
        ((Fin.cases q V : X.LocHistory J n) (Fin.last J)) W := by
  unfold weight
  rw [cases_snoc X q V W, Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]

include hn in
private theorem weight_nonneg {J : ℕ}
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (q : Config (X.Grp 0) n) (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) :
    0 ≤ weight X g b q V := Finset.prod_nonneg fun j _ =>
  (LocHistoryProof.transition_pos X g b BlockKernel.proof A hn j
    (hr j j.isLt).1 (hr j j.isLt).2 _ _).le

include hn in
/-- The conditional forward integral expressed against the independent reference areas. -/
private theorem forwardHist_lintegral {J : ℕ} (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (q : Config (X.Grp 0) n) (F : X.LocHistory J n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ h, F h ∂forwardHist X g b q =
      ∫⁻ V, ENNReal.ofReal (weight X g b q V) * F (Fin.cases q V)
        ∂Measure.pi (fun j : Fin J => productUnif (X.Grp (j.val + 1)) n) := by
  have hm : Measurable (fun V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n =>
      (Fin.cases q V : X.LocHistory J n)) :=
    (measurable_cases X).comp (measurable_const.prodMk measurable_id)
  unfold forwardHist
  rw [lintegral_map hF hm]
  change ∫⁻ V, F (Fin.cases q V) ∂(Measure.pi fun j : Fin J =>
    productUnif (X.Grp (j.val + 1)) n).withDensity
      (fun V => ENNReal.ofReal (weight X g b q V)) = _
  have hw := (measurable_weight X g b A hn hr q).ennreal_ofReal
  have hFV : Measurable (fun V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n =>
      F (Fin.cases q V)) := hF.comp hm
  exact lintegral_withDensity_eq_lintegral_mul _ hw hFV

include hn in
theorem forwardHist_succ {J : ℕ} (hr : ∀ k < J + 1, (g k).IsRegular A ∧ 0 < b k)
    (q : Config (X.Grp 0) n) (F : X.LocHistory (J + 1) n → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ h, F h ∂forwardHist X g b q =
      ∫⁻ p, ∫⁻ V, ENNReal.ofReal (X.locTransition g b J (p (Fin.last J)) V) *
        F (Fin.snoc p V) ∂productUnif (X.Grp (J + 1)) n ∂forwardHist X g b q := by
  have := isProbabilityMeasure_sphUnif (show 0 < n by omega)
  have (k : ℕ) : IsProbabilityMeasure (productUnif (X.Grp k) n) := by
    unfold productUnif
    infer_instance
  have hm : Measurable (fun V : ∀ j : Fin (J + 1), Config (X.Grp (j.val + 1)) n =>
      (Fin.cases q V : X.LocHistory (J + 1) n)) :=
    (measurable_cases X).comp (measurable_const.prodMk measurable_id)
  rw [forwardHist_lintegral X g b A hn hr q F hF]
  have hw := (measurable_weight X g b A hn hr q).ennreal_ofReal
  have hFV : Measurable (fun V : ∀ j : Fin (J + 1), Config (X.Grp (j.val + 1)) n =>
      F (Fin.cases q V)) := hF.comp hm
  erw [LocHistoryProof.lintegral_pi_snoc _ _ (hw.mul hFV)]
  let K (p : X.LocHistory J n) (V : Config (X.Grp (J + 1)) n) :=
    ENNReal.ofReal (X.locTransition g b J (p (Fin.last J)) V) * F (Fin.snoc p V)
  have ht := LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof A hn J
    (hr J (by omega)).1 (hr J (by omega)).2
  have he : Measurable (fun z : X.LocHistory J n × Config (X.Grp (J + 1)) n =>
      (z.1 (Fin.last J), z.2)) :=
    ((measurable_pi_apply (Fin.last J)).comp measurable_fst).prodMk measurable_snd
  have htrans := (ht.measurable.comp he).ennreal_ofReal
  have hsnoc := hF.comp (LocHistoryProof.measurable_snoc X)
  have hK : Measurable (Function.uncurry K) := htrans.mul hsnoc
  change _ = ∫⁻ p, (∫⁻ W, K p W ∂productUnif (X.Grp (J + 1)) n)
    ∂forwardHist X g b q
  rw [forwardHist_lintegral X g b A hn (fun k hk => hr k (by omega)) q _
    hK.lintegral_prod_right]
  refine lintegral_congr fun V => ?_
  rw [← lintegral_const_mul _ (Measurable.of_uncurry_left hK)]
  refine lintegral_congr fun W => ?_
  simp only [Pi.mul_apply, weight_snoc, cases_snoc,
    ENNReal.ofReal_mul (weight_nonneg X g b A hn (fun k hk => hr k (by omega)) q V),
    K, mul_assoc]

include A hn in
/-- A zero-length history is the deterministic microscopic configuration. -/
theorem forwardHist_zero (q : Config (X.Grp 0) n) :
    forwardHist (J := 0) X g b q =
      Measure.dirac (Fin.cases q (fun i : Fin 0 => i.elim0) : X.LocHistory 0 n) := by
  have := Tools.liftFutureLaw_probability (J := 0) X g b A hn (by omega) q
  have he : (fun V : ∀ j : Fin 0, Config (X.Grp (j.val + 1)) n =>
      (Fin.cases q V : X.LocHistory 0 n)) =
      fun _ => Fin.cases q (fun i : Fin 0 => i.elim0) := by
    funext V i
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    rfl
  unfold forwardHist
  rw [he, Measure.map_const, measure_univ, one_smul]

end SigmaModel.LiftInitial
