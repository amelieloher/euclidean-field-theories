module

public import SigmaModel.Proofs.Lift.ResampleCoupled.HistoryStep

/-! Pointwise forward conditioning with the last observation adjoined (L3813, L3844). -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)

private abbrev Future (j : ℕ) := ∀ k : Fin j, Config (X.Grp (k.val + 1)) n

private theorem measurable_cases (j : ℕ) (q : Config (X.Grp 0) n) :
    Measurable (fun V : Future (n := n) X j => (Fin.cases q V : X.LocHistory j n)) := by
  apply Measurable.of_eval
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · exact measurable_const
  · exact measurable_pi_apply i

private noncomputable def futureWeight (j : ℕ) (q : Config (X.Grp 0) n)
    (V : Future (n := n) X j) : ℝ :=
  let h : X.LocHistory j n := Fin.cases q V
  ∏ k : Fin j, X.locTransition g b k (h k.castSucc) (h k.succ)

private theorem cases_snoc {j : ℕ} (q : Config (X.Grp 0) n)
    (V : Future (n := n) X j) (W : Config (X.Grp (j + 1)) n) :
    (Fin.cases q (Fin.snoc (α := fun k : Fin (j + 1) => Config (X.Grp (k.val + 1)) n)
        V W) : X.LocHistory (j + 1) n) = Fin.snoc (Fin.cases q V) W := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · exact (Fin.snoc_castSucc (α := fun k : Fin (j + 2) => Config (X.Grp k) n)
      W (Fin.cases q V) 0).symm
  · refine Fin.lastCases ?_ (fun a => ?_) i
    · exact (Fin.snoc_last (α := fun k : Fin (j + 1) => Config (X.Grp (k.val + 1)) n)
        W V).trans (Fin.snoc_last (α := fun k : Fin (j + 2) => Config (X.Grp k) n)
        W (Fin.cases q V)).symm
    · change Fin.snoc (α := fun k : Fin (j + 1) => Config (X.Grp (k.val + 1)) n)
        V W a.castSucc = Fin.snoc (α := fun k : Fin (j + 2) => Config (X.Grp k) n)
        (Fin.cases q V) W a.succ.castSucc
      have hf := Fin.snoc_castSucc
        (α := fun k : Fin (j + 2) => Config (X.Grp k) n) W
        (Fin.cases q V : X.LocHistory j n) a.succ
      exact (Fin.snoc_castSucc
        (α := fun k : Fin (j + 1) => Config (X.Grp (k.val + 1)) n) W V a).trans hf.symm

private theorem futureWeight_snoc {j : ℕ} (q : Config (X.Grp 0) n)
    (V : Future (n := n) X j) (W : Config (X.Grp (j + 1)) n) :
    futureWeight X g b (j + 1) q (Fin.snoc V W) =
      futureWeight X g b j q V * X.locTransition g b j
        ((Fin.cases q V : X.LocHistory j n) (Fin.last j)) W := by
  let F (h : X.LocHistory (j + 1) n) :=
    ∏ k : Fin (j + 1), X.locTransition g b k (h k.castSucc) (h k.succ)
  change F (Fin.cases q (Fin.snoc V W)) = _
  rw [cases_snoc X]
  unfold F
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rfl

private theorem futureWeight_measurable (A : ℕ → ℝ) (hn : 2 ≤ n) {j : ℕ}
    (hr : ∀ k < j, (g k).IsRegular A ∧ 0 < b k) (q : Config (X.Grp 0) n) :
    Measurable (futureWeight X g b j q) := by
  let F (k : Fin j) (h : X.LocHistory j n) :=
    X.locTransition g b k (h k.castSucc) (h k.succ)
  have hm (k : Fin j) : Continuous (F k) := by
    have ht := LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof
      A hn k (hr k k.isLt).1 (hr k k.isLt).2
    have he : Continuous (fun h : X.LocHistory j n => (h k.castSucc, h k.succ)) :=
      (continuous_apply k.castSucc).prodMk (continuous_apply k.succ)
    have hc := ht.comp he
    exact hc
  have hF : Continuous (fun h : X.LocHistory j n => ∏ k : Fin j, F k h) :=
    continuous_finsetProd _ fun k _ => hm k
  have hm := hF.measurable.comp (measurable_cases X j q)
  exact hm

private theorem futureWeight_nonneg (A : ℕ → ℝ) (hn : 2 ≤ n) {j : ℕ}
    (hr : ∀ k < j, (g k).IsRegular A ∧ 0 < b k) (q : Config (X.Grp 0) n)
    (V : Future (n := n) X j) : 0 ≤ futureWeight X g b j q V :=
  Finset.prod_nonneg fun k _ =>
    (LocHistoryProof.transition_pos X g b BlockKernel.proof A hn k (hr k k.isLt).1
      (hr k k.isLt).2 _ _).le

/-- Conditional integration over one more observation, for every supplied microscopic spin. -/
theorem lintegral_future_succ [IsProbabilityMeasure (sphUnif n)] (A : ℕ → ℝ) (hn : 2 ≤ n) (j : ℕ)
    (hr : ∀ k < j + 1, (g k).IsRegular A ∧ 0 < b k) (q : Config (X.Grp 0) n)
    (F : X.LocHistory (j + 1) n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ V, F (Fin.cases q V) ∂X.liftFutureLaw (J := j + 1) g b q) =
      ∫⁻ U, ∫⁻ W, F (Fin.snoc (Fin.cases q U) W) ∂forwardStep X g b j
        ((Fin.cases q U : X.LocHistory j n) (Fin.last j))
        ∂X.liftFutureLaw (J := j) g b q := by
  let : ∀ k, IsProbabilityMeasure (productUnif (X.Grp k) n) := fun _ => by
    unfold productUnif
    infer_instance
  let : IsMarkovKernel (forwardStep (n := n) X g b j) :=
    forwardStep_markov X g b A hn j (hr j (by omega))
  let M (q' : Future (n := n) X j) := (Fin.cases q q' : X.LocHistory j n)
  let hprev (k : ℕ) (hk : k < j) := hr k (by omega)
  let G (U : Future (n := n) X j) (W : Config (X.Grp (j + 1)) n) := F (Fin.snoc (M U) W)
  have hG : Measurable (Function.uncurry G) := hF.comp
    ((LocHistoryProof.measurable_snoc X).comp
      (((measurable_cases X j q).comp measurable_fst).prodMk measurable_snd))
  have hstep := LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof
    A hn j (hr j (by omega)).1 (hr j (by omega)).2
  have hm : Measurable (fun U : Future (n := n) X j => ∫⁻ W, G U W
      ∂forwardStep X g b j (M U (Fin.last j))) := by
    let κ : Kernel (Future (n := n) X j) (Config (X.Grp (j + 1)) n) :=
      (forwardStep X g b j).comap (fun U : Future (n := n) X j => M U (Fin.last j))
      ((measurable_pi_apply _).comp (measurable_cases X j q))
    have hκ (U : Future (n := n) X j) : κ U = forwardStep X g b j (M U (Fin.last j)) :=
      Kernel.comap_apply _ _ _
    let : IsMarkovKernel κ := ⟨fun U => by rw [hκ U]; infer_instance⟩
    simpa only [hκ] using hG.lintegral_kernel_prod_right (κ := κ)
  change ∫⁻ V, F (Fin.cases q V) ∂(Measure.pi _).withDensity
      (fun V => ENNReal.ofReal (futureWeight X g b (j + 1) q V)) =
    ∫⁻ U, (∫⁻ W, G U W ∂forwardStep X g b j (M U (Fin.last j)))
      ∂(Measure.pi _).withDensity (fun U => ENNReal.ofReal (futureWeight X g b j q U))
  have hweight := (futureWeight_measurable X g b A hn hr q).ennreal_ofReal
  have hweight' := (futureWeight_measurable X g b A hn hprev q).ennreal_ofReal
  have hF' : Measurable (fun V : Future (n := n) X (j + 1) =>
      F (Fin.cases q V)) := hF.comp (measurable_cases X (j + 1) q)
  rw [lintegral_withDensity_eq_lintegral_mul _ hweight hF',
    lintegral_withDensity_eq_lintegral_mul _ hweight' hm,
    LocHistoryProof.lintegral_pi_snoc _ _ (hweight.mul hF')]
  refine lintegral_congr fun U => ?_
  change (∫⁻ W : Config (X.Grp (j + 1)) n,
      ENNReal.ofReal (futureWeight X g b (j + 1) q (Fin.snoc U W)) *
        F (Fin.cases q (Fin.snoc U W)) ∂productUnif (X.Grp (j + 1)) n) = _
  simp_rw [futureWeight_snoc X g b, cases_snoc X,
    ENNReal.ofReal_mul (futureWeight_nonneg X g b A hn hprev q U), mul_assoc]
  change (∫⁻ W, ENNReal.ofReal (futureWeight X g b j q U) *
      (ENNReal.ofReal (X.locTransition g b j (M U (Fin.last j)) W) * G U W)
      ∂productUnif (X.Grp (j + 1)) n) = ENNReal.ofReal (futureWeight X g b j q U) *
      (∫⁻ W, G U W ∂forwardStep X g b j (M U (Fin.last j)))
  rw [forwardStep_apply X g b A hn j (hr j (by omega)),
    lintegral_withDensity_eq_lintegral_mul, ← lintegral_const_mul]
  · rfl
  · exact (((hstep.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal).mul
      (Measurable.of_uncurry_left hG))
  · exact (hstep.comp (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  · exact Measurable.of_uncurry_left hG

end SigmaModel.ResampleCoupled
