module

public import SigmaModel.Defs.Lift.History
public import SigmaModel.Proofs.Loc.History.Marginals
public import SigmaModel.Proofs.Loc.History.Bayes
public import SigmaModel.Proofs.Tools.History.Jensen

/-! The conditional forward law of a history given its microscopic spin configuration
(L2721–L2726, L3813). Use the forward kernel for Fubini and conditional Jensen with
`TorusChain.liftHat`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.Tools

private def splitFirst {J : ℕ} (C : Fin (J + 1) → Type) [∀ k, MeasurableSpace (C k)] :
    (∀ k, C k) ≃ᵐ (C 0 × (∀ k : Fin J, C k.succ)) where
  toFun q := (q 0, fun k => q k.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv q := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext k
      exact Fin.cases_succ (zero := p.1) (succ := p.2) k
  measurable_toFun := (measurable_pi_apply _).prodMk
    (Measurable.of_eval fun k => measurable_pi_apply k.succ)
  measurable_invFun := by
    refine Measurable.of_eval fun k => Fin.cases ?_ (fun i => ?_) k
    · exact measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd

private theorem lintegral_pi_cases {J : ℕ} {C : Fin (J + 1) → Type}
    [∀ k, MeasurableSpace (C k)] (ρ : ∀ k, Measure (C k)) [∀ k, SigmaFinite (ρ k)]
    (F : (∀ k, C k) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ q, F q ∂Measure.pi ρ =
      ∫⁻ q, ∫⁻ V, F (Fin.cases q V) ∂Measure.pi (fun k : Fin J => ρ k.succ) ∂ρ 0 := by
  let E := splitFirst C
  have hE : MeasurePreserving E (Measure.pi ρ)
      ((ρ 0).prod (Measure.pi fun k : Fin J => ρ k.succ)) := by
    apply MeasurePreserving.symm E.symm
    refine ⟨E.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    have hset : E.symm ⁻¹' Set.pi Set.univ s =
        s 0 ×ˢ (Set.pi Set.univ fun k : Fin J => s k.succ) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
      change (∀ k, Fin.cases p.1 p.2 k ∈ s k) ↔ _
      constructor
      · intro hp
        exact ⟨by simpa using hp 0, fun k => by simpa using hp k.succ⟩
      · rintro ⟨hp, hv⟩ k
        refine Fin.cases ?_ (fun j => ?_) k
        · simpa using hp
        · simpa using hv j
    rw [E.symm.map_apply, hset, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]
  rw [← (hE.symm E).lintegral_comp hF]
  exact lintegral_prod _ (hF.comp E.symm.measurable).aemeasurable

variable {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)

private theorem continuous_cases :
    Continuous (fun z : Config (X.Grp 0) n × (∀ j : Fin J, Config (X.Grp (j.val + 1)) n) =>
      (Fin.cases z.1 z.2 : X.LocHistory J n)) := by
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact continuous_fst
  · exact (continuous_apply k).comp continuous_snd

private noncomputable def futureWeight (q : Config (X.Grp 0) n)
    (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) : ℝ :=
  let h : X.LocHistory J n := Fin.cases q V
  ∏ j : Fin J, X.locTransition g b j (h j.castSucc) (h j.succ)

private theorem transitionProduct_continuous (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) :
    Continuous (fun h : X.LocHistory J n =>
      ∏ k : Fin J, X.locTransition g b k (h k.castSucc) (h k.succ)) := by
  have hstep (k : Fin J) : Continuous (fun h : X.LocHistory J n =>
      X.locTransition g b k (h k.castSucc) (h k.succ)) := by
    have ht := LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof
      A hn k (hr k k.isLt).1 (hr k k.isLt).2
    have he : Continuous (fun h : X.LocHistory J n => (h k.castSucc, h k.succ)) :=
      (continuous_apply k.castSucc).prodMk (continuous_apply k.succ)
    have hc := ht.comp he
    exact hc
  exact continuous_finsetProd _ fun k _ => hstep k

private theorem futureWeight_continuous (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) :
    Continuous (Function.uncurry (futureWeight (n := n) (J := J) X g b)) :=
  (transitionProduct_continuous X g b A hn hr).comp (continuous_cases X)

private theorem futureWeight_pos (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k)
    (q : Config (X.Grp 0) n) (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) :
    0 < futureWeight X g b q V :=
  Finset.prod_pos fun k _ =>
    LocHistoryProof.transition_pos X g b BlockKernel.proof A hn k (hr k k.isLt).1
      (hr k k.isLt).2 _ _

private theorem cases_snoc (q : Config (X.Grp 0) n)
    (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n)
    (W : Config (X.Grp (J + 1)) n) :
    (Fin.cases q (Fin.snoc (α := fun j : Fin (J + 1) => Config (X.Grp (j.val + 1)) n)
        V W) : X.LocHistory (J + 1) n) = Fin.snoc (Fin.cases q V) W := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · exact (Fin.snoc_castSucc (α := fun k : Fin (J + 2) => Config (X.Grp k) n)
      W (Fin.cases q V) 0).symm
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (Fin.snoc_last (α := fun j : Fin (J + 1) => Config (X.Grp (j.val + 1)) n)
        W V).trans (Fin.snoc_last (α := fun k : Fin (J + 2) => Config (X.Grp k) n)
          W (Fin.cases q V)).symm
    · change Fin.snoc (α := fun j : Fin (J + 1) => Config (X.Grp (j.val + 1)) n)
        V W i.castSucc =
          Fin.snoc (α := fun j : Fin (J + 2) => Config (X.Grp j) n)
            (Fin.cases q V) W i.succ.castSucc
      have hf := Fin.snoc_castSucc
        (α := fun k : Fin (J + 2) => Config (X.Grp k) n)
          W (Fin.cases q V : X.LocHistory J n) i.succ
      exact (Fin.snoc_castSucc
        (α := fun j : Fin (J + 1) => Config (X.Grp (j.val + 1)) n) W V i).trans hf.symm

private theorem futureWeight_snoc (q : Config (X.Grp 0) n)
    (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n)
    (W : Config (X.Grp (J + 1)) n) :
    futureWeight X g b q (Fin.snoc V W) =
      futureWeight X g b q V *
        X.locTransition g b J ((Fin.cases q V : X.LocHistory J n) (Fin.last J)) W := by
  let F (h : X.LocHistory (J + 1) n) :=
    ∏ j : Fin (J + 1), X.locTransition g b j (h j.castSucc) (h j.succ)
  change F (Fin.cases q (Fin.snoc V W)) = _
  rw [cases_snoc X q V W]
  unfold F
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]
  rfl

/-- For each fixed microscopic configuration the forward history law has mass one. -/
theorem liftFutureLaw_probability (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (q : Config (X.Grp 0) n) :
    IsProbabilityMeasure (X.liftFutureLaw (J := J) g b q) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : ∀ k, IsProbabilityMeasure (productUnif (X.Grp k) n) := fun _ => by
    unfold productUnif
    infer_instance
  induction J with
  | zero =>
    constructor
    unfold TorusChain.liftFutureLaw
    simp
  | succ J ih =>
    have hprev := ih (fun k hk => hr k (by omega))
    constructor
    change ((Measure.pi fun j : Fin (J + 1) => productUnif (X.Grp (j.val + 1)) n).withDensity
      (fun V => ENNReal.ofReal (futureWeight X g b q V))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hm : Measurable (fun V : ∀ j : Fin (J + 1), Config (X.Grp (j.val + 1)) n =>
        ENNReal.ofReal (futureWeight X g b q V)) :=
      ((futureWeight_continuous (n := n) X g b A hn hr).comp
        (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
    rw [LocHistoryProof.lintegral_pi_snoc _ _ hm]
    have he (V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n) :
        ∫⁻ W, ENNReal.ofReal (futureWeight X g b q (Fin.snoc V W))
          ∂productUnif (X.Grp (J + 1)) n = ENNReal.ofReal (futureWeight X g b q V) := by
      simp_rw [futureWeight_snoc X g b q V,
        ENNReal.ofReal_mul (futureWeight_pos X g b A hn (fun k hk => hr k (by omega)) q V).le]
      let P : Config (X.Grp J) n := (Fin.cases q V : X.LocHistory J n) (Fin.last J)
      change ∫⁻ W, ENNReal.ofReal (futureWeight X g b q V) *
        ENNReal.ofReal (X.locTransition g b J P W)
        ∂productUnif (X.Grp (J + 1)) n = _
      have hP : Measurable (fun W => ENNReal.ofReal (X.locTransition g b J P W)) :=
        ((LocHistoryProof.transition_continuous (n := n) X g b BlockKernel.proof
          A hn J (hr J (by omega)).1 (hr J (by omega)).2).comp
          (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
      rw [lintegral_const_mul _ hP,
        LocHistoryProof.transition_lintegral X g b BlockKernel.proof A hn J
          (hr J (by omega)).1 (hr J (by omega)).2, mul_one]
    change (∫⁻ V : ∀ j : Fin J, Config (X.Grp (j.val + 1)) n,
      ∫⁻ W, ENNReal.ofReal (futureWeight X g b q (Fin.snoc V W))
        ∂productUnif (X.Grp (J + 1)) n
      ∂Measure.pi (fun j : Fin J => productUnif (X.Grp (j.val + 1)) n)) = 1
    rw [lintegral_congr he]
    have hp := hprev.measure_univ
    unfold TorusChain.liftFutureLaw at hp
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hp
    exact hp

/-- The forward conditional law is a measurable Markov kernel and disintegrates the history. -/
theorem liftFutureLaw_kernel (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) :
    ∃ κ : Kernel (Config (X.Grp 0) n) (∀ j : Fin J, Config (X.Grp (j.val + 1)) n),
      IsMarkovKernel κ ∧ (∀ q, κ q = X.liftFutureLaw g b q) ∧
      ((X.locMarginal g b β 0) ⊗ₘ κ).map (fun z => Fin.cases z.1 z.2) =
        X.locHistoryLaw (n := n) g b β J := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let : ∀ k, IsProbabilityMeasure (productUnif (X.Grp k) n) := fun _ => by
    unfold productUnif
    infer_instance
  let T := ∀ j : Fin J, Config (X.Grp (j.val + 1)) n
  let ρ := Measure.pi fun j : Fin J => productUnif (X.Grp (j.val + 1)) n
  let d (q : Config (X.Grp 0) n) (V : T) := ENNReal.ofReal (futureWeight X g b q V)
  have hd : Measurable (Function.uncurry d) :=
    (futureWeight_continuous (n := n) X g b A hn hr).measurable.ennreal_ofReal
  let κ := (Kernel.const (Config (X.Grp 0) n) ρ).withDensity d
  have hκ (q : Config (X.Grp 0) n) : κ q = X.liftFutureLaw g b q := by
    rw [Kernel.withDensity_apply _ hd, Kernel.const_apply]
    rfl
  let : IsMarkovKernel κ := ⟨fun q => by
    rw [hκ q]
    exact liftFutureLaw_probability X g b A hn hr q⟩
  refine ⟨κ, inferInstance, hκ, ?_⟩
  let μ := X.locMarginal (n := n) g b β 0
  obtain ⟨h0, h0pos, h0mass⟩ := LocHistoryProof.density_zero (n := n) X g b β (by omega)
  let : IsProbabilityMeasure μ := ⟨by
    unfold μ TorusChain.locMarginal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact h0mass⟩
  let assemble (z : Config (X.Grp 0) n × T) : X.LocHistory J n := Fin.cases z.1 z.2
  have hassemble : Measurable assemble := (continuous_cases X).measurable
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  change (∫⁻ h, F h ∂(μ ⊗ₘ κ).map assemble) = _
  rw [lintegral_map hF hassemble]
  have hFcomp : Measurable (fun z => F (assemble z)) := hF.comp hassemble
  rw [Measure.lintegral_compProd (μ := μ) (κ := κ) hFcomp]
  let w (q : Config (X.Grp 0) n) := ENNReal.ofReal (X.locDensity g b β 0 q)
  have hw : Measurable w := h0.measurable.ennreal_ofReal
  have hW : Measurable (fun h : X.LocHistory J n =>
      ENNReal.ofReal (X.locDensity g b β 0 (h 0) *
        ∏ j : Fin J, X.locTransition g b j (h j.castSucc) (h j.succ))) :=
    ((h0.comp (continuous_apply 0)).mul (transitionProduct_continuous X g b A hn hr)
      ).measurable.ennreal_ofReal
  change _ = ∫⁻ h, F h ∂(Measure.pi fun k : Fin (J + 1) =>
    productUnif (X.Grp k) n).withDensity (fun h => ENNReal.ofReal
      (X.locDensity g b β 0 (h 0) *
        ∏ j : Fin J, X.locTransition g b j (h j.castSucc) (h j.succ)))
  rw [lintegral_withDensity_eq_lintegral_mul _ hW hF]
  rw [lintegral_pi_cases _ _ (hW.mul hF)]
  have hm : Measurable (fun q => ∫⁻ V, F (assemble (q, V)) ∂κ q) :=
    (hF.comp hassemble).lintegral_kernel_prod_right'
  change (∫⁻ q, (∫⁻ V, F (assemble (q, V)) ∂κ q)
      ∂(productUnif (X.Grp 0) n).withDensity w) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hm]
  refine lintegral_congr fun q => ?_
  have hFq : Measurable (fun V => F (assemble (q, V))) :=
    (hF.comp hassemble).comp (measurable_const.prodMk measurable_id)
  have hdq : Measurable (d q) := Measurable.of_uncurry_left hd
  change w q * (∫⁻ V, F (assemble (q, V)) ∂κ q) =
    ∫⁻ V : T, ENNReal.ofReal (X.locDensity g b β 0 q * futureWeight X g b q V) *
      F (assemble (q, V)) ∂ρ
  rw [hκ q]
  change w q * (∫⁻ V, F (assemble (q, V)) ∂ρ.withDensity (d q)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hdq hFq,
    ← lintegral_const_mul _ (hdq.mul hFq)]
  refine lintegral_congr fun V => ?_
  change w q * (d q V * F (assemble (q, V))) =
    ENNReal.ofReal (X.locDensity g b β 0 q * futureWeight X g b q V) * F (assemble (q, V))
  rw [ENNReal.ofReal_mul (h0pos q).le, mul_assoc]

/-- The forward mean is integrable and has the defining conditional set-integral identity. -/
theorem liftHat_integrable (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (f : X.LocHistory J n → ℝ)
    (hf : Integrable f (X.locHistoryLaw g b β J)) :
    (∀ᵐ q ∂X.locMarginal g b β 0,
      Integrable (fun V => f (Fin.cases q V)) (X.liftFutureLaw g b q)) ∧
      Integrable (X.liftHat g b f) (X.locMarginal g b β 0) ∧
      ∀ S : Set (Config (X.Grp 0) n), MeasurableSet S →
        (∫ q in S, X.liftHat g b f q ∂X.locMarginal g b β 0) =
          ∫ h in (fun h => h 0) ⁻¹' S, f h ∂X.locHistoryLaw g b β J := by
  obtain ⟨κ, hκ, eκ, hmap⟩ := liftFutureLaw_kernel (n := n) (J := J) X g b A hn β hr
  let μ := X.locMarginal (n := n) g b β 0
  let E := splitFirst (fun k : Fin (J + 1) => Config (X.Grp k) n)
  let : IsMarkovKernel κ := hκ
  let : IsProbabilityMeasure μ := ⟨by
    unfold μ TorusChain.locMarginal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (LocHistoryProof.density_zero (n := n) X g b β (by omega)).2.2⟩
  have hpres : MeasurePreserving E.symm (μ ⊗ₘ κ) (X.locHistoryLaw g b β J) :=
    ⟨E.symm.measurable, hmap⟩
  let F (z : Config (X.Grp 0) n × (∀ j : Fin J, Config (X.Grp (j.val + 1)) n)) :=
    f (Fin.cases z.1 z.2)
  let H (q : Config (X.Grp 0) n) := ∫ V, F (q, V) ∂κ q
  have hf' : Integrable F (μ ⊗ₘ κ) :=
    (hpres.integrable_comp_emb E.symm.measurableEmbedding).2 hf
  obtain ⟨h1, h2⟩ := compProd_integrable_mean μ κ F hf'
  have eqmean : H = X.liftHat g b f := by
    funext q
    unfold H
    rw [eκ q]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with q hq
    rw [← eκ q]
    exact hq
  · rw [← eqmean]
    exact h2
  · intro S hS
    rw [← eqmean]
    change (∫ q in S, H q ∂μ) = _
    rw [show (∫ q in S, H q ∂μ) = ∫ z in Prod.fst ⁻¹' S, F z ∂(μ ⊗ₘ κ) from
      compProd_setIntegral_fst μ κ F hf' S hS]
    have hS' : MeasurableSet ((fun h : X.LocHistory J n => h 0) ⁻¹' S) :=
      measurable_pi_apply 0 hS
    rw [← integral_indicator (measurable_fst hS), ← integral_indicator hS']
    exact hpres.integral_comp E.symm.measurableEmbedding
      (((fun h : X.LocHistory J n => h 0) ⁻¹' S).indicator f)

/-- Conditional Jensen for the literal forward mean given the microscopic level. -/
theorem liftHat_memLp (A : ℕ → ℝ) (hn : 2 ≤ n) (β : ℝ)
    (hr : ∀ k < J, (g k).IsRegular A ∧ 0 < b k) (p : ℝ) (hp : 1 ≤ p)
    (f : X.LocHistory J n → ℝ) (hf : MemLp f (ENNReal.ofReal p) (X.locHistoryLaw g b β J)) :
    MemLp (X.liftHat g b f) (ENNReal.ofReal p) (X.locMarginal g b β 0) ∧
      eLpNorm (X.liftHat g b f) (ENNReal.ofReal p) (X.locMarginal g b β 0) ≤
        eLpNorm f (ENNReal.ofReal p) (X.locHistoryLaw g b β J) := by
  obtain ⟨κ, hκ, eκ, hmap⟩ := liftFutureLaw_kernel (n := n) (J := J) X g b A hn β hr
  let μ := X.locMarginal (n := n) g b β 0
  let E := splitFirst (fun k : Fin (J + 1) => Config (X.Grp k) n)
  let : IsMarkovKernel κ := hκ
  let : IsProbabilityMeasure μ := ⟨by
    unfold μ TorusChain.locMarginal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (LocHistoryProof.density_zero (n := n) X g b β (by omega)).2.2⟩
  have hm : (μ ⊗ₘ κ).map E.symm = X.locHistoryLaw g b β J := hmap
  have hfm : AEStronglyMeasurable f ((μ ⊗ₘ κ).map E.symm) := by
    rw [hm]
    exact hf.aestronglyMeasurable
  have hfmLp : MemLp f (ENNReal.ofReal p) ((μ ⊗ₘ κ).map E.symm) := by
    rw [hm]
    exact hf
  let F (z : Config (X.Grp 0) n × (∀ j : Fin J, Config (X.Grp (j.val + 1)) n)) :=
    f (Fin.cases z.1 z.2)
  let H (q : Config (X.Grp 0) n) := ∫ V, F (q, V) ∂κ q
  have hf' : MemLp F (ENNReal.ofReal p) (μ ⊗ₘ κ) :=
    (memLp_map_measure_iff hfm E.symm.measurable.aemeasurable).mp hfmLp
  have eNorm := eLpNorm_map_measure (p := ENNReal.ofReal p) hfm
    E.symm.measurable.aemeasurable
  rw [hm] at eNorm
  obtain ⟨_, h1, h2⟩ := compProd_jensen μ κ p hp F hf'
  have eqmean : H = X.liftHat g b f := by
    funext q
    unfold H
    rw [eκ q]
    rfl
  rw [← eqmean]
  exact ⟨h1, h2.trans_eq eNorm.symm⟩

end SigmaModel.Tools





