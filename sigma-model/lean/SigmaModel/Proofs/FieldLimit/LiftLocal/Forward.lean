module

public import SigmaModel.Proofs.Tools.History.Forward
public import SigmaModel.Proofs.Lift.ResampleInitial.Pair
public import SigmaModel.Proofs.Lift.ResampleInitial.Geometry
public import SigmaModel.Proofs.Cost.LabelOne.Averages

/-! FieldLiftLocal, L8014–L8018: the neighboring observed spin's forward mean. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.FieldLiftLocalAux

/-- Vector-valued forward averaging, with the same law as the scalar lift hat. -/
@[expose] noncomputable def forwardMean {X : TorusChain} {n J : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (f : X.LocHistory J n → E) (q : Config (X.Grp 0) n) : E :=
  ∫ V, f (Fin.cases q V) ∂X.liftFutureLaw g b q

/-- Conditional Jensen on the forward law for a vector test of the history. -/
theorem forwardMean_memLp {X : TorusChain} {n J : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (β : ℝ) (hn : 2 ≤ n)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    {p : ℝ} (hp : 1 ≤ p) (f : X.LocHistory J n → E)
    (hf : MemLp f (ENNReal.ofReal p) (X.locHistoryLaw g b β J)) :
    MemLp (forwardMean g b f) (ENNReal.ofReal p) (X.locMarginal g b β 0) ∧
      eLpNorm (forwardMean g b f) (ENNReal.ofReal p) (X.locMarginal g b β 0) ≤
        eLpNorm f (ENNReal.ofReal p) (X.locHistoryLaw g b β J) := by
  obtain ⟨κ, hκ, eκ, hmap⟩ := Tools.liftFutureLaw_kernel (n := n) (J := J) X g b Ag hn β hr
  let μ := X.locMarginal (n := n) g b β 0
  let : IsMarkovKernel κ := hκ
  let : IsProbabilityMeasure μ := ⟨by
    unfold μ TorusChain.locMarginal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (LocHistoryProof.density_zero (n := n) X g b β (by omega)).2.2⟩
  let assemble (z : Config (X.Grp 0) n × (∀ j : Fin J, Config (X.Grp (j.val+1)) n)) :=
    (Fin.cases z.1 z.2 : X.LocHistory J n)
  have ha : Measurable assemble := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · change Measurable (fun z : Config (X.Grp 0) n ×
        (∀ j : Fin J, Config (X.Grp (j.val+1)) n) => z.2 j)
      exact (measurable_pi_apply j).comp measurable_snd
  have hf' : MemLp f (ENNReal.ofReal p) ((μ ⊗ₘ κ).map assemble) := hmap.symm ▸ hf
  have hm := hf'.comp_of_map ha.aemeasurable
  have hnorm := eLpNorm_map_measure (p := ENNReal.ofReal p) hf'.aestronglyMeasurable
    ha.aemeasurable
  rw [hmap] at hnorm
  obtain ⟨_,hh,hb⟩ := Tools.compProd_jensen μ κ p hp (f ∘ assemble) hm
  have he : (fun q => ∫ V, (f ∘ assemble) (q,V) ∂κ q) = forwardMean g b f := by
    funext q
    rw [eκ q]
    rfl
  rw [he] at hh hb
  exact ⟨hh,hb.trans_eq hnorm.symm⟩

/-- Averaging a bounded continuous vector read produces a measurable function
whose norm has the same pointwise bound. -/
theorem forwardMean_bounded {X : TorusChain} {n J : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (β : ℝ) (hn : 2 ≤ n)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (f : X.LocHistory J n → E) (hf : Measurable f)
    (C : ℝ) (hC : ∀ h, ‖f h‖ ≤ C) :
    Measurable (forwardMean g b f) ∧ ∀ q, ‖forwardMean g b f q‖ ≤ C := by
  obtain ⟨κ,hκ,eκ,_⟩ := Tools.liftFutureLaw_kernel (n := n) (J := J) X g b Ag hn β hr
  have ha : Measurable (fun z : Config (X.Grp 0) n ×
      (∀ j : Fin J, Config (X.Grp (j.val+1)) n) => (Fin.cases z.1 z.2 : X.LocHistory J n)) := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · change Measurable (fun z : Config (X.Grp 0) n ×
        (∀ j : Fin J, Config (X.Grp (j.val+1)) n) => z.2 j)
      exact (measurable_pi_apply j).comp measurable_snd
  let F (z : Config (X.Grp 0) n × (∀ j : Fin J, Config (X.Grp (j.val+1)) n)) :=
    f (Fin.cases z.1 z.2)
  have hF : Measurable F := hf.comp ha
  have he : (fun q => ∫ V, F (q,V) ∂κ q) = forwardMean g b f := by
    funext q
    rw [eκ q]
    rfl
  refine ⟨he ▸ (hF.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable, ?_⟩
  intro q
  let : IsProbabilityMeasure (X.liftFutureLaw (J := J) g b q) :=
    Tools.liftFutureLaw_probability X g b Ag hn hr q
  have h := norm_integral_le_of_norm_le_const
    (μ := X.liftFutureLaw (J := J) g b q) (ae_of_all _ fun V => hC (Fin.cases q V))
  simpa [forwardMean] using h

/-- Conditional averaging contracts the difference from a bounded microscopic test. -/
theorem forwardMean_gap {X : TorusChain} {n J : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (β : ℝ) (hn : 2 ≤ n)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    {p : ℝ} (hp : 1 ≤ p) (f : X.LocHistory J n → E) (hf : Measurable f)
    (C : ℝ) (hC : ∀ h, ‖f h‖ ≤ C) (v : Config (X.Grp 0) n → E)
    (hm : MemLp (fun h => f h-v (h 0)) (ENNReal.ofReal p) (X.locHistoryLaw g b β J)) :
    eLpNorm (fun q => forwardMean g b f q-v q) (ENNReal.ofReal p)
      (X.locMarginal g b β 0) ≤
      eLpNorm (fun h => f h-v (h 0)) (ENNReal.ofReal p) (X.locHistoryLaw g b β J) := by
  have h := (forwardMean_memLp g b Ag β hn hr hp _ hm).2
  have he : forwardMean g b (fun h => f h-v (h 0)) =
      fun q => forwardMean g b f q - v q := by
    funext q
    let ν := X.liftFutureLaw (J := J) g b q
    let : IsProbabilityMeasure ν := Tools.liftFutureLaw_probability X g b Ag hn hr q
    have hf' : Measurable (fun V => f (Fin.cases q V)) := by
      apply hf.comp
      apply Measurable.of_eval
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · exact measurable_const
      · exact measurable_pi_apply i
    have hI : Integrable (fun V => f (Fin.cases q V)) ν :=
      Integrable.of_bound hf'.aestronglyMeasurable C (.of_forall fun V => hC (Fin.cases q V))
    unfold forwardMean
    change (∫ V, f (Fin.cases q V) - v q ∂ν) = _
    rw [integral_sub hI (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [he] at h
  exact h

/-- A vector conditional mean over a microscopic box. -/
@[expose] noncomputable def exteriorMean {R n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (β : ℝ) (Z : Finset (Site R R))
    (V : Config (Site R R) n → E) (q : Config (Site R R) n) : E :=
  ∫ r, V (glue Z r q) ∂condLaw β Z q

/-- Conditionalizing a bounded measurable vector on a cell gives an exterior
measurable vector with the same pointwise bound. -/
theorem exteriorMean_bounded {R n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hn : 0 < n) (β : ℝ) (Z : Finset (Site R R))
    (V : Config (Site R R) n → E) (hV : Measurable V) (C : ℝ) (hC : ∀ q, ‖V q‖ ≤ C) :
    Measurable (exteriorMean β Z V) ∧
      (∀ q q', Set.EqOn q q' (Z : Set (Site R R))ᶜ →
        exteriorMean β Z V q = exteriorMean β Z V q') ∧
      ∀ q, ‖exteriorMean β Z V q‖ ≤ C := by
  obtain ⟨κ, hκ, hk⟩ := Bg.CondUpdateKernel.proof n R R hn β Z
  have he q : exteriorMean β Z V q = ∫ r, V r ∂κ q := by
    rw [hk, Bg.condUpdate, integral_map (continuous_glue Z q).measurable.aemeasurable
      hV.aestronglyMeasurable]
    rfl
  refine ⟨by rw [funext he]; exact (hV.stronglyMeasurable.integral_kernel (κ := κ)).measurable,
    ?_, ?_⟩
  · intro q q' hq
    unfold exteriorMean
    rw [Bg.CondLawLocality.proof n R R β Z q q' (fun x hx => hq hx.1)]
    congr 1
    funext r
    congr 1
    funext x
    by_cases hx : x ∈ Z
    · simp [glue,hx]
    · simp [glue,hx,hq hx]
  · intro q
    let : IsProbabilityMeasure (condLaw β Z q) := isProbabilityMeasure_condLaw hn β Z q
    have h := norm_integral_le_of_norm_le_const
      (μ := condLaw β Z q) (ae_of_all _ fun r => hC (glue Z r q))
    simpa [exteriorMean] using h

/-- The common-value coupling of two conditional histories fixes the forward
average under exterior resampling. -/
theorem liftHat_exterior_eq_of_pair {T W : ℕ → ℕ} [∀ i, NeZero (T i)] [∀ i, NeZero (W i)] {n J : ℕ}
    (g : ℕ → StepGrid) (b Ag : ℕ → ℝ) (β : ℝ) (hn : 2 ≤ n)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (D : Finset ((rectChain T W).Grp 0))
    (ν : Measure ((rectChain T W).LocHistory J n × (rectChain T W).LocHistory J n))
    (hν : LiftResamplePair (rectChain T W) g b β ν
      (fun f => liftExteriorAvg β D ((rectChain T W).liftHat g b f)))
    (f : (rectChain T W).LocHistory J n → ℝ)
    (hf : Integrable f ((rectChain T W).locHistoryLaw g b β J))
    (he : ∀ᵐ v ∂ν, f v.1 = f v.2) :
    (rectChain T W).liftHat g b f =ᵐ[(rectChain T W).locMarginal g b β 0]
      liftExteriorAvg β D ((rectChain T W).liftHat g b f) := by
  classical
  obtain ⟨_, h1, hs⟩ := Tools.liftHat_integrable (rectChain T W) g b Ag hn β hr f hf
  obtain ⟨h2,hs'⟩ := hν.2.2 f hf
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ h1 h2
  intro S hS _
  rw [hs S hS, ← hs' S hS]
  have hS' : MeasurableSet ((fun h : (rectChain T W).LocHistory J n => h 0) ⁻¹' S) :=
    (measurable_pi_apply 0) hS
  have hpres : MeasurePreserving
      (@Prod.fst ((rectChain T W).LocHistory J n) ((rectChain T W).LocHistory J n))
      ν ((rectChain T W).locHistoryLaw g b β J) := ⟨measurable_fst,hν.1⟩
  have hS'' : MeasurableSet ((fun v : (rectChain T W).LocHistory J n ×
      (rectChain T W).LocHistory J n => v.1 0) ⁻¹' S) :=
    ((measurable_pi_apply 0).comp measurable_fst) hS
  rw [← integral_indicator hS', ← hpres.map_eq,
    integral_map measurable_fst.aemeasurable (hpres.map_eq.symm ▸
      (hf.indicator hS').aestronglyMeasurable)]
  rw [← integral_indicator hS'']
  apply integral_congr_ae
  filter_upwards [he] with v hv
  change ((fun h : (rectChain T W).LocHistory J n => h 0) ⁻¹' S).indicator f v.1 =
    ((fun v : (rectChain T W).LocHistory J n × (rectChain T W).LocHistory J n =>
      v.1 0) ⁻¹' S).indicator (fun v => f v.2) v
  change (if v.1 0 ∈ S then f v.1 else 0) = if v.1 0 ∈ S then f v.2 else 0
  rw [hv]

end SigmaModel.FieldLiftLocalAux
