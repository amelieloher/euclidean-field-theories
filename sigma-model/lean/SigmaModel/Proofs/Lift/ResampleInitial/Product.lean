module

public import SigmaModel.Proofs.Loc.History.Transition
public import SigmaModel.Proofs.Obs.Law.BlockKernel
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.CompMap
public import Mathlib.Probability.Kernel.WithDensity

/-! Product observation resampling, L3826. Coordinatewise copying on a fixed set
of unchanged blocks has the prescribed two marginal laws. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.LiftInitial

/-- Splice two independently sampled product configurations on a set of sites. -/
noncomputable def splice {ι V : Type*} (S : Finset ι) (z : (ι → V) × (ι → V)) :
    ι → V :=
  open Classical in fun i => if i ∈ S then z.1 i else z.2 i

theorem measurable_splice {ι V : Type*} [MeasurableSpace V] (S : Finset ι) :
    Measurable (splice (V := V) S) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases hi : i ∈ S
  · simpa only [splice, hi, ite_true, Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : (ι → V) × (ι → V) → _))
  · simpa only [splice, hi, ite_false, Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : (ι → V) × (ι → V) → _))

/-- The product law is preserved by splicing when the copied coordinates have
the same prescribed law. -/
theorem splice_map {ι V : Type*} [Fintype ι] [MeasurableSpace V]
    (S : Finset ι) (μ ν : ι → Measure V)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i ∈ S, μ i = ν i) :
    ((Measure.pi μ).prod (Measure.pi ν)).map (splice S) = Measure.pi ν := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_splice S) (MeasurableSet.univ_pi hs)]
  have he : splice (V := V) S ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => if i ∈ S then s i else Set.univ) ×ˢ
      Set.pi Set.univ (fun i => if i ∈ S then Set.univ else s i) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro hz
      constructor <;> intro i
      · by_cases hi : i ∈ S
        · simpa [splice, hi] using hz i
        · simp [hi]
      · by_cases hi : i ∈ S
        · simp [hi]
        · simpa [splice, hi] using hz i
    · rintro ⟨h₁, h₂⟩ i
      by_cases hi : i ∈ S
      · simpa [splice, hi] using h₁ i
      · simpa [splice, hi] using h₂ i
  rw [he, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi, h]

/-- Product densities of positive continuous probability factors. -/
theorem product_density {ι V : Type*} [Fintype ι] [MeasurableSpace V]
    (ρ : Measure V) [IsProbabilityMeasure ρ] (f : ι → V → ℝ)
    (hp : ∀ i v, 0 ≤ f i v)
    (hI : ∀ i, Integrable (f i) ρ) (hM : ∀ i, ∫ v, f i v ∂ρ = 1) :
    (Measure.pi fun i => ρ.withDensity (fun v => ENNReal.ofReal (f i v))) =
      (Measure.pi fun _ : ι => ρ).withDensity
        (fun z => ENNReal.ofReal (∏ i, f i (z i))) := by
  classical
  have (i : ι) : IsProbabilityMeasure
      (ρ.withDensity fun v => ENNReal.ofReal (f i v)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hI i) (ae_of_all _ (hp i)), hM, ENNReal.ofReal_one]⟩
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    Measure.restrict_pi_pi]
  have (i : ι) : IsFiniteMeasure (ρ.restrict (s i)) := inferInstance
  have hInt : Integrable (fun z : ι → V => ∏ i, f i (z i))
      (Measure.pi fun i => ρ.restrict (s i)) :=
    Integrable.fintype_prod (fun i => (hI i).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => hp i (z i)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hp i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i),
    ← ofReal_integral_eq_lintegral_ofReal (hI i).restrict (ae_of_all _ (hp i))]

variable {n : ℕ} (X : TorusChain) (g : ℕ → StepGrid) (b : ℕ → ℝ)
    (A : ℕ → ℝ) (hn : 2 ≤ n) (i : ℕ)
    (hg : (g i).IsRegular A) (hb : 0 < b i)

noncomputable def blockDensity (q : Config (X.Grp i) n) (Y : X.Grp (i + 1))
    (v : Sph n) : ℝ :=
  (g i).blockKernel (b i)
    (fun k => (q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) v

include A hn hg hb in
theorem blockDensity_continuous (q : Config (X.Grp i) n) (Y : X.Grp (i + 1)) :
    Continuous (blockDensity X g b i q Y) := by
  have h := (BlockKernel.proof n (g i) A (b i) hn hg hb).1.continuous
  let u : (g i).block → Amb n :=
    fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k)
  have hc : Continuous (fun v : Sph n => (u, (v : Amb n))) :=
    continuous_const.prodMk continuous_subtype_val
  exact (h.comp hc).congr fun v => by
    simp only [Function.comp_apply]
    change (g i).blockKernel (b i) (fun k => if hk : k ∈ (g i).block then u ⟨k,hk⟩
      else 0) v = blockDensity X g b i q Y v
    unfold blockDensity
    have he : (g i).mean (fun k => if hk : k ∈ (g i).block then u ⟨k, hk⟩ else 0) =
        (g i).mean (fun k => (q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) := by
      exact Finset.sum_congr rfl (fun k hk => by simp [u, hk])
    let out (w : Amb n) : ℝ := Real.exp (-b i * ‖(v : Amb n) - w‖ ^ 2 / 2) /
      ∫ v' : Sph n, Real.exp (-b i * ‖(v' : Amb n) - w‖ ^ 2 / 2) ∂sphUnif n
    let r : Lattice → Amb n := fun k => if hk : k ∈ (g i).block then u ⟨k,hk⟩ else 0
    let s : Lattice → Amb n := fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k)
    change selector ‖(g i).mean r‖ * out (‖(g i).mean r‖⁻¹ • (g i).mean r) +
        (1 - selector ‖(g i).mean r‖) * (∑ k ∈ (g i).block, (g i).weight k * out (r k)) =
      selector ‖(g i).mean s‖ * out (‖(g i).mean s‖⁻¹ • (g i).mean s) +
        (1 - selector ‖(g i).mean s‖) * (∑ k ∈ (g i).block, (g i).weight k * out (s k))
    change (g i).mean r = (g i).mean s at he
    have hs : (∑ k ∈ (g i).block, (g i).weight k * out (r k)) =
        ∑ k ∈ (g i).block, (g i).weight k * out (s k) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [r, s, u, hk]
    rw [he, hs]

include A hn hg hb in
theorem blockDensity_probability (q : Config (X.Grp i) n) (Y : X.Grp (i + 1)) :
    IsProbabilityMeasure ((sphUnif n).withDensity
      (fun v => ENNReal.ofReal (blockDensity X g b i q Y v))) := by
  let := isProbabilityMeasure_sphUnif (show 0 < n by omega)
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have h := (BlockKernel.proof n (g i) A (b i) hn hg hb).2
    (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k))
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      ((blockDensity_continuous X g b A hn i hg hb q Y).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun v => (h.1 v).le)]
  simpa only [blockDensity, ENNReal.ofReal_one] using congrArg ENNReal.ofReal h.2

include A hn hg hb in
theorem transition_product (q : Config (X.Grp i) n) :
    (productUnif (X.Grp (i + 1)) n).withDensity
      (fun v => ENNReal.ofReal (X.locTransition g b i q v)) =
      Measure.pi (fun Y => (sphUnif n).withDensity
        (fun v => ENNReal.ofReal (blockDensity X g b i q Y v))) := by
  let := isProbabilityMeasure_sphUnif (show 0 < n by omega)
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  symm
  exact product_density (sphUnif n) (blockDensity X g b i q)
    (fun Y v => ((BlockKernel.proof n (g i) A (b i) hn hg hb).2
      (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k))).1 v |>.le)
    (fun Y => (blockDensity_continuous X g b A hn i hg hb q Y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun Y => ((BlockKernel.proof n (g i) A (b i) hn hg hb).2
      (fun k => q ((X.per i).siteOf (g i) (X.per (i + 1)) Y k))).2)

/-- The normalized forward transition kernel for one level. -/
noncomputable def stepKernel :
    Kernel (Config (X.Grp i) n) (Config (X.Grp (i + 1)) n) := by
  have := isProbabilityMeasure_sphUnif (show 0 < n by omega)
  have : IsProbabilityMeasure (productUnif (X.Grp (i + 1)) n) := by
    unfold productUnif
    infer_instance
  exact (Kernel.const _ (productUnif (X.Grp (i + 1)) n)).withDensity
    (fun q v => ENNReal.ofReal (X.locTransition g b i q v))

include A hn hg hb in
theorem stepKernel_apply (q : Config (X.Grp i) n) :
    stepKernel X g b hn i q = (productUnif (X.Grp (i + 1)) n).withDensity
      (fun v => ENNReal.ofReal (X.locTransition g b i q v)) := by
  let := isProbabilityMeasure_sphUnif (show 0 < n by omega)
  have : IsProbabilityMeasure (productUnif (X.Grp (i + 1)) n) := by
    unfold productUnif
    infer_instance
  rw [stepKernel, Kernel.withDensity_apply _ (LocHistoryProof.transition_continuous X g b
    BlockKernel.proof A hn i hg hb).measurable.ennreal_ofReal, Kernel.const_apply]

include A hn hg hb in
theorem stepKernel_markov : IsMarkovKernel (stepKernel (n := n) X g b hn i) := by
  refine ⟨fun q => ⟨?_⟩⟩
  rw [stepKernel_apply X g b A hn i hg hb, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, LocHistoryProof.transition_lintegral X g b BlockKernel.proof
      A hn i hg hb]

/-- Independent block observations, sharing precisely the designated coordinates. -/
noncomputable def pairStep (U : Finset (X.Grp (i + 1))) :
    Kernel (Config (X.Grp i) n × Config (X.Grp i) n)
      (Config (X.Grp (i + 1)) n × Config (X.Grp (i + 1)) n) :=
  ((stepKernel X g b hn i).parallelComp (stepKernel X g b hn i)).map
    (fun z => (z.1, splice U z))

include A hg hb in
theorem pairStep_markov (U : Finset (X.Grp (i + 1))) :
    IsMarkovKernel (pairStep (n := n) X g b hn i U) := by
  have := stepKernel_markov (n := n) X g b A hn i hg hb
  unfold pairStep
  exact Kernel.IsMarkovKernel.map _ (measurable_fst.prodMk (measurable_splice U))

include A hg hb in
theorem pairStep_apply (U : Finset (X.Grp (i + 1)))
    (z : Config (X.Grp i) n × Config (X.Grp i) n) :
    pairStep X g b hn i U z =
      ((stepKernel X g b hn i z.1).prod (stepKernel X g b hn i z.2)).map
        (fun p => (p.1, splice U p)) := by
  have := stepKernel_markov (n := n) X g b A hn i hg hb
  rw [pairStep, Kernel.map_apply _ (measurable_fst.prodMk (measurable_splice U)),
    Kernel.parallelComp_apply]

include A hg hb in
theorem pairStep_fst (U : Finset (X.Grp (i + 1)))
    (z : Config (X.Grp i) n × Config (X.Grp i) n) :
    (pairStep X g b hn i U z).map Prod.fst = stepKernel X g b hn i z.1 := by
  have := stepKernel_markov (n := n) X g b A hn i hg hb
  rw [pairStep_apply X g b A hn i hg hb, Measure.map_map measurable_fst
    (measurable_fst.prodMk (measurable_splice U))]
  change ((stepKernel X g b hn i z.1).prod (stepKernel X g b hn i z.2)).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

include A hg hb in
theorem pairStep_snd (U : Finset (X.Grp (i + 1)))
    (z : Config (X.Grp i) n × Config (X.Grp i) n)
    (he : ∀ Y ∈ U, ∀ k ∈ (g i).block,
      z.1 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) =
        z.2 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k)) :
    (pairStep X g b hn i U z).map Prod.snd = stepKernel X g b hn i z.2 := by
  have := stepKernel_markov (n := n) X g b A hn i hg hb
  rw [pairStep_apply X g b A hn i hg hb, Measure.map_map measurable_snd
    (measurable_fst.prodMk (measurable_splice U)),
    stepKernel_apply X g b A hn i hg hb, stepKernel_apply X g b A hn i hg hb,
    transition_product X g b A hn i hg hb, transition_product X g b A hn i hg hb]
  have (Y : X.Grp (i + 1)) := blockDensity_probability X g b A hn i hg hb z.1 Y
  have (Y : X.Grp (i + 1)) := blockDensity_probability X g b A hn i hg hb z.2 Y
  apply splice_map
  intro Y hY
  congr 1
  funext v
  congr 1
  unfold blockDensity StepGrid.blockKernel
  have hm : (g i).mean
      (fun k => (z.1 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) =
      (g i).mean
        (fun k => (z.2 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n)) :=
    Finset.sum_congr rfl fun k hk => by simp only [he Y hY k hk]
  dsimp only
  rw [hm]
  let out (w : Amb n) : ℝ := Real.exp (-b i * ‖(v : Amb n) - w‖ ^ 2 / 2) /
      ∫ v' : Sph n, Real.exp (-b i * ‖(v' : Amb n) - w‖ ^ 2 / 2) ∂sphUnif n
  have hs : (∑ k ∈ (g i).block, (g i).weight k * out
      (z.1 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k))) =
      ∑ k ∈ (g i).block, (g i).weight k * out
        (z.2 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k)) :=
    Finset.sum_congr rfl fun k hk => by rw [he Y hY k hk]
  exact congrArg (fun t => selector ‖(g i).mean
      (fun k => (z.2 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n))‖ *
      out (‖(g i).mean (fun k => (z.2 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n))‖⁻¹ •
        (g i).mean (fun k => (z.2 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n))) +
      (1 - selector ‖(g i).mean
        (fun k => (z.2 ((X.per i).siteOf (g i) (X.per (i + 1)) Y k) : Amb n))‖) * t) hs

include A hg hb in
theorem pairStep_agree (U : Finset (X.Grp (i + 1)))
    (z : Config (X.Grp i) n × Config (X.Grp i) n) :
    ∀ᵐ p ∂pairStep X g b hn i U z, ∀ Y ∈ U, p.1 Y = p.2 Y := by
  classical
  rw [pairStep_apply X g b A hn i hg hb]
  apply (ae_map_iff (measurable_fst.prodMk (measurable_splice U)).aemeasurable
    (by
      classical
      change MeasurableSet {p : Config (X.Grp (i + 1)) n × Config (X.Grp (i + 1)) n |
        ∀ Y ∈ U, p.1 Y = p.2 Y}
      rw [show {p : Config (X.Grp (i + 1)) n × Config (X.Grp (i + 1)) n |
        ∀ Y ∈ U, p.1 Y = p.2 Y} = ⋂ Y : U, {p | p.1 Y.val = p.2 Y.val} from by
          ext p; simp]
      exact MeasurableSet.iInter fun Y => measurableSet_eq_fun
        ((measurable_pi_apply Y.val).comp measurable_fst)
        ((measurable_pi_apply Y.val).comp measurable_snd))).2
  exact ae_of_all _ fun p Y hY => by simp [splice, hY]

end SigmaModel.LiftInitial
