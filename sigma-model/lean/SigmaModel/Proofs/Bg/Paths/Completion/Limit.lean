module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import SigmaModel.Statements.Bg.Paths.GaussCompletion

/-!
# Compactness and identification for GaussCompletion

The mesh limit of the terminal cost at L8230–L8234 and of the joint Gaussian law at L8236.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SigmaModel.Bg.GaussCompletion

/-- The law of an almost everywhere measurable random variable. -/
noncomputable def probabilityLaw {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → X} (hf : AEMeasurable f P) :
    ProbabilityMeasure X :=
  ⟨P.map f, (Measure.isProbabilityMeasure_map_iff hf).2 inferInstance⟩

@[simp] lemma probabilityLaw_coe {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → X} (hf : AEMeasurable f P) :
    (probabilityLaw P hf : Measure X) = P.map f := rfl

lemma tendsto_joint_of_truncated_edist {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n d : ℕ}
    {E : Ω → Amb n} {U : Ω → Amb d} {S : ℕ → Ω → Amb d}
    (hE : AEMeasurable E P) (hU : AEMeasurable U P) (hS : ∀ m, AEMeasurable (S m) P)
    (h : Tendsto (fun m => ∫⁻ o, min 1 (edist (S m o) (U o)) ∂P) atTop (𝓝 0)) :
    Tendsto (fun m => probabilityLaw P (hE.prodMk (hS m))) atTop
      (𝓝 (probabilityLaw P (hE.prodMk hU))) := by
  have hp : TendstoInMeasure P (fun m o => (E o, S m o)) atTop (fun o => (E o, U o)) := by
    intro ε hε
    let e : ℝ≥0∞ := min 1 ε
    have he : e ≠ 0 := ne_of_gt (lt_min zero_lt_one hε)
    have ht : e ≠ ∞ := ne_of_lt ((min_le_left _ _).trans_lt ENNReal.one_lt_top)
    have heq (m : ℕ) : {o | ε ≤ edist (E o, S m o) (E o, U o)} ⊆
        {o | e ≤ min 1 (edist (S m o) (U o))} := by
      intro o ho
      have h' : ε ≤ edist (S m o) (U o) := by
        simpa [Prod.edist_eq] using ho
      exact min_le_min le_rfl h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun m => (∫⁻ o, min 1 (edist (S m o) (U o)) ∂P) / e) ?_ ?_ ?_
    · simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const h (Or.inr he)
    · exact Eventually.of_forall fun _ => zero_le
    · exact Eventually.of_forall fun m => (measure_mono (heq m)).trans
        (meas_ge_le_lintegral_div (aemeasurable_const.min ((hS m).edist hU)) he ht)
  have hh := hp.tendstoInDistribution_of_aemeasurable (fun m => hE.prodMk (hS m)) (hE.prodMk hU)
  exact hh.tendsto

/-- Lévy convergence on a product of two Euclidean spaces in its usual Borel structure. -/
lemma tendsto_probability_joint_char {n d : ℕ}
    {μ : ℕ → ProbabilityMeasure (Amb n × Amb d)} {ν : ProbabilityMeasure (Amb n × Amb d)}
    (h : ∀ (η : Amb n) (ξ : Amb d), Tendsto
      (fun m => ∫ z, Complex.exp (Complex.I * (inner ℝ η z.1 : ℂ)) *
        Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ)) ∂(μ m : Measure (Amb n × Amb d)))
      atTop (𝓝 (∫ z, Complex.exp (Complex.I * (inner ℝ η z.1 : ℂ)) *
        Complex.exp (Complex.I * (inner ℝ ξ z.2 : ℂ)) ∂(ν : Measure (Amb n × Amb d))))) :
    Tendsto μ atTop (𝓝 ν) := by
  let toL : Amb n × Amb d → WithLp 2 (Amb n × Amb d) := WithLp.toLp 2
  let fromL : WithLp 2 (Amb n × Amb d) → Amb n × Amb d := WithLp.ofLp
  have hto : Continuous toL := WithLp.prod_continuous_toLp _ _ _
  have hfrom : Continuous fromL := WithLp.prod_continuous_ofLp _ _ _
  have hchar (ρ : ProbabilityMeasure (Amb n × Amb d)) (u : WithLp 2 (Amb n × Amb d)) :
      charFun (ρ.map toL : Measure _) u =
        ∫ z, Complex.exp (Complex.I * (inner ℝ (fromL u).1 z.1 : ℂ)) *
          Complex.exp (Complex.I * (inner ℝ (fromL u).2 z.2 : ℂ))
            ∂(ρ : Measure (Amb n × Amb d)) := by
    rw [ProbabilityMeasure.toMeasure_map, charFun_apply,
      integral_map hto.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [show inner ℝ (toL z) u = inner ℝ u (toL z) from real_inner_comm _ _,
      WithLp.prod_inner_apply, ← Complex.exp_add]
    simp only [toL, fromL, Complex.ofReal_add]
    congr 1
    ring
  have hlim : Tendsto (fun m => (μ m).map toL) atTop (𝓝 (ν.map toL)) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro u
    simp_rw [hchar]
    exact h (fromL u).1 (fromL u).2
  have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hfrom
  have he (ρ : ProbabilityMeasure (Amb n × Amb d)) : (ρ.map toL).map fromL = ρ := by
    apply Subtype.ext
    change ((ρ : Measure _).map toL).map fromL = _
    rw [Measure.map_map hfrom.measurable hto.measurable]
    exact Measure.map_id
  simpa only [he] using hr

private lemma tight_of_weak_tendsto {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X} (h : Tendsto μ atTop (𝓝 ν)) :
    IsTightMeasureSet (Set.range fun m => (μ m : Measure X)) := by
  have hc := h.isCompact_insert_range
  have ht := isTightMeasureSet_of_isCompact_closure (hc.closure)
  apply ht.subset
  rintro _ ⟨m, rfl⟩
  exact ⟨μ m, mem_insert_of_mem _ (mem_range_self m), rfl⟩

/-- Subsequential compactness of couplings whose two overlapping marginals converge. -/
lemma coupling_limit {n d : ℕ} {γ : ℕ → ProbabilityMeasure (Amb n × Amb d × Amb d)}
    (μ ν : ProbabilityMeasure (Amb n × Amb d)) (c : ℝ≥0∞)
    (hμ : Tendsto (fun m => (γ m).map (fun z => (z.1, z.2.1))) atTop (𝓝 μ))
    (hν : Tendsto (fun m => (γ m).map (fun z => (z.1, z.2.2))) atTop (𝓝 ν))
    (hcost : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ m in atTop,
      (∫⁻ z, ‖z.2.1 - z.2.2‖ₑ ^ 2 ∂(γ m : Measure (Amb n × Amb d × Amb d))) ≤ c + ε) :
    ∃ γ₀ : ProbabilityMeasure (Amb n × Amb d × Amb d),
      (γ₀ : Measure (Amb n × Amb d × Amb d)).map (fun z => (z.1, z.2.1)) =
        (μ : Measure (Amb n × Amb d)) ∧
      (γ₀ : Measure (Amb n × Amb d × Amb d)).map (fun z => (z.1, z.2.2)) =
        (ν : Measure (Amb n × Amb d)) ∧
      (∫⁻ z, ‖z.2.1 - z.2.2‖ₑ ^ 2 ∂(γ₀ : Measure (Amb n × Amb d × Amb d))) ≤ c := by
  let Z := Amb n × Amb d × Amb d
  let X := Amb n × Amb d
  let p (z : Z) : X := (z.1, z.2.1)
  let q (z : Z) : X := (z.1, z.2.2)
  have hp : Continuous p := by fun_prop
  have hq : Continuous q := by fun_prop
  have ht : IsTightMeasureSet {((ρ : ProbabilityMeasure Z) : Measure Z) | ρ ∈ range γ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hε' : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
    obtain ⟨K, hK, hKm⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (tight_of_weak_tendsto hμ)
        (ε / 2) hε'
    obtain ⟨L, hL, hLm⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (tight_of_weak_tendsto hν)
        (ε / 2) hε'
    let f (x : (Amb n × Amb d) × (Amb n × Amb d)) : Z := (x.1.1, x.1.2, x.2.2)
    have hf : Continuous f := by fun_prop
    refine ⟨f '' (K ×ˢ L), (hK.prod hL).image hf, ?_⟩
    rintro _ ⟨ρ, ⟨m, rfl⟩, rfl⟩
    have hf₀ (z : Z) : f (p z, q z) = z := rfl
    have hs : (f '' (K ×ˢ L))ᶜ ⊆ (p ⁻¹' Kᶜ) ∪ (q ⁻¹' Lᶜ) := by
      intro z hz
      by_contra hz'
      simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hz'
      exact hz ⟨(p z, q z), hz', hf₀ z⟩
    calc
      _ ≤ (γ m : Measure Z) (p ⁻¹' Kᶜ ∪ q ⁻¹' Lᶜ) := measure_mono hs
      _ ≤ (γ m : Measure Z) (p ⁻¹' Kᶜ) + (γ m : Measure Z) (q ⁻¹' Lᶜ) :=
        measure_union_le _ _
      _ ≤ ε / 2 + ε / 2 := by
        rw [← Measure.map_apply hp.measurable hK.isClosed.measurableSet.compl,
          ← Measure.map_apply hq.measurable hL.isClosed.measurableSet.compl]
        exact add_le_add (hKm _ (mem_range_self m)) (hLm _ (mem_range_self m))
      _ = ε := ENNReal.add_halves _
  obtain ⟨γ₀, -, a, ha, hγ⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (fun m => subset_closure (mem_range_self m))
  have ha' := ha.tendsto_atTop
  have hp₀ : γ₀.map p = μ := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hγ hp) (hμ.comp ha')
  have hq₀ : γ₀.map q = ν := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hγ hq) (hν.comp ha')
  refine ⟨γ₀, congrArg Subtype.val hp₀, congrArg Subtype.val hq₀, ?_⟩
  have hc (z : Z) : ‖z.2.1 - z.2.2‖ₑ ^ 2 = ENNReal.ofReal (‖z.2.1 - z.2.2‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hlim := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (γ₀ : Measure Z)) (μs := fun m => (γ (a m) : Measure Z))
    (f := fun z => ‖z.2.1 - z.2.2‖ ^ 2) (by fun_prop) (fun _ => sq_nonneg _)
    (fun _ => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hγ)
  simp_rw [← hc] at hlim
  refine hlim.trans (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  have he := ha'.eventually (hcost ε hε)
  exact liminf_le_of_frequently_le' he.frequently

end SigmaModel.Bg.GaussCompletion
