module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import SigmaModel.Proofs.Grad.CompactLift.Potential

/-!
General lemmas on weak limits for the target `GradCompactLift.Stmt` (Paper 2, P2:L3184–3188):
subsequential limits of laws with a fixed first marginal and bounded second moments, lower
semicontinuity of the `L²` norm, and the determination of a measure on spin configurations by
the test functions whose ambient extension is smooth.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric Function SigmaModel.Compact
open scoped Topology ENNReal BoundedContinuousFunction

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- Laws on `A × (K × E)` with `K` compact, one first marginal and uniformly bounded second
moments in `E` have a weakly convergent subsequence. -/
theorem exists_weak_limit {A K E : Type*} [MetricSpace A] [CompleteSpace A]
    [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : ℕ → ProbabilityMeasure (A × (K × E))) (μ : Measure A) [IsFiniteMeasure μ]
    (h1 : ∀ m, (ρ m : Measure (A × (K × E))).map Prod.fst = μ) (C : ℝ≥0∞) (hC : C ≠ ⊤)
    (h2 : ∀ m, ∫⁻ z, ‖z.2.2‖ₑ ^ 2 ∂(ρ m : Measure (A × (K × E))) ≤ C) :
    ∃ (ν : ProbabilityMeasure (A × (K × E))) (k : ℕ → ℕ),
      StrictMono k ∧ Tendsto (ρ ∘ k) atTop (𝓝 ν) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have ht : IsTightMeasureSet {((x : ProbabilityMeasure (A × (K × E))) :
      Measure (A × (K × E))) | x ∈ range ρ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases he_top : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun _ _ => by simp [he_top]⟩
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
    have hμ : IsTightMeasureSet {μ} := isTightMeasureSet_singleton
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hμ
    obtain ⟨K1, hK1, hμK⟩ := hμ (ε / 2) (pos_iff_ne_zero.mpr hε2)
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ C / ENNReal.ofReal (R ^ 2) ≤ ε / 2 := by
      have he : 0 < (ε / 2).toReal :=
        ENNReal.toReal_pos hε2 (ENNReal.div_ne_top he_top two_ne_zero)
      set a : ℝ := C.toReal / (ε / 2).toReal with ha
      have ha0 : 0 ≤ a := div_nonneg ENNReal.toReal_nonneg he.le
      refine ⟨a + 1, by linarith, ?_⟩
      have hsq : 0 < (a + 1) ^ 2 := by positivity
      have h3 : C.toReal ≤ (ε / 2).toReal * (a + 1) ^ 2 := by
        have h4 : C.toReal = (ε / 2).toReal * a := by
          rw [ha, mul_div_cancel₀ _ he.ne']
        rw [h4]
        exact mul_le_mul_of_nonneg_left (by nlinarith) he.le
      refine ENNReal.div_le_of_le_mul ?_
      rw [← ENNReal.ofReal_toReal hC,
        ← ENNReal.ofReal_toReal (ENNReal.div_ne_top he_top two_ne_zero),
        ← ENNReal.ofReal_mul he.le]
      exact ENNReal.ofReal_le_ofReal h3
    refine ⟨K1 ×ˢ (univ ×ˢ closedBall (0 : E) R),
      hK1.prod (isCompact_univ.prod (isCompact_closedBall _ _)), ?_⟩
    rintro _ ⟨x, ⟨m, rfl⟩, rfl⟩
    have hs : (K1 ×ˢ (univ ×ˢ closedBall (0 : E) R))ᶜ ⊆
        Prod.fst ⁻¹' K1ᶜ ∪ {z : A × (K × E) | ENNReal.ofReal (R ^ 2) ≤ ‖z.2.2‖ₑ ^ 2} := by
      intro z hz
      by_cases hz1 : z.1 ∈ K1
      · refine Or.inr ?_
        have h3 : R < ‖z.2.2‖ := by
          by_contra h
          exact hz ⟨hz1, mem_univ _, mem_closedBall_zero_iff.mpr (not_lt.mp h)⟩
        change ENNReal.ofReal (R ^ 2) ≤ ‖z.2.2‖ₑ ^ 2
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR0.le h3.le 2)
      · exact Or.inl hz1
    have hA : (ρ m : Measure (A × (K × E))) (Prod.fst ⁻¹' K1ᶜ) ≤ ε / 2 := by
      rw [← Measure.map_apply measurable_fst hK1.measurableSet.compl, h1]
      exact hμK μ rfl
    have hB : (ρ m : Measure (A × (K × E)))
        {z | ENNReal.ofReal (R ^ 2) ≤ ‖z.2.2‖ₑ ^ 2} ≤ ε / 2 := by
      have hm : Measurable fun z : A × (K × E) => ‖z.2.2‖ₑ ^ 2 :=
        (measurable_snd.comp measurable_snd).enorm.pow_const 2
      refine (meas_ge_le_lintegral_div hm.aemeasurable
        (ENNReal.ofReal_pos.mpr (pow_pos hR0 2)).ne' ENNReal.ofReal_ne_top).trans ?_
      exact (ENNReal.div_le_div_right (h2 m) _).trans hR
    exact (measure_mono hs).trans ((measure_union_le _ _).trans
      ((add_le_add hA hB).trans_eq (ENNReal.add_halves ε)))
  obtain ⟨ν, _, k, hk, hν⟩ :=
    (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
      (fun m => subset_closure (mem_range_self m))
  exact ⟨ν, k, hk, hν⟩

/-- The `L²` norm of a continuous function is lower semicontinuous under weak convergence. -/
theorem eLpNorm_two_le_of_tendsto {Z F : Type*} [MetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [NormedAddCommGroup F] {ρ : ℕ → ProbabilityMeasure Z}
    {ν : ProbabilityMeasure Z} (h : Tendsto ρ atTop (𝓝 ν)) {f : Z → F} (hf : Continuous f)
    (C : ℝ≥0∞) (hb : ∀ m, eLpNorm f 2 (ρ m : Measure Z) ≤ C)
    [SecondCountableTopologyEither Z F] : eLpNorm f 2 (ν : Measure Z) ≤ C := by
  have key (m : Measure Z) : eLpNorm f 2 m ^ 2 = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂m := by
    have h1 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := f) (μ := m) two_ne_zero
      hf.aestronglyMeasurable
    have h2 (a : ℝ≥0∞) : a ^ ((2 : NNReal) : ℝ) = a ^ 2 := by
      rw [NNReal.coe_ofNat, ← ENNReal.rpow_natCast]
      norm_num
    simp only [h2, ENNReal.coe_ofNat] at h1
    rw [h1]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h1 : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂(ν : Measure Z) ≤
      liminf (fun m => ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂(ρ m : Measure Z)) atTop :=
    lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (hf.norm.pow 2) (fun _ => sq_nonneg _)
      fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG
  have h2 : eLpNorm f 2 (ν : Measure Z) ^ 2 ≤ C ^ 2 := by
    rw [key]
    refine h1.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun m => ?_))
    rw [← key]
    exact pow_le_pow_left' (hb m) 2
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp h2

/-- The test functions whose ambient extension is smooth determine a finite measure on spin
configurations. -/
theorem config_measure_ext {X : Type*} [Fintype X] {n : ℕ} (m1 m2 : Measure (Config X n))
    [IsFiniteMeasure m1] [IsFiniteMeasure m2]
    (h : ∀ F : Config X n → ℝ, ContDiffOn ℝ ∞ (normalizedExtension F) (ambientChart univ) →
      ∫ q, F q ∂m1 = ∫ q, F q ∂m2) : m1 = m2 := by
  have hmem (v : X → Amb n) (hv : v ∈ ambientChart (univ : Set (Config X n))) (x : X) :
      v x ≠ 0 := hv.1 x
  have hext (F : Config X n → ℝ) (v : X → Amb n)
      (hv : v ∈ ambientChart (univ : Set (Config X n))) :
      normalizedExtension F v = F (fun x => unitSpin (v x) (hmem v hv x)) :=
    normalizedExtension_of F (hmem v hv)
  let A : Subalgebra ℝ C(Config X n, ℝ) :=
    { carrier := {f | ContDiffOn ℝ ∞ (normalizedExtension ⇑f) (ambientChart univ)}
      mul_mem' := fun {f g} hf hg => by
        refine (hf.mul hg).congr fun v hv => ?_
        rw [hext _ v hv, hext _ v hv, hext _ v hv]
        rfl
      add_mem' := fun {f g} hf hg => by
        refine (hf.add hg).congr fun v hv => ?_
        rw [hext _ v hv, hext _ v hv, hext _ v hv]
        rfl
      algebraMap_mem' := fun c => by
        refine (contDiffOn_const (c := c)).congr fun v hv => ?_
        rw [hext _ v hv]
        rfl }
  have hsep : A.SeparatesPoints := by
    intro q q' hqq
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hqq
    have hx' : (q x : Amb n) ≠ (q' x : Amb n) := fun h => hx (Subtype.ext h)
    obtain ⟨i, hi⟩ : ∃ i, (q x : Amb n) i ≠ (q' x : Amb n) i := by
      by_contra h
      exact hx' (PiLp.ext fun i => not_not.mp fun hn => h ⟨i, hn⟩)
    let f : C(Config X n, ℝ) := ⟨fun q => (q x : Amb n) i,
      (PiLp.continuous_apply 2 _ i).comp
        (continuous_subtype_val.comp (continuous_apply x))⟩
    refine ⟨_, ⟨f, ?_, rfl⟩, hi⟩
    change ContDiffOn ℝ ∞ (normalizedExtension ⇑f) (ambientChart univ)
    have h1 : ContDiffOn ℝ ∞ (fun v : X → Amb n => hat (v x) i)
        (ambientChart (univ : Set (Config X n))) := by
      intro v hv
      have h2 := contDiffAt_hat (f := fun v : X → Amb n => v x) (a := v)
        (contDiff_apply ℝ _ x).contDiffAt (hmem v hv x)
      exact ((contDiffAt_piLp 2).mp h2 i).contDiffWithinAt
    refine h1.congr fun v hv => ?_
    rw [hext _ v hv]
    rfl
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hint (m : Measure (Config X n)) [IsFiniteMeasure m] (f : C(Config X n, ℝ)) :
      Integrable f m :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont (m : Measure (Config X n)) [IsFiniteMeasure m] :
      Continuous fun f : C(Config X n, ℝ) => ∫ q, f q ∂m := by
    let L : C(Config X n, ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => ∫ q, f q ∂m
        map_add' := fun f g => integral_add (hint m f) (hint m g)
        map_smul' := fun c f => integral_smul c _ }
    refine (L.mkContinuous (m.real univ) fun f => ?_).continuous
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun q => f.norm_coe_le_norm q)
  have hall (f : C(Config X n, ℝ)) : ∫ q, f q ∂m1 = ∫ q, f q ∂m2 := by
    have h1 : (A : Set C(Config X n, ℝ)) ⊆ {f | ∫ q, f q ∂m1 = ∫ q, f q ∂m2} :=
      fun f hf => h f hf
    have h2 := closure_minimal h1 (isClosed_eq (hcont m1) (hcont m2))
    have h3 : f ∈ closure (A : Set C(Config X n, ℝ)) := by
      rw [← Subalgebra.topologicalClosure_coe, htop]
      trivial
    exact h2 h3
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => hall f.toContinuousMap

end SigmaModel.GradCompactLift
