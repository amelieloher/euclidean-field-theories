module

public import KPZ.Defs.Sec09a.Setting
public import Mathlib.Probability.Independence.Basic
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Sec08.Rough.Ratio

/-!
# Viewing a sample through the noise of a single slab

The two observations sent to the redraw carry exactly the sigma-algebras
in Step 2 of the proof of Lemma 9.15.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

/-- A sample equipped with only the information of the given sigma-algebra. -/
public structure RegionalSample (Ω : Type) (_m : MeasurableSpace Ω) where
  /-- The underlying sample. -/
  val : Ω

public instance {Ω : Type} (m : MeasurableSpace Ω) : MeasurableSpace (RegionalSample Ω m) :=
  m.comap RegionalSample.val

/-- Observation of the first component through a regional sigma-algebra. -/
@[expose] public def observe {Ω E : Type} (m : MeasurableSpace Ω)
    (p : Ω × E) : RegionalSample Ω m := ⟨p.1⟩

/-- The observation generates precisely the pulled-back regional sigma-algebra. -/
public theorem observe_comap {Ω E : Type} (m : MeasurableSpace Ω) :
    MeasurableSpace.comap (observe (E := E) m) inferInstance = m.comap Prod.fst := by
  change (m.comap RegionalSample.val).comap _ = _
  rw [MeasurableSpace.comap_comp]
  rfl

/-- A regional observation is measurable whenever its sigma-algebra is contained
in the ambient one. -/
public theorem measurable_observe {Ω E : Type} [m₀ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀) :
    @Measurable (Ω × E) (RegionalSample Ω m) (m₀.prod mE) inferInstance (observe m) := by
  let : MeasurableSpace Ω := m₀
  rw [measurable_iff_comap_le, observe_comap]
  exact (MeasurableSpace.comap_mono hm).trans measurable_fst.comap_le

/-- A regional measurable function can be evaluated on the corresponding sample. -/
public theorem measurable_regional_eval {Ω Z : Type} {m : MeasurableSpace Ω}
    [MeasurableSpace Z] {F : Z × Ω → ℝ}
    (hF : Measurable[(inferInstance : MeasurableSpace Z).prod m] F) :
    Measurable (fun p : Z × RegionalSample Ω m => F (p.1, p.2.val)) := by
  let : MeasurableSpace Ω := m
  have hm : Measurable (RegionalSample.val (Ω := Ω) (_m := m)) := comap_measurable _
  exact hF.comp (measurable_fst.prodMk (hm.comp measurable_snd))

/-- The noise in adjacent closed time slabs is independent. The shared
boundary is Lebesgue null. -/
public theorem timeSlab_inter_measure_zero (l : ℝ≥0∞) (a b c : ℝ) :
    spaceTimeMeasure l (timeSlab a b ∩ timeSlab b c) = 0 := by
  have hs : timeSlab a b ∩ timeSlab b c ⊆ ({b} : Set ℝ) ×ˢ (univ : Set Plane) := by
    rintro ⟨r, x⟩ ⟨hr, hr'⟩
    exact ⟨le_antisymm hr.1.2 hr'.1.1, mem_univ _⟩
  have h : (volume : Measure (ℝ × Plane)) (({b} : Set ℝ) ×ˢ (univ : Set Plane)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  exact measure_mono_null hs (by
    unfold spaceTimeMeasure
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq h))

/-- Two regional observations on a joint law inherit independence from its
first marginal. -/
public theorem observed_indep {Ω E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure (Ω × E)} [IsProbabilityMeasure μ]
    {m n : MeasurableSpace Ω} (hm : m ≤ mΩ) (hn : n ≤ mΩ)
    (hμ : @Measure.map (Ω × E) Ω (mΩ.prod mE) mΩ Prod.fst μ = P)
    (hind : Indep m n P) :
    @IndepFun (Ω × E) (RegionalSample Ω m) (RegionalSample Ω n)
      (mΩ.prod mE) inferInstance inferInstance (observe m) (observe n) μ := by
  let : MeasurableSpace Ω := mΩ
  let f (ω : Ω) : RegionalSample Ω m := ⟨ω⟩
  let g (ω : Ω) : RegionalSample Ω n := ⟨ω⟩
  have hf : Measurable f := by
    rw [measurable_iff_comap_le]
    change (m.comap RegionalSample.val).comap f ≤ _
    rw [MeasurableSpace.comap_comp]
    change m.comap id ≤ mΩ
    simpa only [MeasurableSpace.comap_id] using hm
  have hg : Measurable g := by
    rw [measurable_iff_comap_le]
    change (n.comap RegionalSample.val).comap g ≤ _
    rw [MeasurableSpace.comap_comp]
    change n.comap id ≤ mΩ
    simpa only [MeasurableSpace.comap_id] using hn
  have hi : IndepFun f g P := by
    change Indep ((m.comap RegionalSample.val).comap f) ((n.comap RegionalSample.val).comap g) P
    rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    change Indep (m.comap id) (n.comap id) P
    simpa only [MeasurableSpace.comap_id] using hind
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_observe hm).aemeasurable
    (measurable_observe hn).aemeasurable]
  change μ.map ((fun ω => (f ω, g ω)) ∘ Prod.fst) =
    (μ.map (f ∘ Prod.fst)).prod (μ.map (g ∘ Prod.fst))
  rw [← Measure.map_map (hf.prodMk hg) measurable_fst, ← Measure.map_map hf measurable_fst,
    ← Measure.map_map hg measurable_fst, hμ]
  exact hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable

end KPZ.Room
