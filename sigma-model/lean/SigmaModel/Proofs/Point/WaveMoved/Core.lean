module

public import SigmaModel.Proofs.Point.WaveMoved.Cylinder
public import SigmaModel.Proofs.Point.WaveMoved.Pullback
public import SigmaModel.Proofs.Model.Closable.Core

/-! Smooth tests and bounded graph maps for the closed partial derivative (L7400, L7429). -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace SigmaModel.WaveMoved

open FormCalc

noncomputable section

variable {n t w : ℕ}
variable {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n
local notation "V" => RangeState μ
local notation "pair" => WithLp.toLp 2

/-- Pair of continuous linear maps on the two summands of a Hilbert product. -/
def pairMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : E →L[ℂ] E) (Q : F →L[ℂ] F) :
    WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E F).symm.toContinuousLinearMap.comp
    ((P.comp (WithLp.fstL 2 ℂ E F)).prod (Q.comp (WithLp.sndL 2 ℂ E F)))

theorem pairMap_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : E →L[ℂ] E) (Q : F →L[ℂ] F) (v : WithLp 2 (E × F)) :
    pairMap P Q v = pair (P v.fst, Q v.snd) := by
  unfold pairMap
  rfl

omit [IsProbabilityMeasure μ] in
/-- Extending a graph-preserving linear map from the smooth core to the closed graph. -/
theorem partialGraph_map (I : Finset (Site t w)) (T : V →L[ℂ] V)
    (hT : ∀ (p : V) (F : LocalFun (Site t w) n),
      p.fst =ᵐ[μ] F.val →
      (p.snd =ᵐ[μ.prod Measure.count] fun z =>
        if z.2 ∈ I then F.grad z.1 z.2 else 0) →
      T p ∈ partialGraph μ (I : Set (Site t w))) :
    ∀ p ∈ partialGraph μ (I : Set (Site t w)), T p ∈ partialGraph μ (I : Set (Site t w)) := by
  classical
  intro p hp
  have hle : partialGraph μ (I : Set (Site t w)) ≤
      (partialGraph μ (I : Set (Site t w))).comap T.toLinearMap := by
    rw [partialGraph]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro v ⟨F, hf, hd⟩
      apply hT v F hf
      filter_upwards [hd] with z hz
      by_cases h : z.2 ∈ I <;> simpa [h] using hz
    · exact (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  exact hle hp

/-- Exterior rotation commutes with the interior gradient on its closed graph. -/
theorem pullGraph {β : ℝ} (L : GibbsData β μ) (I : Finset (Site t w))
    {y : Site t w} (hy : y ∉ I) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    ∀ p ∈ partialGraph μ (I : Set (Site t w)),
      pairMap (pullScalar L y g) (pullForm L y g) p ∈
        partialGraph μ (I : Set (Site t w)) := by
  apply partialGraph_map
  intro p F hf hd
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨turnTest F y g, ?_, ?_⟩
  · rw [pairMap_apply]
    filter_upwards [pullScalar_ae L y g p.fst,
      (turn_quasi L y g).ae_eq_comp hf] with q hq hq'
    change pullScalar L y g p.fst q = (turnTest F y g).val q
    simp only [Function.comp_apply] at hq'
    rw [hq, hq', turnTest_val]
  · rw [pairMap_apply]
    filter_upwards [pullForm_ae L y g p.snd,
      (formTurn_quasi L y g).ae_eq_comp hd] with z hz hz'
    change pullForm L y g p.snd z = _
    simp only [Function.comp_apply] at hz'
    rw [hz, hz']
    simp only [formTurn, Prod.map_fst, Prod.map_snd, id_eq]
    by_cases h : z.2 ∈ I
    · have hxy : z.2 ≠ y := fun he => hy (he ▸ h)
      simpa [h] using (turnTest_grad F y g z.1 hxy).symm
    · simp [h]

private theorem scalarTest_memLp (F : LocalFun (Site t w) n) : MemLp F.val 2 μ :=
  (ModelClosable.continuous_val F).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem maskedTest_memLp (I : Finset (Site t w)) (F : LocalFun (Site t w) n) :
    MemLp (fun z : Ω × Site t w => if z.2 ∈ I then F.grad z.1 z.2 else 0)
      2 (μ.prod Measure.count) := by
  let S : Set (Ω × Site t w) := Set.univ ×ˢ (I : Set (Site t w))
  have hS : MeasurableSet S := MeasurableSet.univ.prod I.measurableSet
  have hmass : (μ.prod Measure.count) S < ∞ := by
    rw [show S = Set.univ ×ˢ (I : Set (Site t w)) from rfl,
      Measure.prod_prod, Measure.count_apply_finset]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (ENNReal.natCast_lt_top I.card)
  let : IsFiniteMeasure ((μ.prod Measure.count).restrict S) := ⟨by simpa using hmass⟩
  let f (z : Ω × Site t w) := if z.2 ∈ I then F.grad z.1 z.2 else 0
  have hf : Measurable f := by
    apply measurable_from_prod_countable_left
    intro x
    by_cases hx : x ∈ I
    · simpa [f, hx] using (ModelClosable.continuous_grad F x).measurable
    · simp [f, hx]
  have hc : Continuous (fun q : Ω => ∑ x ∈ I, ‖F.grad q x‖) :=
    continuous_finsetSum _ fun x _ => (ModelClosable.continuous_grad F x).norm
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hb (z : Ω × Site t w) : ‖f z‖ ≤ |C| := by
    by_cases h : z.2 ∈ I
    · rw [show f z = F.grad z.1 z.2 from ite_eq_left h]
      exact (Finset.single_le_sum (fun x _ => norm_nonneg (F.grad z.1 x)) h).trans
        ((le_abs_self _).trans ((hC z.1 trivial).trans (le_abs_self _)))
    · simp [f, h]
  have hLp := MemLp.of_bound (μ := (μ.prod Measure.count).restrict S) (p := 2)
    hf.aestronglyMeasurable |C| (.of_forall hb)
  have hInd := (memLp_indicator_iff_restrict hS).2 hLp
  apply (memLp_congr_ae (.of_forall fun z => ?_)).mp hInd
  by_cases hz : z.2 ∈ I <;> simp [S, f, hz]

/-- The partial derivative of a smooth cylinder, as square-integrable classes. -/
def corePair (I : Finset (Site t w)) (F : LocalFun (Site t w) n) : V :=
  pair ((scalarTest_memLp F).toLp _, (maskedTest_memLp I F).toLp _)

theorem corePair_scalar (I : Finset (Site t w)) (F : LocalFun (Site t w) n) :
    (corePair (μ := μ) I F).fst =ᵐ[μ] F.val := (scalarTest_memLp F).coeFn_toLp

theorem corePair_form (I : Finset (Site t w)) (F : LocalFun (Site t w) n) :
    (corePair (μ := μ) I F).snd =ᵐ[μ.prod Measure.count] fun z =>
      if z.2 ∈ I then F.grad z.1 z.2 else 0 := (maskedTest_memLp I F).coeFn_toLp

theorem corePair_mem (I : Finset (Site t w)) (F : LocalFun (Site t w) n) :
    corePair (μ := μ) I F ∈ partialGraph μ (I : Set (Site t w)) := by
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨F, corePair_scalar I F, ?_⟩
  filter_upwards [corePair_form (μ := μ) I F] with z hz
  by_cases h : z.2 ∈ I <;> simpa [h] using hz

end

end SigmaModel.WaveMoved
