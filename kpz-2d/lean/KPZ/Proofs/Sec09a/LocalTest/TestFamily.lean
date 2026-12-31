module

public import KPZ.Proofs.Sec09a.LocalTest.TubeCovariance
public import KPZ.Proofs.Sec09a.LocalTest.ListVariance
public import KPZ.Proofs.Sec09a.LocalTest.MatchPartition
import KPZ.Proofs.Sec09a.LocalTest.CovarianceStability
import KPZ.Proofs.Foundations.Locality.Series

/-!
# A bounded test family with a uniform list variance

Choose the versions before specifying either the product or the list. The
centre and velocity both range over the integer lattice, and the same-velocity
tube bound gives the deterministic variance in Step 4 of the proof of Lemma 9.10.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

public theorem integral_range_of_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    {B : ℝ} (hB : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) :
    0 ≤ (∫ ω, f ω ∂P) ∧ (∫ ω, f ω ∂P) ≤ B := by
  refine ⟨integral_nonneg (fun ω => (hB ω).1), ?_⟩
  simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
    integral_mono (integrable_of_mem_Icc hf hB) (integrable_const B) (fun ω => (hB ω).2)

private theorem centered_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} {B : ℝ}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hfB : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) (hgB : ∀ ω, 0 ≤ g ω ∧ g ω ≤ B) :
    (∫ ω, (f ω - (∫ ω', f ω' ∂P)) * (g ω - (∫ ω', g ω' ∂P)) ∂P) =
      (∫ ω, f ω * g ω ∂P) - (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P := by
  let m := ∫ ω, f ω ∂P
  let n := ∫ ω, g ω ∂P
  have hfI := integrable_of_mem_Icc hf hfB
  have hgI := integrable_of_mem_Icc hg hgB
  have hfg := hgI.bdd_mul hf (Eventually.of_forall fun ω => by
    simpa only [Real.norm_of_nonneg (hfB ω).1] using (hfB ω).2)
  change (∫ ω, (f ω - m) * (g ω - n) ∂P) = _
  have he : (fun ω => (f ω - m) * (g ω - n)) =
      (fun ω => f ω * g ω - n * f ω - m * g ω + m * n) := by
    funext ω
    ring
  have hfn : Integrable (fun ω => n * f ω) P := hfI.const_mul n
  have hgm : Integrable (fun ω => m * g ω) P := hgI.const_mul m
  have hδ : Integrable (fun ω => f ω * g ω - n * f ω) P := hfg.sub hfn
  have hδ' : Integrable (fun ω => f ω * g ω - n * f ω - m * g ω) P := hδ.sub hgm
  rw [he, integral_add hδ' (integrable_const _),
    integral_sub hδ hgm, integral_sub hfg hfn,
    integral_const_mul, integral_const_mul, integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul]
  change _ - n * m - m * n + m * n = _ - m * n
  ring

public theorem centered_test_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEStronglyMeasurable f P)
    {B : ℝ} (hB : ∀ ω, 0 ≤ f ω ∧ f ω ≤ B) (ω : Ω) :
    |f ω - (∫ ω', f ω' ∂P)| ≤ B := by
  have h := integral_range_of_bounded hf hB
  exact abs_le.2 ⟨by linarith [(hB ω).1], by linarith [(hB ω).2]⟩

/-- Step 4, with fixed test versions and a deterministic list variance bound. -/
public theorem exists_testFamily (B : ℝ) (hB : 0 < B) :
    ∃ V : ℝ, 0 < V ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P → ∀ (η : Mollifier) {d v : ℝ},
      0 < d → d ≤ 1 → 0 ≤ v → ENNReal.ofReal d ≤ l → ∀ t : ℝ,
      ∃ f : TestIndex → Ω → ℝ,
      (∀ i, Measurable[noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))] (f i)) ∧
      (∀ i ω, 0 ≤ f i ω ∧ f i ω ≤ B) ∧
      (∀ i, f i =ᵐ[P] fun ω => clipMass B (testMass η d v ξ t (latticePoint i.1) (latticePoint i.2) ω)) ∧
      ∀ (S : Finset TestIndex) (n₁ n₂ : ℕ),
      (S.image Prod.fst).card ≤ n₁ → (S.image Prod.snd).card ≤ n₂ →
      (∀ i ∈ S, ∀ j ∈ S, i.1 ≠ j.1 → 1 ≤ torusNorm l (latticePoint i.1 - latticePoint j.1)) →
      (∫ ω, (∑ i ∈ S, (f i ω - (∫ ω', f i ω' ∂P))) ^ 2 ∂P) ≤ V * n₁ * (n₂ : ℝ) ^ 2 := by
  obtain ⟨A, c, hA, hc, hcov⟩ := testTube_covariance_bound B hB
  obtain ⟨V, hV, hvar⟩ := list_variance A c hA hc
  refine ⟨V, hV, ?_⟩
  intro Ω _ l P _ ξ hξ η d v hd hd₁ hv hdl t
  classical
  choose f hf hfB hfe using fun (i : TestIndex) =>
    exists_clippedTest hξ η hd hv hdl t (latticePoint i.1) (latticePoint i.2) hB.le
  refine ⟨f, hf, hfB, hfe, ?_⟩
  have hm (i : TestIndex) : AEStronglyMeasurable (f i) P :=
    ((hf i).mono (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl).aestronglyMeasurable
  let g (i : TestIndex) (ω : Ω) := f i ω - (∫ ω', f i ω' ∂P)
  have hg (i : TestIndex) : AEStronglyMeasurable (g i) P := (hm i).sub aestronglyMeasurable_const
  have hgb (i : TestIndex) : ∀ᵐ ω ∂P, ‖g i ω‖ ≤ B :=
    Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using centered_test_bound (hm i) (hfB i) ω
  have hprod (i j : TestIndex) : Integrable (fun ω => g i ω * g j ω) P :=
    (Integrable.of_bound (hg j) B (hgb j)).bdd_mul (hg i) (hgb i)
  have hcd (i j : TestIndex) (hij : i.2 = j.2) : (∫ ω, g i ω * g j ω ∂P) ≤
      A * Real.exp (-c * torusNorm l (latticePoint i.1 - latticePoint j.1) ^ 2) := by
    have h := hcov hξ η hd hd₁ hv hdl t (latticePoint i.1) (latticePoint j.1) (latticePoint i.2)
      (hm i) (hm j) (hfB i) (hfB j) (hfe i) (by rw [hij]; exact hfe j)
    exact (centered_covariance (hm i) (hm j) (hfB i) (hfB j)).trans_le
      ((le_abs_self _).trans h)
  exact hvar P l g hprod hcd

/-- A list with bounded position and velocity projections has bounded cardinality. -/
public theorem testIndex_card {S : Finset TestIndex} {n₁ n₂ : ℕ}
    (h₁ : (S.image Prod.fst).card ≤ n₁) (h₂ : (S.image Prod.snd).card ≤ n₂) :
    S.card ≤ n₁ * n₂ := by
  classical
  have hsub : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := fun i hi =>
    Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hi, Finset.mem_image_of_mem _ hi⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_product _ _ ▸ Nat.mul_le_mul h₁ h₂)

end KPZ.LocalTest
