module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Grid
public import KPZ.Proofs.Sec05.ContactSquare.LogMoments
import KPZ.Proofs.Sec05.Grid
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Incoming pair factors under the annealed law

The product of incoming logarithmic factors in Step 2 of the proof of Proposition 5.13 is bounded
using the pair marginals and the small-ball estimate for the averaged law.
-/

open Filter MeasureTheory ProbabilityTheory Set MeasurableSpace
open scoped ENNReal

namespace KPZ.ContactSquare

/-- Modify a measurable, almost surely probability-valued family on its exceptional set. -/
public theorem exists_probability_version {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Inhabited E] (P : Measure Ω) (A : Ω → Measure E) (hA : Measurable A)
    (hprob : ∀ᵐ ω ∂P, IsProbabilityMeasure (A ω)) :
    ∃ B : Ω → Measure E, Measurable B ∧ (∀ ω, IsProbabilityMeasure (B ω)) ∧ B =ᵐ[P] A := by
  let S := {ω | A ω univ = 1}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((Measure.measurable_coe MeasurableSet.univ).comp hA) measurable_const
  let B := S.piecewise A (fun _ => Measure.dirac default)
  refine ⟨B, hA.piecewise hS measurable_const, ?_, ?_⟩
  · intro ω
    by_cases h : ω ∈ S
    · rw [show B ω = A ω from Set.piecewise_eq_of_mem S A _ h]
      exact ⟨h⟩
    · rw [show B ω = Measure.dirac default from Set.piecewise_eq_of_notMem S A _ h]
      infer_instance
  · filter_upwards [hprob] with ω hω
    exact Set.piecewise_eq_of_mem S A _ hω.measure_univ

public theorem measurable_probability_pi {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (A : Ω → Measure E) [∀ ω, IsProbabilityMeasure (A ω)] (hA : Measurable A) (n : ℕ) :
    Measurable (fun ω => Measure.pi (fun _ : Fin n => A ω)) := by
  let C := Set.pi univ '' Set.pi univ (fun _ : Fin n => {s : Set E | MeasurableSet s})
  have hC : generateFrom C = (inferInstance : MeasurableSpace (Fin n → E)) :=
    generateFrom_eq_pi (fun _ => generateFrom_measurableSet)
      (fun _ => isCountablySpanning_measurableSet)
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hC.symm
    (IsPiSystem.pi fun _ : Fin n => isPiSystem_measurableSet)
  intro s hs
  obtain ⟨S, hS, rfl⟩ := hs
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hS i (mem_univ i))).comp hA

private theorem product_pair_map {E : Type*} [MeasurableSpace E] {n : ℕ}
    (A : Measure E) [IsProbabilityMeasure A] {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin n => A)).map (fun X => (X i, X j)) = A.prod A := by
  have H := iIndepFun_pi (μ := fun _ : Fin n => A)
    (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have HI := H.indepFun hij
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).mp HI
  change (Measure.pi (fun _ : Fin n => A)).map (fun X => (X i, X j)) =
    ((Measure.pi (fun _ : Fin n => A)).map (Function.eval i)).prod
      ((Measure.pi (fun _ : Fin n => A)).map (Function.eval j)) at hmap
  rwa [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq] at hmap

private theorem pairDensity_nonneg (η : Mollifier) (l : ℝ≥0∞) (h : ℝ) (A : Measure Plane) :
    0 ≤ pairDensity η l h A :=
  integral_nonneg fun _ => integral_nonneg fun _ =>
    tsum_nonneg fun _ => resolvent_rescale_autocorr_nonneg η _

/-- The expected pair-density assumption implies the small-ball bound under the joint averaged law. -/
private theorem annealed_pairs_close (η : Mollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d v : ℝ} {l : ℝ≥0∞}, WeakCoupling η (2 * Real.pi) d v →
    1 ≤ l → l < ⊤ →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A : Ω → Measure Plane)
      [∀ ω, IsProbabilityMeasure (A ω)], Measurable A →
    ∀ B : ℝ, (∀ h : ℝ, d ≤ h → h ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (pairDensity η l h (A ω)) ∂P ≤
        ENNReal.ofReal (B * gammaFactor η d v h)) →
    ∀ {n : ℕ} {i j : Fin n}, i ≠ j → ∀ {h : ℝ}, 0 < h → d ≤ h → h ≤ 1 →
      (P.bind fun ω => Measure.pi (fun _ : Fin n => A ω)) {X | torusNorm l (X i - X j) ≤ h} ≤
        ENNReal.ofReal (C * max B 0 * h ^ 2 * gammaFactor η d v h) := by
  obtain ⟨C, hC⟩ := pairsAtDistance η
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro d v l hw hl hlt Ω _ P A hprob hA B hRh n i j hij h hh hdh hh₁
  let S := {p : Plane × Plane | torusNorm l (p.1 - p.2) ≤ h}
  have hS : MeasurableSet S :=
    measurableSet_le ((Metric.continuous_infDist_pt (lattice l)).measurable.comp
      (measurable_fst.sub measurable_snd)) measurable_const
  let f := fun X : Fin n → Plane => (X i, X j)
  have hf : Measurable f := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  change (P.bind fun ω => Measure.pi (fun _ : Fin n => A ω)) (f ⁻¹' S) ≤ _
  rw [Measure.bind_apply (hf hS) (measurable_probability_pi A hA n).aemeasurable]
  have hpoint (ω : Ω) : Measure.pi (fun _ : Fin n => A ω) (f ⁻¹' S) ≤
      ENNReal.ofReal (max C 0 * h ^ 2) * ENNReal.ofReal (pairDensity η l h (A ω)) := by
    rw [← Measure.map_apply hf hS, product_pair_map (A ω) hij]
    have hi := (hC l hl hlt h hh hh₁).1 (A ω) (A ω) inferInstance inferInstance
    have hr := pairDensity_nonneg η l h (A ω)
    rw [← sq, Real.sqrt_sq hr] at hi
    refine hi.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg h)) hr)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (max C 0 * h ^ 2) * ENNReal.ofReal (pairDensity η l h (A ω)) ∂P :=
      lintegral_mono hpoint
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc
        _ ≤ ENNReal.ofReal (max C 0 * h ^ 2) * ENNReal.ofReal (B * gammaFactor η d v h) := by
          gcongr
          exact hRh h hdh hh₁
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ max C 0 * h ^ 2 * (max B 0 * gammaFactor η d v h) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (zero_le_one.trans (KPZ.one_le_gammaFactor hw hh₁))) (by positivity)
            _ = _ := by ring

/-- A product of finitely many nonnegative weights is bounded by the sum of their
corresponding powers, with the constant term accounting for the empty product. -/
public theorem lintegral_finset_product_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (W : ι → Ω → ℝ≥0∞)
    (hW : ∀ i ∈ S, Measurable (W i)) (M : ℝ≥0∞)
    (hM : ∀ i ∈ S, (∫⁻ x, W i x ^ S.card ∂μ) ≤ M) :
    (∫⁻ x, ∏ i ∈ S, W i x ∂μ) ≤ μ univ + S.card * M := by
  classical
  by_cases hS : S.Nonempty
  · have H (x : Ω) : (∏ i ∈ S, W i x) ≤ ∑ i ∈ S, W i x ^ S.card := by
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun i => W i x) hS
      calc
        _ ≤ ∏ _i ∈ S, W i x := Finset.prod_le_prod hmax
        _ = W i x ^ S.card := Finset.prod_const _
        _ ≤ _ := Finset.single_le_sum (f := fun j => W j x ^ S.card) (fun _ _ => zero_le) hi
    calc
      _ ≤ ∫⁻ x, ∑ i ∈ S, W i x ^ S.card ∂μ := lintegral_mono H
      _ ≤ _ := by
        rw [lintegral_finsetSum _ (fun i hi => (hW i hi).pow_const _)]
        have hh := Finset.sum_le_sum hM
        refine hh.trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact le_add_of_nonneg_left zero_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- The expected incoming product is bounded uniformly in the cutoff and the period. -/
public theorem annealed_endpoint_product (η : Mollifier) (n : ℕ) (B : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {d v : ℝ} {l : ℝ≥0∞}, WeakCoupling η (2 * Real.pi) d v →
    1 ≤ l → l < ⊤ →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (A : Ω → Measure Plane) [∀ ω, IsProbabilityMeasure (A ω)], Measurable A →
    (∀ h : ℝ, d ≤ h → h ≤ 1 → ∫⁻ ω, ENNReal.ofReal (pairDensity η l h (A ω)) ∂P ≤
      ENNReal.ofReal (B * gammaFactor η d v h)) →
    (∫⁻ X, ∏ p ∈ (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2),
      ENNReal.ofReal (gammaFactor η d v (min (torusNorm l (X p.1 - X p.2)) 1))
      ∂(P.bind fun ω => Measure.pi (fun _ : Fin n => A ω))) ≤ C := by
  obtain ⟨C, hC, hpair⟩ := annealed_pairs_close η
  let S := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  let N := S.card
  let M := ENNReal.ofReal ((N.factorial : ℝ) * Real.exp 1) *
    (1 + 6 * ENNReal.ofReal (C * max B 0))
  refine ⟨1 + N * M, ?_, ?_⟩
  · unfold M
    finiteness
  intro d v l hw hl hlt Ω _ P _ A hprob hA hRh
  let μ := P.bind fun ω => Measure.pi (fun _ : Fin n => A ω)
  have hμ : μ univ = 1 := by
    change (P.bind fun ω => Measure.pi (fun _ : Fin n => A ω)) univ = 1
    rw [Measure.bind_apply MeasurableSet.univ (measurable_probability_pi A hA n).aemeasurable]
    simp
  let ρ (p : Fin n × Fin n) (X : Fin n → Plane) := torusNorm l (X p.1 - X p.2)
  have hρ (p : Fin n × Fin n) : Measurable (ρ p) :=
    (Metric.continuous_infDist_pt (lattice l)).measurable.comp
      ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2))
  let W (p : Fin n × Fin n) (X : Fin n → Plane) :=
    ENNReal.ofReal (gammaFactor η d v (min (ρ p X) 1))
  have hW (p : Fin n × Fin n) : Measurable (W p) := by
    unfold W gammaFactor
    exact (measurable_const.add (measurable_const.mul
      ((measurable_const.div (((hρ p).min measurable_const).max measurable_const)).log))).ennreal_ofReal
  have hm (p : Fin n × Fin n) (hp : p ∈ S) : (∫⁻ X, W p X ^ N ∂μ) ≤ M := by
    have hij := (Finset.mem_filter.mp hp).2
    have H h hd hh : μ {X | ρ p X ≤ h} ≤
        ENNReal.ofReal ((C * max B 0) * h ^ 2 * gammaFactor η d v h) :=
      hpair hw hl hlt P A hA B hRh hij.ne (hw.d_pos.trans_le hd) hd hh
    have h := gammaFactor_moments_of_small_balls μ (hρ p) hw (by positivity) H N
    simp_rw [W, ← ENNReal.ofReal_pow (zero_le_one.trans (
      KPZ.one_le_gammaFactor hw (min_le_right _ _)))]
    simpa only [M, hμ] using h
  change (∫⁻ X, ∏ i ∈ S, W i X ∂μ) ≤ _
  simpa only [hμ] using lintegral_finset_product_le μ S W (fun i _ => hW i) M hm

end KPZ.ContactSquare
