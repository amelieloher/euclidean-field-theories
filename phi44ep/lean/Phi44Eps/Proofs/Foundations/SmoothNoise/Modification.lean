module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Phi44Eps.Proofs.Foundations.SmoothNoise.Criterion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Continuous modifications on open sets

The criterion on the closed cube is transported to balls by affine maps. The versions on the balls
of a countable cover agree almost surely on the overlaps, and are glued.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.SmoothNoise

private theorem modificationOnBall {k : ℕ} {D : Set (Fin k → ℝ)}
    {E Ω : Type} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : D → Ω → E)
    (hX : ∀ t, Measurable (X t)) (a : Fin k → ℝ) (r : ℝ) (hr : 0 < r)
    (hD : closedBall a r ⊆ D) (p q M : ℝ) (hp : 0 < p) (hq : 0 < q) (hM : 0 ≤ M)
    (hinc : ∀ s t : D, (s : Fin k → ℝ) ∈ closedBall a r → (t : Fin k → ℝ) ∈ closedBall a r →
      (∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P) ≤
        ENNReal.ofReal (M * dist (s : Fin k → ℝ) t ^ ((k : ℝ) + q))) :
    ∃ Z : D → Ω → E, (∀ t, Measurable (Z t)) ∧
      (∀ t : D, t.val ∈ closedBall a r → Z t =ᵐ[P] X t) ∧
      ∀ ω, ContinuousOn (fun t => Z t ω) (Subtype.val ⁻¹' closedBall a r) := by
  classical
  let F (u : Fin k → ℝ) : Fin k → ℝ := fun i => a i + (2 * r) * u i - r
  let G (x : Fin k → ℝ) : Fin k → ℝ := fun i => (x i - a i + r) / (2 * r)
  have hr₂ : 0 < 2 * r := by positivity
  have hFG (x : Fin k → ℝ) : F (G x) = x := by
    ext i
    dsimp [F, G]
    field_simp
    ring
  have hF {u : Fin k → ℝ} (hu : u ∈ Icc 0 1) : F u ∈ closedBall a r := by
    apply (dist_pi_le_iff hr.le).2
    intro i
    have hu₀ : 0 ≤ u i := hu.1 i
    have hu₁ : u i ≤ 1 := hu.2 i
    rw [Real.dist_eq, abs_le]
    dsimp [F]
    constructor <;> nlinarith
  have hG {x : Fin k → ℝ} (hx : x ∈ closedBall a r) : G x ∈ Icc 0 1 := by
    constructor <;> intro i
    · have hi := (dist_pi_le_iff hr.le).1 hx i
      rw [Real.dist_eq, abs_le] at hi
      exact div_nonneg (by linarith only [hi.1]) hr₂.le
    · have hi := (dist_pi_le_iff hr.le).1 hx i
      rw [Real.dist_eq, abs_le] at hi
      exact (div_le_one hr₂).2 (by linarith only [hi.2])
  have hdist (u v : Fin k → ℝ) : dist (F u) (F v) = (2 * r) * dist u v := by
    rw [dist_eq_norm, dist_eq_norm, show F u - F v = (2 * r) • (u - v) by
      ext i
      simp only [F, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring, norm_smul, Real.norm_of_nonneg hr₂.le]
  let W (u : Fin k → ℝ) : Ω → E :=
    if h : F u ∈ D then X ⟨F u, h⟩ else fun _ => Classical.choice ‹Nonempty E›
  obtain ⟨V, hVm, hVe, hVc⟩ :=
    exists_continuousOn_cube k E Ω P W (fun u => by
      by_cases h : F u ∈ D
      · simpa only [W, dite_eq_left h] using hX ⟨F u, h⟩
      · simpa only [W, dite_eq_right h] using
          (measurable_const : Measurable (fun _ : Ω => Classical.choice ‹Nonempty E›)))
      p q (M * (2 * r) ^ ((k : ℝ) + q)) hp hq (by positivity) (by
        intro u hu v hv
        have h := hinc ⟨F u, hD (hF hu)⟩ ⟨F v, hD (hF hv)⟩ (hF hu) (hF hv)
        simpa only [W, dite_eq_left (hD (hF hu)), dite_eq_left (hD (hF hv)), hdist,
          Real.mul_rpow hr₂.le dist_nonneg, ← mul_assoc] using h)
  refine ⟨fun t => V (G t), fun _ => hVm _, ?_, ?_⟩
  · intro t ht
    simpa only [W, hFG, dite_eq_left t.property, Subtype.coe_eta] using hVe (G t) (hG ht)
  · intro ω
    have hc : Continuous G :=
      continuous_pi fun i => (((continuous_apply i).sub continuous_const).add_const _).div_const _
    exact (hVc ω).comp (hc.comp continuous_subtype_val).continuousOn (fun _ ht => hG ht)

/-- Local moment estimates on an open Euclidean domain give a measurable continuous version. -/
public theorem exists_continuous_version_of_isOpen (k : ℕ) (D : Set (Fin k → ℝ)) (hD : IsOpen D)
    (E : Type) [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : D → Ω → E) (hX : ∀ t, Measurable (X t))
    (hloc : ∀ a : D, ∃ (ρ p q M : ℝ), 0 < ρ ∧ 0 < p ∧ 0 < q ∧ 0 ≤ M ∧
      ∀ s t : D, dist (s : Fin k → ℝ) a < ρ → dist (t : Fin k → ℝ) a < ρ →
        (∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P) ≤
          ENNReal.ofReal (M * dist (s : Fin k → ℝ) t ^ ((k : ℝ) + q))) :
    ∃ Y : Ω → C(D, E), Measurable Y ∧ ∀ t, (fun ω => Y ω t) =ᵐ[P] X t := by
  classical
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  have hpatch (a : D) : ∃ r > (0 : ℝ), ∃ Z : D → Ω → E,
      (∀ t, Measurable (Z t)) ∧
      (∀ t : D, t.val ∈ closedBall a.val r → Z t =ᵐ[P] X t) ∧
      ∀ ω, ContinuousOn (fun t => Z t ω) (Subtype.val ⁻¹' closedBall a.val r) := by
    obtain ⟨ρ, p, q, M, hρ, hp, hq, hM, hinc⟩ := hloc a
    obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD a a.property
    let r := min ρ ε / 2
    have hr : 0 < r := half_pos (lt_min hρ hε)
    have hrρ : r < ρ := (half_lt_self (lt_min hρ hε)).trans_le (min_le_left _ _)
    have hrε : r < ε := (half_lt_self (lt_min hρ hε)).trans_le (min_le_right _ _)
    refine ⟨r, hr, modificationOnBall P X hX a r hr ?_ p q M hp hq hM ?_⟩
    · exact (closedBall_subset_ball hrε).trans hεD
    · exact fun s t hs ht => hinc s t (lt_of_le_of_lt hs hrρ) (lt_of_le_of_lt ht hrρ)
  choose r hr Z hZm hZe hZc using hpatch
  let U (a : D) : Set D := Subtype.val ⁻¹' ball a.val (r a)
  have hU (a : D) : IsOpen (U a) := isOpen_ball.preimage continuous_subtype_val
  obtain ⟨I, hI, hcover⟩ := (isLindelof_univ : IsLindelof (univ : Set D)).elim_countable_subcover
    U hU (fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (hr x)⟩)
  let : Countable I := hI
  let B (i : I) : Set D := Subtype.val ⁻¹' closedBall i.val.val (r i)
  choose S hSc hSd using fun i j : I => exists_countable_dense (↥(B i ∩ B j))
  let (i j : I) : Countable (S i j) := hSc i j
  let H : Set Ω := {ω | ∀ (i j : I) (t : S i j), Z i t.val.val ω = Z j t.val.val ω}
  have hHm : MeasurableSet H := by
    simp only [H, ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_eq_fun (hZm i _) (hZm j _)
  have hHae : ∀ᵐ ω ∂P, ω ∈ H := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun t => ?_
    filter_upwards [hZe i t.val.val t.val.property.1, hZe j t.val.val t.val.property.2]
      with ω hi hj
    exact hi.trans hj.symm
  have hagree {ω : Ω} (hω : ω ∈ H) {i j : I} {t : D} (hi : t ∈ B i) (hj : t ∈ B j) :
      Z i t ω = Z j t ω := by
    have h₁ : Continuous (fun t : ↥(B i ∩ B j) => Z i t ω) :=
      ((hZc i ω).mono inter_subset_left).domRestrict
    have h₂ : Continuous (fun t : ↥(B i ∩ B j) => Z j t ω) :=
      ((hZc j ω).mono inter_subset_right).domRestrict
    exact closure_minimal (fun x hx => hω i j ⟨x, hx⟩) (isClosed_eq h₁ h₂)
      (hSd i j ⟨t, hi, hj⟩)
  have hselect (t : D) : ∃ i : I, t ∈ U i := by
    obtain ⟨i, hi, ht⟩ := mem_iUnion₂.1 (hcover (mem_univ t))
    exact ⟨⟨i, hi⟩, ht⟩
  choose j hj using hselect
  have hUB (i : I) : U i ⊆ B i := fun _ h => ball_subset_closedBall h
  let V (ω : Ω) (t : D) := if ω ∈ H then Z (j t) t ω else Classical.choice ‹Nonempty E›
  have hVc (ω : Ω) : Continuous (V ω) := by
    by_cases hω : ω ∈ H
    · apply continuous_iff_continuousAt.2
      intro t
      have hn : B (j t) ∈ 𝓝 t := mem_of_superset ((hU _).mem_nhds (hj t)) (hUB _)
      refine ((hZc (j t) ω t (hUB _ (hj t))).continuousAt hn).congr ?_
      filter_upwards [hn] with s hs
      rw [show V ω s = Z (j s) s ω from ite_eq_left hω]
      exact hagree hω hs (hUB _ (hj s))
    · simpa only [V, ite_eq_right hω] using
        (continuous_const : Continuous fun _ : D => Classical.choice ‹Nonempty E›)
  refine ⟨fun ω => ⟨V ω, hVc ω⟩, ContinuousMap.measurable_iff_eval.2 fun t => ?_, ?_⟩
  · exact (hZm (j t) t).ite hHm measurable_const
  · intro t
    filter_upwards [hHae, hZe (j t) t (hUB _ (hj t))] with ω hω ht
    exact (ite_eq_left hω).trans ht

end Phi44Eps.Proofs.SmoothNoise
