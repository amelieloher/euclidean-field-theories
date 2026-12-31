module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Constructing a discrete product limit from tight finite-coordinate laws -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

variable {ι : Type*} [Encodable ι] {α : ι → Type*}
  [∀ i, MeasurableSpace (α i)] [∀ i, TopologicalSpace (α i)]

private theorem tight_of_coordinate_tight (P : ℕ → ProbabilityMeasure (∀ i, α i))
    (h : ∀ i ε, 0 < ε → ∃ K : Finset (α i), ∀ n,
      (P n : Measure (∀ i, α i)) {x | x i ∉ K} ≤ ε) :
    IsTightMeasureSet {((Q : ProbabilityMeasure (∀ i, α i)) : Measure (∀ i, α i)) |
      Q ∈ range P} := by
  classical
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  let η (i : ι) := (ε * 2⁻¹) * (2⁻¹ : ℝ≥0∞) ^ Encodable.encode i
  have hp (i : ι) : 0 < η i := by
    have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by norm_num
    exact pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hε.ne' h2) (pow_ne_zero _ h2))
  choose K hK using fun i => h i (η i) (hp i)
  let A := univ.pi fun i => (K i : Set (α i))
  refine ⟨A, isCompact_univ_pi (fun i => (K i).finite_toSet.isCompact), ?_⟩
  rintro Q ⟨_, ⟨n, rfl⟩, rfl⟩
  have hA : Aᶜ = ⋃ i, {x : (j : ι) → α j | x i ∉ K i} := by
    ext x
    simp [A]
  rw [hA]
  calc
    _ ≤ ∑' i : ι, (P n : Measure (∀ i, α i)) {x | x i ∉ K i} := measure_iUnion_le _
    _ ≤ ∑' i : ι, η i := ENNReal.tsum_le_tsum fun i => hK i n
    _ = (ε * 2⁻¹) * (∑' i : ι, (2⁻¹ : ℝ≥0∞) ^ Encodable.encode i) := ENNReal.tsum_mul_left
    _ ≤ (ε * 2⁻¹) * 2 := mul_le_mul_right ENNReal.tsum_geometric_two_encode_le_two _
    _ = ε := by rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private theorem clopen_cluster_value {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [HasOuterApproxClosed X] (P : ℕ → ProbabilityMeasure X)
    {Q : ProbabilityMeasure X} (hQ : MapClusterPt Q atTop P)
    {E : Set X} (hE : IsClopen E) {a : ℝ≥0}
    (h : Tendsto (fun n => P n E) atTop (𝓝 a)) : Q E = a := by
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (μs := id) (μ := Q) tendsto_id hE
  have hC := hQ.tendsto_comp ht
  change NeBot (𝓝 (Q E) ⊓ Filter.map (fun n => P n E) atTop) at hC
  let l := 𝓝 (Q E) ⊓ Filter.map (fun n => P n E) atTop
  let : NeBot l := hC
  have hm : Tendsto id (Filter.map (fun n => P n E) atTop) (𝓝 a) := by
    change Filter.map id (Filter.map (fun n => P n E) atTop) ≤ 𝓝 a
    rwa [Filter.map_id]
  exact tendsto_nhds_unique
    (tendsto_id.mono_left (show l ≤ 𝓝 (Q E) from inf_le_left))
    (hm.mono_left inf_le_right)

omit [Encodable ι] [∀ i, MeasurableSpace (α i)] in
private theorem discrete_cylinder_isClopen [∀ i, DiscreteTopology (α i)]
    (F : Finset ι) (S : Set (∀ i : F, α i.val)) : IsClopen (cylinder F S) := by
  have h : Continuous (F.restrict : (∀ i, α i) → (∀ i : F, α i.val)) :=
    continuous_pi fun i => continuous_apply i.val
  exact (isClopen_discrete S).preimage h

/-- Uniform tightness on each coordinate and convergence of every finite
assignment give a probability law and convergence on all finite-coordinate
cylinders. Tightness uses compact products of finite sets. The common finite
marginals determine the unique cluster point. -/
public theorem discrete_cylinder_limit [∀ i, DiscreteTopology (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, Countable (α i)]
    [BorelSpace (∀ i, α i)] [HasOuterApproxClosed (∀ i, α i)]
    (P : ℕ → ProbabilityMeasure (∀ i, α i))
    (ht : ∀ i ε, 0 < ε → ∃ K : Finset (α i), ∀ n,
      (P n : Measure (∀ i, α i)) {x | x i ∉ K} ≤ ε)
    (ha : ∀ (F : Finset ι) (a : ∀ i : F, α i.val), ∃ p : ℝ≥0,
      Tendsto (fun n => P n (cylinder F {a})) atTop (𝓝 p)) :
    ∃ Q : ProbabilityMeasure (∀ i, α i), Tendsto P atTop (𝓝 Q) ∧
      ∀ (F : Finset ι) (S : Set (∀ i : F, α i.val)),
        Tendsto (fun n => P n (cylinder F S)) atTop (𝓝 (Q (cylinder F S))) := by
  classical
  let K := closure (range P)
  have hc : IsCompact K := isCompact_closure_of_isTightMeasureSet (tight_of_coordinate_tight P ht)
  have hK : ∀ᶠ n in atTop, P n ∈ K := Eventually.of_forall fun n => subset_closure (mem_range_self n)
  obtain ⟨Q, _, hQ⟩ := hc.exists_clusterPt (le_principal_iff.mpr (mem_map.mpr hK))
  have hl : Tendsto P atTop (𝓝 Q) := hc.tendsto_nhds_of_unique_mapClusterPt hK fun Q' _ hQ' => by
    apply Subtype.ext
    have he (F : Finset ι) : (Q' : Measure (∀ i, α i)).map F.restrict =
        (Q : Measure (∀ i, α i)).map F.restrict := by
      apply Measure.ext_of_singleton
      intro a
      have hm : Measurable (F.restrict : (∀ i, α i) → (∀ i : F, α i.val)) :=
        Measurable.of_eval fun i => measurable_pi_apply i.val
      rw [Measure.map_apply hm (measurableSet_singleton a),
        Measure.map_apply hm (measurableSet_singleton a)]
      obtain ⟨p, hp⟩ := ha F a
      have hE := discrete_cylinder_isClopen F {a}
      have heq := (clopen_cluster_value P hQ' hE hp).trans (clopen_cluster_value P hQ hE hp).symm
      simpa only [cylinder, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
        congrArg (fun t : ℝ≥0 => (t : ℝ≥0∞)) heq
    have hQ'P : IsProjectiveLimit (Q' : Measure (∀ i, α i))
        (fun F => (Q : Measure (∀ i, α i)).map F.restrict) := he
    exact hQ'P.unique (fun _ => rfl)
  exact ⟨Q, hl, fun F S =>
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hl (discrete_cylinder_isClopen F S)⟩

end Phi44.Proofs.GPPSLimit
