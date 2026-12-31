module

public import SigmaModel.Proofs.FieldLocal.Local.CutoffMap
public import SigmaModel.Proofs.FieldLocal.Local.Pairings
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Compactness.Lindelof

/-!
# `FieldLocalTopology` (L8309–L8314)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

namespace FieldLocalProof

/-- Single cylinders `{(e,u) : (e, u_J) ∈ V}`, `V` open. -/
private def Cyl {n : ℕ} {ε T : ℝ} (χ : ℕ → 𝓢(E2, ℂ))
    (A : Set (Sph n × LocalFieldPath n ε T χ)) : Prop :=
  ∃ (J : ℕ) (V : Set (Sph n × PathSpace n ε T)), IsOpen V ∧ A = localFieldProjection J ⁻¹' V

private theorem exists_pull {n : ℕ} {ε T : ℝ} (hε : 0 < ε) {χ : ℕ → 𝓢(E2, ℂ)}
    (hχ : IsFieldCutoffExhaustion χ) {i J : ℕ} (hiJ : i ≤ J) :
    ∃ F : C(PathSpace n ε T, PathSpace n ε T),
      ∀ u : LocalFieldPath n ε T χ, F (u.val J) = u.val i := by
  rcases hiJ.eq_or_lt with rfl | h
  · exact ⟨ContinuousMap.id _, fun u => rfl⟩
  · obtain ⟨F, hF⟩ := pathMap n ε T hε (χ i) (hχ.compactSupport i)
    exact ⟨F, fun u => path_ext fun t g => (hF _ t g).trans (u.property.1 i J h t g).symm⟩

private theorem cyl_union {n : ℕ} {ε T : ℝ} (hε : 0 < ε) {χ : ℕ → 𝓢(E2, ℂ)}
    (hχ : IsFieldCutoffExhaustion χ) {A B : Set (Sph n × LocalFieldPath n ε T χ)}
    (hA : Cyl χ A) (hB : Cyl χ B) : Cyl χ (A ∪ B) := by
  obtain ⟨J, V, hV, rfl⟩ := hA
  obtain ⟨K, W, hW, rfl⟩ := hB
  obtain ⟨F, hF⟩ := exists_pull (T := T) (n := n) hε hχ (le_max_left J K)
  obtain ⟨G, hG⟩ := exists_pull (T := T) (n := n) hε hχ (le_max_right J K)
  refine ⟨max J K, Prod.map id F ⁻¹' V ∪ Prod.map id G ⁻¹' W,
    (hV.preimage (continuous_id.prodMap F.continuous)).union
      (hW.preimage (continuous_id.prodMap G.continuous)), ?_⟩
  ext z
  change ((z.1, z.2.val J) ∈ V ∨ (z.1, z.2.val K) ∈ W) ↔
    ((z.1, F (z.2.val (max J K))) ∈ V ∨ (z.1, G (z.2.val (max J K))) ∈ W)
  rw [hF, hG]

private theorem exists_cyl {n : ℕ} {ε T : ℝ} (hε : 0 < ε) {χ : ℕ → 𝓢(E2, ℂ)}
    (hχ : IsFieldCutoffExhaustion χ) {O : Set (Sph n × LocalFieldPath n ε T χ)} (hO : IsOpen O)
    {z : Sph n × LocalFieldPath n ε T χ} (hz : z ∈ O) : ∃ A, Cyl χ A ∧ z ∈ A ∧ A ⊆ O := by
  classical
  obtain ⟨U, V, hU, hV, hzU, hzV, hUV⟩ := isOpen_prod_iff.mp hO z.1 z.2 hz
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨I, t, ht, hIW⟩ := isOpen_pi_iff.mp hW z.2.val hzV
  let J := I.sup id
  have hJ (i : I) : (i : ℕ) ≤ J := Finset.le_sup (f := id) i.2
  choose F hF using fun i : I => exists_pull (T := T) (n := n) hε hχ (hJ i)
  refine ⟨_, ⟨J, U ×ˢ ⋂ i : I, F i ⁻¹' t i, ?_, rfl⟩, ?_, ?_⟩
  · exact hU.prod (isOpen_iInter_of_finite fun i => (ht i i.2).1.preimage (F i).continuous)
  · refine ⟨hzU, Set.mem_iInter.mpr fun i => ?_⟩
    change F i (z.2.val J) ∈ t i
    rw [hF]
    exact (ht i i.2).2
  · rintro w ⟨hw1, hw2⟩
    refine hUV ⟨hw1, hIW fun i hi => ?_⟩
    have := Set.mem_iInter.mp hw2 ⟨i, hi⟩
    change F ⟨i, hi⟩ (w.2.val J) ∈ t i at this
    rwa [hF] at this

end FieldLocalProof

open FieldLocalProof

theorem FieldLocalTopology.proof : FieldLocalTopology.Stmt := by
  intro n ε T hε hT χ hχ Z μ ν hconv
  let : SecondCountableTopology (PathSpace n ε T) := secondCountable_path n ε T
  let : SecondCountableTopology (LocalFieldPath n ε T χ) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have hcyl (A : Set Z) (hA : Cyl χ A) :
      (ν : Measure Z) A ≤ atTop.liminf (fun k => (μ k : Measure Z) A) := by
    obtain ⟨J, V, hV, rfl⟩ := hA
    have hp : Measurable (localFieldProjection (n := n) (ε := ε) (T := T) (χ := χ) J) :=
      (localFieldProjection J).continuous.measurable
    have hlim : Tendsto (fun k => (μ k).map (localFieldProjection J)) atTop
        (𝓝 (ν.map (localFieldProjection J))) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro G
      have h (ρ : ProbabilityMeasure Z) : ∫ y, G y ∂(ρ.map (localFieldProjection J) : Measure _) =
          ∫ z, G (localFieldProjection J z) ∂(ρ : Measure Z) := by
        rw [ProbabilityMeasure.toMeasure_map]
        exact integral_map hp.aemeasurable G.continuous.aestronglyMeasurable
      simp only [h]
      exact hconv J G
    have := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hV
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hp hV.measurableSet] using this
  apply tendsto_of_forall_isOpen_le_liminf'
  intro O hO
  let 𝒞 : Set (Set Z) := {A | Cyl χ A ∧ A ⊆ O}
  have hopen (A : 𝒞) : IsOpen (A : Set Z) := by
    obtain ⟨J, V, hV, h⟩ := A.2.1
    rw [h]
    exact hV.preimage (localFieldProjection J).continuous
  have hcov : O = ⋃ A : 𝒞, (A : Set Z) := by
    ext z
    constructor
    · intro hz
      obtain ⟨A, hA, hzA, hAO⟩ := exists_cyl hε hχ hO hz
      exact Set.mem_iUnion.mpr ⟨⟨A, hA, hAO⟩, hzA⟩
    · intro hz
      obtain ⟨A, hzA⟩ := Set.mem_iUnion.mp hz
      exact A.2.2 hzA
  obtain ⟨C, hC, hCO⟩ := TopologicalSpace.isOpen_iUnion_countable (fun A : 𝒞 => (A : Set Z)) hopen
  have hemp : Cyl χ (∅ : Set Z) := ⟨0, ∅, isOpen_empty, rfl⟩
  have : Nonempty 𝒞 := ⟨⟨∅, hemp, Set.empty_subset _⟩⟩
  let : Countable C := hC.to_subtype
  obtain ⟨f, hf⟩ : ∃ f : ℕ → 𝒞, C ⊆ Set.range f := by
    rcases C.eq_empty_or_nonempty with h | h
    · exact ⟨fun _ => Classical.arbitrary _, by simp [h]⟩
    · obtain ⟨f, hf⟩ := hC.exists_eq_range h
      exact ⟨f, hf.le⟩
  let B : ℕ → Set Z := fun m => Nat.rec (motive := fun _ => Set Z) (f 0 : Set Z)
    (fun k S => S ∪ (f (k + 1) : Set Z)) m
  have hB0 : B 0 = f 0 := rfl
  have hBs (m : ℕ) : B (m + 1) = B m ∪ (f (m + 1) : Set Z) := rfl
  have hBC (m : ℕ) : Cyl χ (B m) ∧ B m ⊆ O := by
    induction m with
    | zero => exact (f 0).2
    | succ m ih =>
      rw [hBs]
      exact ⟨cyl_union hε hχ ih.1 (f (m + 1)).2.1, Set.union_subset ih.2 (f (m + 1)).2.2⟩
  have hmono : Monotone B := monotone_nat_of_le_succ fun m => by
    rw [hBs]; exact Set.subset_union_left
  have hBO : ⋃ m, B m = O := by
    apply Set.Subset.antisymm (Set.iUnion_subset fun m => (hBC m).2)
    rw [hcov, ← hCO]
    refine Set.iUnion₂_subset fun A hA => ?_
    obtain ⟨m, rfl⟩ := hf hA
    refine Set.Subset.trans ?_ (Set.subset_iUnion B m)
    cases m with
    | zero => exact subset_rfl
    | succ m => rw [hBs]; exact Set.subset_union_right
  calc (ν : Measure Z) O = ⨆ m, (ν : Measure Z) (B m) := by
        rw [← hBO, hmono.measure_iUnion]
    _ ≤ _ := iSup_le fun m => (hcyl _ (hBC m).1).trans
        (liminf_le_liminf (Eventually.of_forall fun k => measure_mono (hBC m).2))

end SigmaModel
