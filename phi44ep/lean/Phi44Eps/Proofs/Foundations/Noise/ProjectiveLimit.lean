module

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Extension of Polish probability laws

Compact inner approximation makes the finite-dimensional cylinder content
countably subadditive and gives its extension to the product sigma algebra.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Noise

private theorem isCompactSystem_closedCompactCylinders_nonempty {ι X : Type*}
    [TopologicalSpace X] [T35Space X] [Nonempty X] :
    IsCompactSystem (closedCompactCylinders (fun _ : ι => X)) := by
  classical
  apply IsCompactSystem.of_nonempty_iInter
  intro C hC hfinite
  choose J K hclosed hcompact hCK using fun n => (mem_closedCompactCylinders (C n)).mp (hC n)
  let e : X → StoneCech X := stoneCechUnit
  obtain ⟨r, hr⟩ := (injective_stoneCechUnit_of_t35Space (X := X)).hasLeftInverse
  let E (n : ℕ) : (J n → X) → (J n → StoneCech X) := fun z i => e (z i)
  have hE (n : ℕ) : Continuous (E n) := by
    apply continuous_pi
    intro i
    exact continuous_stoneCechUnit.comp (continuous_apply i)
  let D (n : ℕ) : Set (ι → StoneCech X) := cylinder (J n) (E n '' K n)
  have hDcompact (n : ℕ) : IsCompact (D n) := by
    have hc : IsCompact (E n '' K n) := (hcompact n).image (hE n)
    exact (hc.isClosed.preimage (J n).continuous_restrict).isCompact
  have hDfinite (n : ℕ) : (dissipate D n).Nonempty := by
    obtain ⟨x, hx⟩ := hfinite n
    refine ⟨fun i => e (x i), ?_⟩
    simp only [dissipate, mem_iInter] at hx ⊢
    intro k hk
    have hxk : x ∈ cylinder (J k) (K k) := by simpa only [← hCK k] using hx k hk
    exact ⟨(J k).restrict x, hxk, rfl⟩
  obtain ⟨y, hy⟩ := (isCompactSystem_isCompact (ι → StoneCech X)).nonempty_iInter
    (fun n => hDcompact n) hDfinite
  refine ⟨fun i => r (y i), ?_⟩
  simp only [mem_iInter] at hy ⊢
  intro n
  rw [hCK n]
  obtain ⟨z, hz, hez⟩ := hy n
  have hres : (J n).restrict (fun i => r (y i)) = z := by
    funext i
    have hi := congrFun hez i
    change e (z i) = y i at hi
    change r (y i) = z i
    rw [← hi]
    exact hr (z i)
  change (J n).restrict (fun i => r (y i)) ∈ K n
  rw [hres]
  exact hz

/-- For a completely regular Hausdorff state space, closed compact-base cylinders form a compact system for every index set. -/
private theorem isCompactSystem_closedCompactCylinders {ι X : Type*}
    [TopologicalSpace X] [T35Space X] :
    IsCompactSystem (closedCompactCylinders (fun _ : ι => X)) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    apply (isCompactSystem_isCompact (ι → X)).mono
    intro s hs
    obtain ⟨J, K, hKclosed, _, rfl⟩ := (mem_closedCompactCylinders s).mp hs
    exact (hKclosed.preimage J.continuous_restrict).isCompact
  | inr h => exact isCompactSystem_closedCompactCylinders_nonempty

/-- Inner approximation by a compact system makes a content continuous at the empty set. -/
private theorem tendsto_content_zero_of_compactSystem {Y : Type*} {C K : Set (Set Y)}
    (hC : IsSetRing C) (hK : IsCompactSystem K) (hKC : K ⊆ C)
    (m : AddContent ℝ≥0∞ C)
    (hinner : ∀ s ∈ C, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ k ∈ K, k ⊆ s ∧ m (s \ k) ≤ ε)
    {s : ℕ → Set Y} (hs : ∀ n, s n ∈ C) (hanti : Antitone s) (hempty : ⋂ n, s n = ∅) :
    Tendsto (fun n => m (s n)) atTop (𝓝 0) := by
  classical
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose k hk hks herr using fun i => hinner (s i) (hs i) (δ i) (hδ i)
  have hkempty : ⋂ i, k i = ∅ := by
    apply subset_empty_iff.mp
    intro x hx
    have hxs : x ∈ ⋂ i, s i := mem_iInter.mpr fun i => hks i (mem_iInter.mp hx i)
    simp only [hempty, mem_empty_iff_false] at hxs
  obtain ⟨n, hn⟩ := hK k hk hkempty
  let d : ℕ → Set Y := fun i => s i \ k i
  have hd (i : ℕ) : d i ∈ C := hC.sdiff_mem (hs i) (hKC (hk i))
  have hcover : s n ⊆ ⋃ i ∈ Finset.range (n + 1), d i := by
    intro x hx
    by_contra hnot
    have hxk : x ∈ dissipate k n := by
      simp only [dissipate, mem_iInter]
      intro i hi
      by_contra hki
      exact hnot (mem_iUnion_of_mem i (mem_iUnion_of_mem (Finset.mem_range.mpr (by omega))
        ⟨hanti hi hx, hki⟩))
    simp only [hn, mem_empty_iff_false] at hxk
  have hbound : m (s n) ≤ ε := by
    calc
      _ ≤ m (⋃ i ∈ Finset.range (n + 1), d i) :=
        addContent_mono hC.isSetSemiring (hs n)
          (hC.biUnion_mem _ (fun i _ => hd i)) hcover
      _ ≤ ∑ i ∈ Finset.range (n + 1), m (d i) :=
        addContent_biUnion_le hC (fun i _ => hd i)
      _ ≤ ∑ i ∈ Finset.range (n + 1), δ i := Finset.sum_le_sum fun i _ => herr i
      _ ≤ ∑' i, δ i := ENNReal.sum_le_tsum _
      _ ≤ ε := hsum.le
  filter_upwards [eventually_ge_atTop n] with j hj
  exact (addContent_mono hC.isSetSemiring (hs j) (hs n) (hanti hj)).trans hbound

/-- A finite content with compact inner approximation is countably subadditive. -/
private theorem isSigmaSubadditive_of_compactSystem {Y : Type*} {C K : Set (Set Y)}
    (hC : IsSetRing C) (hK : IsCompactSystem K) (hKC : K ⊆ C)
    (m : AddContent ℝ≥0∞ C) (hfinite : ∀ s ∈ C, m s ≠ ⊤)
    (hinner : ∀ s ∈ C, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ k ∈ K, k ⊆ s ∧ m (s \ k) ≤ ε) :
    m.IsSigmaSubadditive := by
  apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum hC
  intro f hf hUf hdisj
  exact addContent_iUnion_eq_sum_of_tendsto_zero hC m hfinite
    (fun {s} hs hanti hempty => tendsto_content_zero_of_compactSystem hC hK hKC m hinner hs hanti hempty)
    hf hUf hdisj

/-- Compact finite-dimensional inner approximation lifts to the cylinder content. -/
private theorem projectiveFamilyContent_inner_compact {ι X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ∀ J : Finset ι, Measure (J → X)) [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => X) P)
    (s : Set (ι → X)) (hs : s ∈ measurableCylinders (fun _ : ι => X))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ k ∈ closedCompactCylinders (fun _ : ι => X), k ⊆ s ∧
      projectiveFamilyContent hP (s \ k) ≤ ε := by
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  obtain ⟨K, hKS, hK, herror⟩ :=
    hS.exists_isCompact_sdiff_lt (measure_ne_top (P J) S) hε.ne'
  refine ⟨cylinder J K, cylinder_mem_closedCompactCylinders (X := fun _ : ι => X) J K hK.isClosed hK,
    (fun x hx => hKS hx), ?_⟩
  rw [sdiff_cylinder_same, projectiveFamilyContent_cylinder hP (hS.diff hK.isClosed.measurableSet)]
  exact herror.le

/-- The projective cylinder content of Polish probability laws is countably subadditive. -/
private theorem projectiveFamilyContent_isSigmaSubadditive_polish {ι X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : ∀ J : Finset ι, Measure (J → X)) [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => X) P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := by
  apply isSigmaSubadditive_of_compactSystem isSetRing_measurableCylinders
    isCompactSystem_closedCompactCylinders
    (fun s hs => mem_measurableCylinders_of_mem_closedCompactCylinders hs)
    (projectiveFamilyContent hP) (fun s _ => projectiveFamilyContent_ne_top hP)
  exact projectiveFamilyContent_inner_compact P hP

/-- A projectively consistent family of finite-dimensional probability laws on a fixed Polish space has a probability extension to an arbitrarily indexed product. -/
public theorem exists_polishProjectiveLimit {ι X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (P : ∀ J : Finset ι, Measure (J → X))
    [∀ J, IsProbabilityMeasure (P J)] (hP : IsProjectiveMeasureFamily (α := fun _ : ι => X) P) :
    ∃ μ : Measure (ι → X), IsProbabilityMeasure μ ∧ IsProjectiveLimit (α := fun _ : ι => X) μ P := by
  have hsub := projectiveFamilyContent_isSigmaSubadditive_polish P hP
  have hgen : (inferInstance : MeasurableSpace (ι → X)) =
      MeasurableSpace.generateFrom (measurableCylinders (fun _ : ι => X)) :=
    generateFrom_measurableCylinders.symm
  let μ : Measure (ι → X) := (projectiveFamilyContent hP).measure
    isSetSemiring_measurableCylinders hgen.le hsub
  have hμcylinder (J : Finset ι) (S : Set (J → X)) (hS : MeasurableSet S) :
      μ (cylinder J S) = P J S := by
    change (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders hgen.le hsub
      (cylinder J S) = P J S
    rw [AddContent.measure_eq _ _ hgen hsub (cylinder_mem_measurableCylinders J S hS),
      projectiveFamilyContent_cylinder hP hS]
  have hlimit : IsProjectiveLimit (α := fun _ : ι => X) μ P := by
    intro J
    apply Measure.ext
    intro S hS
    rw [Measure.map_apply J.measurable_restrict hS]
    exact hμcylinder J S hS
  exact ⟨μ, hlimit.isProbabilityMeasure, hlimit⟩

end Phi44Eps.Proofs.Noise
