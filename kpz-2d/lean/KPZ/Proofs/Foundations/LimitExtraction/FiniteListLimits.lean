module

/-
Parts adapted from https://github.com/scottnarmstrong/Critical2DKPZ.
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import KPZ.Statements.Foundations.LimitExtraction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Subsequence extraction and realization of the laws at every finite list.
The extension argument is adapted from `exists_isProjectiveLimit_polish` and the lemmas on
compactness and content of cylinders in https://github.com/scottnarmstrong/Critical2DKPZ. -/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace KPZ.Foundations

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
private theorem exists_isProjectiveLimit_polish {ι X : Type*} [TopologicalSpace X] [PolishSpace X]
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

private theorem tight_coordinate_product {F E : Type*} [Countable F] [TopologicalSpace E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Y : ∀ n, Ω n → F → E) (hm : ∀ n i, Measurable (fun ω => Y n ω i))
    (ht : ∀ i, IsTightMeasureSet (range fun n => (P n).map (fun ω => Y n ω i))) :
    IsTightMeasureSet (range fun n => (P n).map (Y n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨b, hb, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' F
  have hc (i : F) : ∃ K : Set E, IsCompact K ∧
      ∀ n, (P n).map (fun ω => Y n ω i) Kᶜ ≤ b i := by
    obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (ht i) _ (hb i)
    exact ⟨K, hK, fun n => h _ ⟨n, rfl⟩⟩
  choose K hK hmass using hc
  refine ⟨univ.pi K, ?_, ?_⟩
  · convert isCompact_pi_infinite hK using 1
    ext x
    simp
  · rintro _ ⟨n, rfl⟩
    have hY : Measurable (Y n) := Measurable.of_eval (hm n)
    have heq : (univ.pi K)ᶜ = ⋃ i, (fun x : F → E => x i) ⁻¹' (K i)ᶜ := by
      ext x
      simp
    rw [heq]
    calc
      _ ≤ ∑' i, (P n).map (Y n) ((fun x => x i) ⁻¹' (K i)ᶜ) := measure_iUnion_le _
      _ ≤ ∑' i, b i := by
        apply ENNReal.tsum_le_tsum
        intro i
        have hk : MeasurableSet (K i)ᶜ := (hK i).isClosed.measurableSet.compl
        rw [Measure.map_apply hY ((measurable_pi_apply i) hk)]
        change P n ((fun ω => Y n ω i) ⁻¹' (K i)ᶜ) ≤ b i
        rw [← Measure.map_apply (hm n i) hk]
        exact hmass i n
      _ ≤ ε := hsum.le

private theorem compact_closure_laws {A : Type*} [TopologicalSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (L : ℕ → ProbabilityMeasure A)
    (ht : IsTightMeasureSet (range fun n => (L n : Measure A))) :
    IsCompact (closure (range L)) := by
  apply isCompact_closure_of_isTightMeasureSet
  convert ht using 1
  ext μ
  simp only [mem_ofPred_eq, mem_range]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨L n, ⟨n, rfl⟩, rfl⟩

private theorem test_difference_le {F E : Type*} [Fintype F] [MetricSpace E]
    {f : (F → E) → ℝ} {C : ℝ} {L : ℝ≥0} (hC : ∀ x y, dist (f x) (f y) ≤ C)
    (hL : LipschitzWith L f) (x y : F → E) :
    dist (f x) (f y) ≤ (max C (L : ℝ)) * ∑ i, min 1 (dist (x i) (y i)) := by
  classical
  have hs (i : F) : min 1 (dist (x i) (y i)) ≤ ∑ i, min 1 (dist (x i) (y i)) :=
    Finset.single_le_sum (fun j _ => le_min zero_le_one dist_nonneg) (Finset.mem_univ i)
  by_cases h : ∃ i, 1 ≤ dist (x i) (y i)
  · obtain ⟨i, hi⟩ := h
    have hsum : 1 ≤ ∑ i, min 1 (dist (x i) (y i)) := by
      calc
        1 = min 1 (dist (x i) (y i)) := (min_eq_left hi).symm
        _ ≤ _ := hs i
    exact (hC x y).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (le_trans L.coe_nonneg (le_max_right _ _)) hsum))
  · push Not at h
    have hsum : 0 ≤ ∑ i, min 1 (dist (x i) (y i)) :=
      Finset.sum_nonneg fun _ _ => le_min zero_le_one dist_nonneg
    have hxy := (dist_pi_le_iff hsum).mpr fun i =>
      calc
        dist (x i) (y i) = min 1 (dist (x i) (y i)) := (min_eq_right (h i).le).symm
        _ ≤ _ := hs i
    exact (hL.dist_le_mul_of_le hxy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum)

private theorem integral_test_difference_le {F E Ω : Type*} [Fintype F] [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {U V : Ω → F → E} (hU : Measurable U) (hV : Measurable V)
    {f : (F → E) → ℝ} {C : ℝ} {L : ℝ≥0} (hC : ∀ x y, dist (f x) (f y) ≤ C)
    (hL : LipschitzWith L f) :
    dist (∫ ω, f (U ω) ∂P) (∫ ω, f (V ω) ∂P) ≤
      max C (L : ℝ) * ∑ i, (∫ ω, min 1 (dist (U ω i) (V ω i)) ∂P) := by
  let g : (F → E) →ᵇ ℝ := ⟨⟨f, hL.continuous⟩, ⟨C, hC⟩⟩
  have hi {W : Ω → F → E} (hW : Measurable W) : Integrable (fun ω => f (W ω)) P :=
    (g.integrable (P.map W)).comp_measurable hW
  let c (i : F) (ω : Ω) := min 1 (dist (U ω i) (V ω i))
  have hc (i : F) : Integrable (c i) P := by
    have hm : Measurable (c i) := measurable_const.min
      (((measurable_pi_apply i).comp hU).dist ((measurable_pi_apply i).comp hV))
    exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one dist_nonneg)]
        exact min_le_left _ _)
  rw [Real.dist_eq, ← integral_sub (hi hU) (hi hV), ← integral_finsetSum _ (fun i _ => hc i),
    ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono ((hi hU).sub (hi hV)).abs
      ((integrable_finsetSum _ (fun i _ => hc i)).const_mul _)
      (fun ω => by simpa only [Real.dist_eq] using test_difference_le hC hL (U ω) (V ω)))

private theorem law_pushforward {A B Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → A}
    (hX : Measurable X) {f : A → B} (hf : Measurable f) :
    ProbabilityMeasure.map (⟨P.map X, inferInstance⟩ : ProbabilityMeasure A) f =
      (⟨P.map (f ∘ X), inferInstance⟩ :
        ProbabilityMeasure B) := by
  apply Subtype.ext
  exact Measure.map_map hf hX

public theorem finiteListLimits : FiniteListLimits.Stmt := by
  classical
  intro ι E _ _ _ _ _ Ω _ P _ X hX ht D hD happ
  have : Countable D := hD
  let Q (n : ℕ) (ω : Ω n) (i : D) : E := X n ω i
  have hQ (n : ℕ) : Measurable (Q n) := Measurable.of_eval (fun i => hX n i)
  let lawD (n : ℕ) : ProbabilityMeasure (D → E) :=
    ⟨(P n).map (Q n), inferInstance⟩
  have hDc : IsCompact (closure (range lawD)) :=
    compact_closure_laws lawD (tight_coordinate_product P Q (fun n i => hX n i) (fun i => ht i))
  obtain ⟨μD, _, φ, hφ, hlimD⟩ := hDc.isSeqCompact (fun n => subset_closure (mem_range_self n))
  let law (J : Finset ι) (n : ℕ) : ProbabilityMeasure (J → E) :=
    ⟨(P (φ n)).map (fun ω (i : J) => X (φ n) ω i),
      inferInstance⟩
  have hfinite (J : Finset ι) : ∃ μJ, Tendsto (law J) atTop (𝓝 μJ) := by
    let U (n : ℕ) (ω : Ω (φ n)) (i : J) := X (φ n) ω i
    have hU (n : ℕ) : Measurable (U n) := Measurable.of_eval (fun i => hX (φ n) i)
    have htail (i : J) : IsTightMeasureSet
        (range fun n => (P (φ n)).map (fun ω => X (φ n) ω (i : ι))) :=
      (ht i).subset (by rintro _ ⟨n, rfl⟩; exact ⟨φ n, rfl⟩)
    have hc : IsCompact (closure (range (law J))) := compact_closure_laws (law J)
      (tight_coordinate_product (fun n => P (φ n)) U (fun n i => hX (φ n) i) htail)
    obtain ⟨μJ, _, ψ, hψ, hlimJ⟩ := hc.isSeqCompact (fun n => subset_closure (mem_range_self n))
    refine ⟨μJ, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
    intro f ⟨C, hC⟩ ⟨L, hL⟩
    let A (n : ℕ) := ∫ ω, f (U n ω) ∂P (φ n)
    have hA (n : ℕ) : (∫ v, f v ∂(law J n : Measure (J → E))) = A n :=
      integral_map (hU n).aemeasurable hL.continuous.measurable.aestronglyMeasurable
    simp only [hA]
    have hsub := tendsto_iff_forall_lipschitz_integral_tendsto.mp hlimJ f ⟨C, hC⟩ ⟨L, hL⟩
    change Tendsto (fun n => ∫ v, f v ∂(law J (ψ n) : Measure (J → E))) atTop _ at hsub
    simp only [hA] at hsub
    apply tendsto_nhds_of_cauchySeq_of_subseq (u := A) _ hψ.tendsto_atTop hsub
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    choose j hj using fun i : J => happ (i : ι)
    let B : ℝ := max C (L : ℝ)
    have hB : 0 ≤ B := L.coe_nonneg.trans (le_max_right _ _)
    let η : ℝ := ε / (4 * (B + 1) * ((Fintype.card J : ℝ) + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨a, ha⟩ := ((eventually_all_finite (finite_univ : (univ : Set J).Finite)).mpr
      (fun i _ => hj i η hη)).exists
    let proj (z : D → E) (i : J) := z (j i a)
    have hproj : Continuous proj := continuous_pi fun i => continuous_apply (j i a)
    let V (n : ℕ) (ω : Ω (φ n)) (i : J) := X (φ n) ω (j i a)
    have hV (n : ℕ) : Measurable (V n) := Measurable.of_eval (fun i => hX (φ n) (j i a))
    have hsmall : ∀ᶠ n in atTop, ∀ i : J,
        (∫ ω, min 1 (dist (U n ω i) (V n ω i)) ∂P (φ n)) ≤ η := by
      have he := (eventually_all_finite (finite_univ : (univ : Set J).Finite)).mpr
        (fun i _ => hφ.tendsto_atTop.eventually (ha i (mem_univ i)))
      exact he.mono (fun _ hn i => hn i (mem_univ i))
    have happly : Tendsto (fun n => (lawD (φ n)).map proj) atTop (𝓝 (μD.map proj)) :=
      (ProbabilityMeasure.continuous_map hproj).continuousAt.tendsto.comp hlimD
    have hmap (n : ℕ) : (∫ v, f v ∂((lawD (φ n)).map proj : Measure (J → E))) =
        ∫ ω, f (V n ω) ∂P (φ n) := by
      change (∫ v, f v ∂(ProbabilityMeasure.map
        (⟨(P (φ n)).map (Q (φ n)), inferInstance⟩ : ProbabilityMeasure (D → E)) proj :
        Measure (J → E))) = _
      rw [law_pushforward (P (φ n)) (hQ (φ n)) hproj.measurable]
      exact integral_map (hV n).aemeasurable hL.continuous.measurable.aestronglyMeasurable
    have htest := tendsto_iff_forall_lipschitz_integral_tendsto.mp happly f ⟨C, hC⟩ ⟨L, hL⟩
    simp only [hmap] at htest
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hsmall.and (Metric.tendsto_nhds.mp htest (ε / 4) (by positivity)))
    have herror (n : ℕ) (hn : N ≤ n) :
        dist (A n) (∫ ω, f (V n ω) ∂P (φ n)) ≤ ε / 4 := by
      calc
        _ ≤ B * ∑ i : J, (∫ ω, min 1 (dist (U n ω i) (V n ω i)) ∂P (φ n)) :=
          integral_test_difference_le (P (φ n)) (hU n) (hV n) hC hL
        _ ≤ B * ((Fintype.card J : ℝ) * η) := by
          apply mul_le_mul_of_nonneg_left _ hB
          simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
            (Finset.sum_le_sum (fun i _ => (hN n hn).1 i) : (∑ i : J, _) ≤ ∑ _i : J, η)
        _ ≤ ε / 4 := by
          have hd : 0 < (4 : ℝ) * (B + 1) * ((Fintype.card J : ℝ) + 1) := by positivity
          dsimp [η]
          rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hd]
          nlinarith [mul_nonneg hB hε.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card J)) hε.le]
    refine ⟨N, fun m hm n hn => ?_⟩
    let z := ∫ v, f v ∂(μD.map proj : Measure (J → E))
    have hm' := (dist_triangle (A m) (∫ ω, f (V m ω) ∂P (φ m)) z).trans_lt
      (add_lt_add_of_le_of_lt (herror m hm) (hN m hm).2)
    have hn' := (dist_triangle (A n) (∫ ω, f (V n ω) ∂P (φ n)) z).trans_lt
      (add_lt_add_of_le_of_lt (herror n hn) (hN n hn).2)
    exact (dist_triangle (A m) z (A n)).trans_lt (by rw [dist_comm z]; linarith)
  choose μ hμ using hfinite
  let family (J : Finset ι) : Measure (J → E) := μ J
  have (J : Finset ι) : IsProbabilityMeasure (family J) := (μ J).property
  have hfamily : IsProjectiveMeasureFamily (α := fun _ : ι => E) family := by
    intro I J hJI
    have hp : Continuous (Finset.restrict₂ (π := fun _ : ι => E) hJI) :=
      continuous_pi fun i => continuous_apply _
    have hl := (ProbabilityMeasure.continuous_map hp).continuousAt.tendsto.comp (hμ I)
    have he (n : ℕ) : (law I n).map (Finset.restrict₂ (π := fun _ : ι => E) hJI) = law J n :=
      law_pushforward (P (φ n)) (Measurable.of_eval (fun i : I => hX (φ n) i)) hp.measurable
    change Tendsto (fun n => (law I n).map (Finset.restrict₂ (π := fun _ : ι => E) hJI)) atTop _ at hl
    simp only [he] at hl
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique (hμ J) hl)
  obtain ⟨ν, hν, hlim⟩ := exists_isProjectiveLimit_polish family hfamily
  refine ⟨φ, hφ, ν, hν, fun k i => ?_⟩
  let J := Finset.univ.image i
  let idx (j : Fin k) : J := ⟨i j, Finset.mem_image_of_mem i (Finset.mem_univ j)⟩
  let proj (x : J → E) (j : Fin k) := x (idx j)
  have hp : Continuous proj := continuous_pi fun j => continuous_apply (idx j)
  refine ⟨fun n => (Measurable.of_eval (fun j => hX (φ n) (i j))).aemeasurable,
    (Measurable.of_eval (fun j => measurable_pi_apply (i j))).aemeasurable, ?_⟩
  have hl := (ProbabilityMeasure.continuous_map hp).continuousAt.tendsto.comp (hμ J)
  have he (n : ℕ) : (law J n).map proj =
      (⟨(P (φ n)).map (fun ω j => X (φ n) ω (i j)), inferInstance⟩ :
        ProbabilityMeasure (Fin k → E)) :=
    law_pushforward (P (φ n)) (Measurable.of_eval (fun j : J => hX (φ n) j)) hp.measurable
  have htarget : (μ J).map proj =
      (⟨ν.map (fun ω j => ω (i j)), inferInstance⟩ : ProbabilityMeasure (Fin k → E)) := by
    apply Subtype.ext
    change (family J).map proj = ν.map (proj ∘ J.restrict)
    rw [← hlim J, Measure.map_map hp.measurable J.measurable_restrict]
  change Tendsto (fun n => (law J n).map proj) atTop (𝓝 ((μ J).map proj)) at hl
  simpa only [he, htarget] using hl

end KPZ.Foundations
