module

public import KPZ.Statements.Foundations.DisjointOccurrence
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The fixed-certificate inequality from Reimer's cube inequality

Two independent product samples yield a cube by choosing one of the two values at each
coordinate. Coordinate swaps preserve the law of the pair, even when the two values agree.

The measure-preserving regrouping for varying coordinate spaces follows Mathlib's
`MeasureTheory.measurePreserving_arrowProdEquivProdArrow`.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations

private theorem sum_indicator_one_eq_ncard {X : Type*} [Fintype X] (s : Set X) :
    (∑ x, s.indicator (1 : X → ℝ≥0∞) x) = (s.ncard : ℝ≥0∞) := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  congr 1
  congr 1
  ext x
  simp

private theorem cube_certificates_le {n : ℕ} {ι J : Type*} {X : ι → Type*}
    (h : ReimerCube.Stmt) (e : Fin n ≃ ι) (S : J → Finset ι) (A : J → Set (∀ i, X i))
    (hA : ∀ j x y, (∀ i ∈ S j, y i = x i) → x ∈ A j → y ∈ A j)
    (z : ∀ i, X i × X i) :
    let pick := fun (b : Fin n → Bool) i => if b (e.symm i) then (z i).2 else (z i).1
    {b | ∃ j k, Disjoint (S j) (S k) ∧ pick b ∈ A j ∧ pick b ∈ A k}.ncard ≤
      {b | pick b ∈ ⋃ j, A j ∧ pick (fun i => !b i) ∈ ⋃ j, A j}.ncard := by
  classical
  dsimp only
  let pick := fun (b : Fin n → Bool) i => if b (e.symm i) then (z i).2 else (z i).1
  let U : Set (Fin n → Bool) := pick ⁻¹' (⋃ j, A j)
  change _ ≤ {b | b ∈ U ∧ (fun i => !b i) ∈ U}.ncard
  refine le_trans (Set.ncard_le_ncard ?_) (h n U U)
  rintro b ⟨j, k, hd, hj, hk⟩
  refine ⟨{i | e i ∈ S j}, ?_, ?_⟩
  · intro c hc
    exact mem_iUnion.2 ⟨j, hA j (pick b) (pick c) (fun i hi => by
      have hi' : e.symm i ∈ {l | e l ∈ S j} := by simpa using hi
      simp only [pick, hc _ hi']) hj⟩
  · intro c hc
    exact mem_iUnion.2 ⟨k, hA k (pick b) (pick c) (fun i hi => by
      have hi' : e.symm i ∉ {l | e l ∈ S j} := by
        simpa using (fun hj' => Finset.disjoint_left.mp hd hj' hi : i ∉ S j)
      simp only [pick, hc _ hi']) hk⟩

private theorem lintegral_sum_preimage_indicators {W Y B : Type*}
    [MeasurableSpace W] [MeasurableSpace Y] [Fintype B] {μ : Measure W} {ν : Measure Y}
    (T : B → W → Y) (hT : ∀ b, MeasurePreserving (T b) μ ν) {E : Set Y}
    (hE : MeasurableSet E) :
    (∫⁻ z, ∑ b, (T b ⁻¹' E).indicator (1 : W → ℝ≥0∞) z ∂μ) =
      (Fintype.card B : ℝ≥0∞) * ν E := by
  have hm (b : B) : Measurable ((T b ⁻¹' E).indicator (1 : W → ℝ≥0∞)) :=
    measurable_const.indicator (hE.preimage (hT b).measurable)
  rw [lintegral_finsetSum Finset.univ (fun b _ => hm b)]
  have he (b : B) : (∫⁻ z, (T b ⁻¹' E).indicator 1 z ∂μ) = ν E := by
    rw [lintegral_indicator_one (hE.preimage (hT b).measurable), (hT b).measure_preimage hE.nullMeasurableSet]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem measurable_disjoint_events {Y ι J : Type*} [MeasurableSpace Y] [Finite J]
    (S : J → Finset ι) (A : J → Set Y) (hm : ∀ j, MeasurableSet (A j)) :
    MeasurableSet {x | ∃ j k, Disjoint (S j) (S k) ∧ x ∈ A j ∧ x ∈ A k} := by
  have he : {x | ∃ j k, Disjoint (S j) (S k) ∧ x ∈ A j ∧ x ∈ A k} =
      ⋃ (j : J) (k : J) (_ : Disjoint (S j) (S k)), A j ∩ A k := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨j, k, hd, hj, hk⟩
      exact ⟨j, k, hd, hj, hk⟩
    · rintro ⟨j, k, hd, hj, hk⟩
      exact ⟨j, k, hd, hj, hk⟩
  rw [he]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => (hm j).inter (hm k)

private theorem unpair_measurePreserving {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun (z : ∀ i, X i × X i) => (fun i => (z i).1, fun i => (z i).2))
      (Measure.pi fun i => (μ i).prod (μ i)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  let unpair (z : ∀ i, X i × X i) := (fun i => (z i).1, fun i => (z i).2)
  have hu : Measurable unpair :=
    (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))
  refine ⟨hu, ?_⟩
  refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi fun i ↦ (μ i).toFiniteSpanningSetsIn)) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi (fun i ↦ (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi (fun i ↦ (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
  · rintro _ ⟨s, ⟨s, hs, rfl⟩, t, ⟨t, ht, rfl⟩, rfl⟩
    rw [Measure.map_apply hu ((MeasurableSet.univ_pi (mem_univ_pi.mp hs)).prod
      (MeasurableSet.univ_pi (mem_univ_pi.mp ht)))]
    rw [show unpair ⁻¹' (univ.pi s ×ˢ univ.pi t) =
        univ.pi (fun i => s i ×ˢ t i) by
      ext z
      simp only [unpair, mem_preimage, mem_prod, mem_univ_pi, forall_and]]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

private theorem disjoint_events_product {ι J : Type*} [Fintype ι] [Finite J]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (h : ReimerCube.Stmt) (S : J → Finset ι) (A : J → Set (∀ i, X i))
    (hm : ∀ j, MeasurableSet (A j))
    (hA : ∀ j x y, (∀ i ∈ S j, y i = x i) → x ∈ A j → y ∈ A j) :
    Measure.pi μ {x | ∃ j k, Disjoint (S j) (S k) ∧ x ∈ A j ∧ x ∈ A k} ≤
      (Measure.pi μ (⋃ j, A j)) ^ (2 : ℕ) := by
  classical
  let e := (Fintype.equivFin ι).symm
  let B := Fin (Fintype.card ι) → Bool
  let D : Set (∀ i, X i) := {x | ∃ j k, Disjoint (S j) (S k) ∧ x ∈ A j ∧ x ∈ A k}
  let U := ⋃ j, A j
  have hD : MeasurableSet D := measurable_disjoint_events S A hm
  have hU : MeasurableSet U := MeasurableSet.iUnion hm
  let Q := Measure.pi fun i => (μ i).prod (μ i)
  let pick (b : B) (z : ∀ i, X i × X i) (i : ι) :=
    if b (e.symm i) then (z i).2 else (z i).1
  let pair (b : B) (z : ∀ i, X i × X i) := (pick b z, pick (fun i => !b i) z)
  have hp (b : B) : MeasurePreserving (pair b) Q ((Measure.pi μ).prod (Measure.pi μ)) := by
    let swap (i : ι) (x : X i × X i) := if b (e.symm i) then x.swap else x
    have hs (i : ι) : MeasurePreserving (swap i) ((μ i).prod (μ i)) ((μ i).prod (μ i)) := by
      unfold swap
      split
      · exact Measure.measurePreserving_swap
      · exact MeasurePreserving.id _
    convert (unpair_measurePreserving μ).comp
      (measurePreserving_pi _ _ hs) using 1
    funext z
    apply Prod.ext
    · funext i
      cases hb : b (e.symm i) <;> simp [pair, pick, swap, hb]
    · funext i
      cases hb : b (e.symm i) <;> simp [pair, pick, swap, hb]
  have hf (b : B) : MeasurePreserving (pick b) Q (Measure.pi μ) :=
    (measurePreserving_fst (ν := Measure.pi μ)).comp (hp b)
  have hsum : (Fintype.card B : ℝ≥0∞) * Measure.pi μ D ≤
      (Fintype.card B : ℝ≥0∞) * ((Measure.pi μ).prod (Measure.pi μ)) (U ×ˢ U) := by
    rw [← lintegral_sum_preimage_indicators pick hf hD,
      ← lintegral_sum_preimage_indicators pair hp (hU.prod hU)]
    apply lintegral_mono
    intro z
    calc
      _ = ∑ b : B, ((fun c => pick c z) ⁻¹' D).indicator 1 b := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
      _ ≤ ∑ b : B, ((fun c => pair c z) ⁻¹' (U ×ˢ U)).indicator 1 b := by
        rw [sum_indicator_one_eq_ncard, sum_indicator_one_eq_ncard, Nat.cast_le]
        exact cube_certificates_le h e S A hA z
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b _
        simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
  have hpos : (Fintype.card B : ℝ≥0∞) ≠ 0 := by
    have : Nonempty B := ⟨fun _ => false⟩
    exact_mod_cast Fintype.card_ne_zero
  have hfin : (Fintype.card B : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hle := (ENNReal.mul_le_mul_iff_right hpos hfin).mp hsum
  simpa only [Measure.prod_prod, pow_two] using hle

private theorem disjoint_events_of_coordinates {Ω ι J : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [Fintype ι] [Finite J]
    {X : ι → Type} [mX : ∀ i, MeasurableSpace (X i)]
    (f : Ω → ∀ i, X i) (m : ι → MeasurableSpace Ω)
    (hfm : ∀ i, (mX i).comap (fun ω => f ω i) = m i)
    (hm : ∀ i, m i ≤ mΩ) (hi : iIndep m P) (h : ReimerCube.Stmt)
    (S : J → Finset ι) (A : J → Set Ω)
    (hA : ∀ j, MeasurableSet[⨆ i : S j, m i] (A j)) :
    P {ω | ∃ j k, Disjoint (S j) (S k) ∧ ω ∈ A j ∧ ω ∈ A k} ≤
      (P (⋃ j, A j)) ^ (2 : ℕ) := by
  classical
  have hf' (i : ι) : Measurable (fun ω => f ω i) :=
    Measurable.of_comap_le (hfm i ▸ hm i)
  have hf : Measurable f := measurable_pi_iff.mpr hf'
  let μ (i : ι) := P.map (fun ω => f ω i)
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    inferInstanceAs (IsProbabilityMeasure (P.map (fun ω => f ω i)))
  have hind : iIndepFun (fun i ω => f ω i) P := by
    rw [iIndepFun_iff_iIndep]
    simpa only [hfm] using hi
  have hmap : P.map f = Measure.pi μ := hind.map_fun_eq_pi_map fun i => (hf' i).aemeasurable
  have hrep (j : J) : ∃ C : Set (∀ i : S j, X i), MeasurableSet C ∧
      (fun ω (i : S j) => f ω i) ⁻¹' C = A j := by
    apply MeasurableSpace.measurableSet_comap.mp
    rw [MeasurableSpace.comap_process_pi (fun (i : S j) ω => f ω i)]
    change MeasurableSet[⨆ i : S j, (mX i).comap (fun ω => f ω i)] (A j)
    rw [iSup_congr fun i : S j => hfm (i : ι)]
    exact hA j
  choose C hC hpre using hrep
  let A' (j : J) := (fun (x : ∀ i, X i) (i : S j) => x i) ⁻¹' C j
  have hm' (j : J) : MeasurableSet (A' j) :=
    (hC j).preimage (measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ι))
  have hcert (j : J) (x y : ∀ i, X i) (he : ∀ i ∈ S j, y i = x i) (hx : x ∈ A' j) :
      y ∈ A' j := by
    change (fun (i : S j) => y i) ∈ C j
    rw [show (fun (i : S j) => y i) = (fun (i : S j) => x i) from funext fun i => he i i.2]
    exact hx
  let D' : Set (∀ i, X i) := {x | ∃ j k, Disjoint (S j) (S k) ∧ x ∈ A' j ∧ x ∈ A' k}
  have hD' : MeasurableSet D' := measurable_disjoint_events S A' hm'
  have hmem (j : J) (ω : Ω) : f ω ∈ A' j ↔ ω ∈ A j := by
    rw [← hpre j]
    rfl
  have hD : f ⁻¹' D' = {ω | ∃ j k, Disjoint (S j) (S k) ∧ ω ∈ A j ∧ ω ∈ A k} := by
    ext ω
    change (∃ j k, Disjoint (S j) (S k) ∧ f ω ∈ A' j ∧ f ω ∈ A' k) ↔ _
    simp only [hmem, Set.mem_ofPred_eq]
  have hU : f ⁻¹' (⋃ j, A' j) = ⋃ j, A j := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, hmem]
  rw [← hD, ← hU, ← Measure.map_apply hf hD', ← Measure.map_apply hf (MeasurableSet.iUnion hm'),
    hmap]
  exact disjoint_events_product μ h S A' hm' hcert

public theorem disjointEventsSquare_of (h : ReimerCube.Stmt) : DisjointEventsSquare.Stmt := by
  intro Ω mΩ P hP ι J hι hJ m hm hi S A hA
  exact @disjoint_events_of_coordinates Ω ι J mΩ P hP (Fintype.ofFinite ι) hJ
    (fun _ => Ω) m (fun ω _ => ω) m (fun _ => MeasurableSpace.comap_id) hm hi h S A hA

end KPZ.Foundations
