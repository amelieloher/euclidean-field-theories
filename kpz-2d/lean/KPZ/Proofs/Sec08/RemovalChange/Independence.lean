module

public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Foundations.Independence
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence

/-!
# Independence of the removed and retained noise

The independence needed in Section 8.5, with random end points. The exterior of the
middle half is the union of the exterior of the whole interval and its retained subregion.
-/

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace KPZ.Removal

@[instance_reducible, expose]
public def aeEvents {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ B, MeasurableSet[m] B ∧ A =ᵐ[P] B
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, Filter.EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro A ⟨B, hB, he⟩
    exact ⟨Bᶜ, hB.compl, he.compl⟩
  measurableSet_iUnion := by
    intro A h
    choose B hB he using h
    exact ⟨⋃ n, B n, MeasurableSet.iUnion hB, Filter.EventuallyEqSet.countable_iUnion he⟩

public theorem indep_join {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {H B C : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (h : Indep H (B ⊔ C) P) (hBC : Indep B C P) : Indep (H ⊔ B) C P := by
  let S : Set (Set Ω) := {u | ∃ x y, MeasurableSet[H] x ∧ MeasurableSet[B] y ∧ u = x ∩ y}
  have hS : H ⊔ B = generateFrom S := by
    apply le_antisymm
    · refine sup_le (fun x hx => measurableSet_generateFrom ?_) (fun y hy => measurableSet_generateFrom ?_)
      · exact ⟨x, Set.univ, hx, MeasurableSet.univ, (Set.inter_univ _).symm⟩
      · exact ⟨Set.univ, y, MeasurableSet.univ, hy, (Set.univ_inter _).symm⟩
    · apply generateFrom_le
      rintro _ ⟨x, y, hx, hy, rfl⟩
      exact ((show H ≤ H ⊔ B from le_sup_left) x hx).inter
        ((show B ≤ H ⊔ B from le_sup_right) y hy)
  refine IndepSets.indep (sup_le hH hB) hC ?_ (@isPiSystem_measurableSet Ω C)
    hS (@generateFrom_measurableSet Ω C).symm ?_
  · rintro _ ⟨x, y, hx, hy, rfl⟩ _ ⟨z, w, hz, hw, rfl⟩ _
    exact ⟨x ∩ z, y ∩ w, hx.inter hz, hy.inter hw, by ac_rfl⟩
  · intro u c hu hc
    obtain ⟨x, y, hx, hy, rfl⟩ := hu
    change MeasurableSet[C] c at hc
    have hy' : MeasurableSet[B ⊔ C] y := (show B ≤ B ⊔ C from le_sup_left) y hy
    have hc' : MeasurableSet[B ⊔ C] c := (show C ≤ B ⊔ C from le_sup_right) c hc
    simp only [ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
    have h₁ := h.indepSet_of_measurableSet hx (hy'.inter hc')
    have h₂ := hBC.indepSet_of_measurableSet hy hc
    have h₃ := h.indepSet_of_measurableSet hx hy'
    rw [Set.inter_assoc, h₁.measure_inter_eq_mul, h₂.measure_inter_eq_mul, ← mul_assoc,
      ← h₃.measure_inter_eq_mul]

public theorem exterior_ae {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) {J R : Set ℝ} (hJ : MeasurableSet J)
    (hR : MeasurableSet R) (hRJ : R ⊆ J) :
    noiseSigma ξ (Rᶜ ×ˢ Set.univ) ≤ aeEvents P
      (noiseSigma ξ (Jᶜ ×ˢ Set.univ) ⊔ noiseSigma ξ ((J \ R) ×ˢ Set.univ)) := by
  let S : ℕ → Set (ℝ × Plane) := fun n =>
    if n = 0 then Jᶜ ×ˢ Set.univ else (J \ R) ×ˢ Set.univ
  have hS : ∀ n, MeasurableSet (S n) := by
    intro n
    by_cases hn : n = 0
    · simpa only [S, ite_eq_left hn] using hJ.compl.prod MeasurableSet.univ
    · simpa only [S, ite_eq_right hn] using (hJ.diff hR).prod MeasurableSet.univ
  have hU : (⋃ n, S n) = Rᶜ ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true]
    constructor
    · rintro ⟨n, hn⟩
      by_cases hz : n = 0
      · exact fun hp => (show p.1 ∉ J from by simpa [S, hz] using hn) (hRJ hp)
      · exact (show p.1 ∈ J \ R from by simpa [S, hz] using hn).2
    · intro hp
      by_cases hj : p.1 ∈ J
      · exact ⟨1, by simpa [S] using (show p.1 ∈ J \ R from ⟨hj, hp⟩)⟩
      · exact ⟨0, by simpa [S] using hj⟩
  have hgen : (⨆ n, noiseSigma ξ (S n)) ≤ noiseSigma ξ (Jᶜ ×ˢ Set.univ) ⊔ noiseSigma ξ ((J \ R) ×ˢ Set.univ) := by
    refine iSup_le fun n => ?_
    by_cases hn : n = 0
    · simpa only [S, ite_eq_left hn] using
        (le_sup_left : noiseSigma ξ (Jᶜ ×ˢ Set.univ) ≤ noiseSigma ξ (Jᶜ ×ˢ Set.univ) ⊔ noiseSigma ξ ((J \ R) ×ˢ Set.univ))
    · simpa only [S, ite_eq_right hn] using (le_sup_right : noiseSigma ξ ((J \ R) ×ˢ Set.univ) ≤ noiseSigma ξ (Jᶜ ×ˢ Set.univ) ⊔ noiseSigma ξ ((J \ R) ×ˢ Set.univ))
  intro A hA
  rw [← hU] at hA
  obtain ⟨A', hm, he⟩ := Foundations.noiseGeneration l Ω P ξ hξ S hS A hA
  exact ⟨A', hgen _ hm, he⟩

public theorem indep_of_aeEvents {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {H H' C : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hC : C ≤ mΩ) (hae : H ≤ @aeEvents Ω mΩ P H')
    (hind : Indep H' C P) : Indep H C P := by
  rw [indep_iff_forall_indepSet P]
  intro x y hx hy
  apply (indepSet_iff_measure_inter_eq_mul (hH _ hx) (hC _ hy) P).2
  obtain ⟨z, hz, he⟩ := hae x hx
  have hi : x ∩ y =ᵐ[P] z ∩ y := by
    filter_upwards [he] with ω hω
    exact propext (and_congr_left' (Iff.of_eq hω))
  rw [measure_congr hi, measure_congr he]
  exact (hind.indepSet_of_measurableSet hz hy).measure_inter_eq_mul

public theorem indep_split {Ω : Type} [MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (J R : Set ℝ) :
    Indep (noiseSigma ξ ((J \ R) ×ˢ Set.univ)) (noiseSigma ξ (R ×ˢ Set.univ)) P := by
  let slabs : Bool → Set (ℝ × Plane) := fun i =>
    if i then R ×ˢ Set.univ else (J \ R) ×ˢ Set.univ
  have hslabs : Pairwise (fun i j => spaceTimeMeasure l (slabs i ∩ slabs j) = 0) := by
    have hd : ((J \ R) ×ˢ (Set.univ : Set Plane)) ∩ (R ×ˢ Set.univ) = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_sdiff, Set.mem_univ, and_true,
        Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h₁, h₂⟩ => h₁.2 h₂
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · change spaceTimeMeasure l (((J \ R) ×ˢ Set.univ) ∩ (R ×ˢ Set.univ)) = 0
      rw [hd, measure_empty]
    · change spaceTimeMeasure l ((R ×ˢ Set.univ) ∩ ((J \ R) ×ˢ Set.univ)) = 0
      rw [Set.inter_comm, hd, measure_empty]
    · exact (hij rfl).elim
  change Indep (noiseSigma ξ (slabs false)) (noiseSigma ξ (slabs true)) P
  exact (Foundations.noiseIndependence l Ω P ξ hξ slabs hslabs).indep
    (by decide : false ≠ true)

/-- The endpoint law and the retained noise are independent of the middle half. -/
public theorem indep_retained {Ω : Type} [mΩ : MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (ν : Kernel Ω (Plane × Plane)) {J R : Set ℝ} (hJ : MeasurableSet J)
    (hR : MeasurableSet R) (hRJ : R ⊆ J)
    (h : Indep (MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔ noiseSigma ξ (Jᶜ ×ˢ Set.univ))
      (noiseSigma ξ (J ×ˢ Set.univ)) P) :
    Indep (MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔ noiseSigma ξ (Rᶜ ×ˢ Set.univ))
      (noiseSigma ξ (R ×ˢ Set.univ)) P := by
  let E : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => ν ω) inferInstance
  let H := E ⊔ noiseSigma ξ (Jᶜ ×ˢ Set.univ)
  let B := noiseSigma ξ ((J \ R) ×ˢ Set.univ)
  let C := noiseSigma ξ (R ×ˢ Set.univ)
  let _ : MeasurableSpace Ω := mΩ
  have hE : E ≤ mΩ := ν.measurable.comap_le
  have hN := fun S : Set (ℝ × Plane) => Foundations.Regional.noiseSigma_le (R := S) (mΩ := mΩ) hξ
  have hB : B ≤ noiseSigma ξ (J ×ˢ Set.univ) :=
    Foundations.Regional.noiseSigma_mono (Set.prod_mono Set.sdiff_subset (fun _ hp => hp))
  have hC : C ≤ noiseSigma ξ (J ×ˢ Set.univ) :=
    Foundations.Regional.noiseSigma_mono (Set.prod_mono hRJ (fun _ hp => hp))
  have hBC : Indep B C P := indep_split hξ J R
  have hind := indep_join (sup_le hE (hN _)) (hN _) (hN _)
    (indep_of_indep_of_le_right h (sup_le hB hC)) hBC
  have hae : E ⊔ noiseSigma ξ (Rᶜ ×ˢ Set.univ) ≤ aeEvents P (H ⊔ B) := by
    refine sup_le (fun A hA => ⟨A, (show E ≤ H ⊔ B from le_sup_left.trans le_sup_left) A hA, Filter.EventuallyEq.rfl⟩) ?_
    intro A hA
    obtain ⟨A', hm, he⟩ := exterior_ae hξ hJ hR hRJ A hA
    exact ⟨A', (sup_le (le_sup_right.trans le_sup_left) le_sup_right : _ ≤ H ⊔ B) A' hm, he⟩
  exact indep_of_aeEvents (sup_le hE (hN _)) (hN _) hae hind

end KPZ.Removal
