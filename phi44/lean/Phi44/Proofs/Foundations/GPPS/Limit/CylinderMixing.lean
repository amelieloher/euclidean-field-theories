module

public import Phi44.Proofs.Foundations.GPPS.Limit.CylinderPartition
import Mathlib.Data.Finsupp.Encodable

/-! # From exact assignments to mixing on current cylinders -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Function

namespace Phi44.Proofs.GPPSLimit

open GPPS

private theorem shifts_preserve_support (a : Site) {q : TangledPair Site}
    (h : HasLatticeSupport q) : HasLatticeSupport (shiftTangled a q) := by
  intro e he
  change q.1.1 (moveEdge a e) ≠ 0 ∨ q.1.2 (moveEdge a e) ≠ 0 at he
  obtain ⟨x, k, hk⟩ := h _ he
  refine ⟨x - a, k, (moveEdge_neg a e).symm.trans ?_⟩
  rw [hk]
  exact (positiveBond_shift (-a) (x,k)).symm

private theorem partitionAtom_shift_invariant
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) {E : Finset (Site × Fin 4)} {S : Finset Site}
    (hS : ∀ x ∈ S, latticeIncident x ⊆ E.image positiveBond)
    (i : ObservationIndex E S) (a : Site) :
    P (shiftTangled a ⁻¹' partitionAtom i) = P (partitionAtom i) := by
  apply observed_atoms_shift_invariant he hm hext hfkg hGG hf hg lam hγ hρ hP E i.1.property i.2.1.property S hS
  intro x hx
  simp only [codeObservation, dite_eq_left hx]
  exact measurableSet_singleton _

public theorem mixed_limit_invariant
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) (a : Site) : P.map (shiftTangled a) = P := by
  let : IsProbabilityMeasure P := hP.1
  let Q := P.map (shiftTangled a)
  have ha := measurable_shift_tangled a
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  apply measure_eq_of_current_cylinders Q P
  intro C _ hc
  obtain ⟨E, S, hS, I, hI⟩ := cylinder_partition hc
  let A (i : ObservationIndex E S) := partitionAtom i
  have hmA (i : ObservationIndex E S) := partitionAtom_measurable i
  have hd := partitionAtom_disjoint E S
  have eqA (i : ObservationIndex E S) : Q (A i) = P (A i) := by
    change P.map (shiftTangled a) (A i) = _
    rw [Measure.map_apply ha (hmA i)]
    exact partitionAtom_shift_invariant he hm hext hfkg hGG hf hg lam hγ hρ hP hS i a
  have hcoverP : ∀ᵐ q ∂P, ∃ i, q ∈ A i := partitionAtom_cover hP E S
  have hcoverQ : ∀ᵐ q ∂Q, ∃ i, q ∈ A i := by
    have hu : P (⋃ i, A i) = P Set.univ := measure_congr (by
      filter_upwards [hcoverP] with q hq
      exact propext ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_iUnion.mpr hq⟩)
    have hq : Q (⋃ i, A i) = 1 := calc
      _ = ∑' i, Q (A i) := measure_iUnion hd hmA
      _ = ∑' i, P (A i) := tsum_congr eqA
      _ = P (⋃ i, A i) := (measure_iUnion hd hmA).symm
      _ = 1 := hu.trans measure_univ
    have H : ∀ᵐ q ∂Q, q ∈ ⋃ i, A i :=
      (mem_ae_iff_prob_eq_one (μ := Q) (MeasurableSet.iUnion hmA)).mpr hq
    exact H.mono fun _ h => Set.mem_iUnion.mp h
  have hsQ : ∀ᵐ q ∂Q, HasLatticeSupport q := by
    have hmeas : MeasurableSet {q : TangledPair Site | HasLatticeSupport q} := by
      have hh : {q : TangledPair Site | HasLatticeSupport q} =
          ⋂ e : Edge (Option Site), {q : TangledPair Site |
            q.1.1 e = 0 ∧ q.1.2 e = 0 ∨ ∃ (x : Site) (k : Fin 4), e = positiveBond (x,k)} := by
        ext q
        simp only [HasLatticeSupport, Set.mem_ofPred_eq, Set.mem_iInter, positiveBond]
        exact forall_congr' fun e => by tauto
      rw [hh]
      refine MeasurableSet.iInter fun e => ?_
      by_cases h : ∃ (x : Site) (k : Fin 4), e = positiveBond (x,k)
      · simp [h]
      · simp only [h, or_false]
        exact (((measurable_pi_apply e).comp (measurable_fst.comp measurable_fst))
          (measurableSet_singleton 0)).inter (((measurable_pi_apply e).comp
            (measurable_snd.comp measurable_fst)) (measurableSet_singleton 0))
    exact (ae_map_iff ha.aemeasurable hmeas).2 ((mixed_limit_lattice_support hP).mono
      fun _ h => shifts_preserve_support a h)
  have HP : C =ᵐ[P] ⋃ i : I, A i := by
    filter_upwards [mixed_limit_lattice_support hP, hcoverP] with q hs hcover
    exact propext (hI q hs hcover)
  have HQ : C =ᵐ[Q] ⋃ i : I, A i := by
    filter_upwards [hsQ, hcoverQ] with q hs hcover
    exact propext (hI q hs hcover)
  have hdI : Pairwise (Disjoint on fun i : I => A i.val) := fun i j h =>
    hd (fun H => h (Subtype.ext H))
  rw [measure_congr HP, measure_congr HQ, measure_iUnion hdI (fun i => hmA i.val),
    measure_iUnion hdI (fun i => hmA i.val)]
  exact tsum_congr fun i => eqA i.val

private theorem eventual_cylinder_lower
    {g lam : ℝ} {ρ : TanglingFamily} {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) (hInv : ∀ a, P.map (shiftTangled a) = P)
    (hAtom : ∀ (E F : Finset (Site × Fin 4)) (S U : Finset Site),
      (∀ x ∈ S, latticeIncident x ⊆ E.image positiveBond) →
      (∀ x ∈ U, latticeIncident x ⊆ F.image positiveBond) →
      ∀ (i : ObservationIndex E S) (j : ObservationIndex F U),
        Tendsto (fun a : Site => P (partitionAtom i ∩ shiftTangled a ⁻¹' partitionAtom j))
          cofinite (𝓝 (P (partitionAtom i) * P (partitionAtom j))))
    {C D : Set (TangledPair Site)} (hc : IsCurrentCylinder C) (hd : IsCurrentCylinder D)
    {b : ℝ≥0∞} (hb : b < P C * P D) :
    ∀ᶠ a : Site in cofinite, b < P (C ∩ shiftTangled a ⁻¹' D) := by
  classical
  obtain ⟨E, S, hS, I, hI⟩ := cylinder_partition hc
  obtain ⟨F, U, hU, J, hJ⟩ := cylinder_partition hd
  let A (i : I) := partitionAtom i.val
  let B (j : J) := partitionAtom j.val
  have hc' : C =ᵐ[P] ⋃ i, A i := by
    filter_upwards [mixed_limit_lattice_support hP, partitionAtom_cover hP E S] with q hq hcov
    exact propext (hI q hq hcov)
  have hd' : D =ᵐ[P] ⋃ j, B j := by
    filter_upwards [mixed_limit_lattice_support hP, partitionAtom_cover hP F U] with q hq hcov
    exact propext (hJ q hq hcov)
  have hAi : Pairwise (Disjoint on A) := fun i j h =>
    partitionAtom_disjoint E S (fun H => h (Subtype.ext H))
  have hBi : Pairwise (Disjoint on B) := fun i j h =>
    partitionAtom_disjoint F U (fun H => h (Subtype.ext H))
  have hA (i : I) : MeasurableSet (A i) := partitionAtom_measurable i.val
  have hB (j : J) : MeasurableSet (B j) := partitionAtom_measurable j.val
  have hsum : (∑' ij : I × J, P (A ij.1) * P (B ij.2)) = P C * P D := by
    rw [ENNReal.tsum_prod', measure_congr hc', measure_congr hd', measure_iUnion hAi hA,
      measure_iUnion hBi hB]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
  obtain ⟨K, hK⟩ : ∃ K : Finset (I × J), b < ∑ ij ∈ K, P (A ij.1) * P (B ij.2) := by
    rw [← hsum, ENNReal.tsum_eq_iSup_sum] at hb
    exact lt_iSup_iff.mp hb
  have ht := tendsto_finsetSum K fun ij _ => hAtom E F S U hS hU ij.1.val ij.2.val
  filter_upwards [ht.eventually (lt_mem_nhds hK)] with a ha
  have hshift := measurable_shift_tangled a
  let V (ij : I × J) := A ij.1 ∩ shiftTangled a ⁻¹' B ij.2
  have hV : Pairwise (Disjoint on V) := by
    intro ij kl h
    apply Set.disjoint_left.mpr
    intro q hq hq'
    by_cases hfst : ij.1 = kl.1
    · have h₂ : ij.2 ≠ kl.2 := fun H => h (Prod.ext hfst H)
      exact Set.disjoint_left.mp (hBi h₂) hq.2 hq'.2
    · exact Set.disjoint_left.mp (hAi hfst) hq.1 hq'.1
  have hVm (ij : I × J) : MeasurableSet (V ij) :=
    (hA _).inter (hshift (hB _))
  have hcomp : MeasurePreserving (shiftTangled a) P P := ⟨hshift, hInv a⟩
  have hae : C ∩ shiftTangled a ⁻¹' D =ᵐ[P]
      (⋃ i, A i) ∩ shiftTangled a ⁻¹' (⋃ j, B j) :=
    hc'.inter (hcomp.quasiMeasurePreserving.preimage_ae_eq hd')
  change b < ∑ ij ∈ K, P (V ij) at ha
  rw [← measure_biUnion_finset (hV.set_pairwise K) (fun ij _ => hVm ij)] at ha
  refine ha.trans_le ((measure_mono ?_).trans_eq (measure_congr hae).symm)
  intro q hq
  obtain ⟨ij, _, hq⟩ := Set.mem_iUnion₂.mp hq
  exact ⟨Set.mem_iUnion.mpr ⟨ij.1, hq.1⟩, Set.mem_iUnion.mpr ⟨ij.2, hq.2⟩⟩

private theorem mixing_on_current_cylinders
    {g lam : ℝ} {ρ : TanglingFamily} {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) (hInv : ∀ a, P.map (shiftTangled a) = P)
    (hAtom : ∀ (E F : Finset (Site × Fin 4)) (S U : Finset Site),
      (∀ x ∈ S, latticeIncident x ⊆ E.image positiveBond) →
      (∀ x ∈ U, latticeIncident x ⊆ F.image positiveBond) →
      ∀ (i : ObservationIndex E S) (j : ObservationIndex F U),
        Tendsto (fun a : Site => P (partitionAtom i ∩ shiftTangled a ⁻¹' partitionAtom j))
          cofinite (𝓝 (P (partitionAtom i) * P (partitionAtom j))))
    {C D : Set (TangledPair Site)} (hD : MeasurableSet D)
    (hc : IsCurrentCylinder C) (hd : IsCurrentCylinder D) :
    Tendsto (fun a : Site => P (C ∩ shiftTangled a ⁻¹' D))
      cofinite (𝓝 (P C * P D)) := by
  let : IsProbabilityMeasure P := hP.1
  have lower {D : Set (TangledPair Site)} (hd : IsCurrentCylinder D) {b : ℝ}
      (hb : b < P.real C * P.real D) :
      ∀ᶠ a : Site in cofinite, b < P.real (C ∩ shiftTangled a ⁻¹' D) := by
    by_cases hb0 : b < 0
    · exact Eventually.of_forall fun _ => hb0.trans_le ENNReal.toReal_nonneg
    have H : ENNReal.ofReal b < P C * P D := by
      rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top P C) (measure_ne_top P D)),
        ENNReal.toReal_mul]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp hb0)).mpr hb
    filter_upwards [eventual_cylinder_lower hP hInv hAtom hc hd H] with a ha
    simpa only [Measure.real, ENNReal.toReal_ofReal (not_lt.mp hb0)] using
      (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top P _)).mpr ha
  have hdc : IsCurrentCylinder Dᶜ := by
    obtain ⟨E, S, H⟩ := hd
    exact ⟨E, S, fun q p he hs => not_congr (H q p he hs)⟩
  have hsplit (a : Site) :
      P.real (C ∩ shiftTangled a ⁻¹' D) + P.real (C ∩ shiftTangled a ⁻¹' Dᶜ) = P.real C := by
    have hw := (measurable_shift_tangled a) hD
    have hset : C ∩ shiftTangled a ⁻¹' Dᶜ = C \ (shiftTangled a ⁻¹' D) := by ext q; rfl
    rw [hset]
    have H := measure_inter_add_sdiff C hw (μ := P)
    exact (by simpa only [Measure.real, ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
      using congrArg ENNReal.toReal H)
  have heq : P.real C * P.real D + P.real C * P.real Dᶜ = P.real C := by
    rw [← mul_add, probReal_add_probReal_compl hD, mul_one]
  have hl : Tendsto (fun a : Site => P.real (C ∩ shiftTangled a ⁻¹' D))
      cofinite (𝓝 (P.real C * P.real D)) := by
    refine tendsto_order.mpr ⟨fun b hb => lower hd hb, fun b hb => ?_⟩
    have hb' : P.real C - b < P.real C * P.real Dᶜ := by linarith only [hb, heq]
    filter_upwards [lower hdc hb'] with a ha
    linarith only [ha, hsplit a]
  have H := (ENNReal.continuous_ofReal.tendsto _).comp hl
  have he : ENNReal.ofReal (P.real C * P.real D) = P C * P D := by
    rw [Measure.real, Measure.real, ← ENNReal.toReal_mul,
      ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))]
  rw [he] at H
  exact H.congr fun a => ENNReal.ofReal_toReal (measure_ne_top P _)

/-- The infinite mixed law is translation invariant and mixing on all
measurable events of the raw current-and-tangling space. -/
public theorem mixed_limit_mixing
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) {P : Measure (TangledPair Site)}
    (hP : IsMixedCurrentLimit g lam ρ P) : IsTangledMixing P := by
  let : IsProbabilityMeasure P := hP.1
  have hInv := mixed_limit_invariant he hm hext hfkg hGG hf hg lam hγ hρ hP
  apply mixing_of_cylinder_mixing P hInv
  intro C D _ hD hc hd
  apply mixing_on_current_cylinders hP hInv _ hD hc hd
  intro E F S U hS hU i j
  apply observed_atoms_mixing he hm hext hfkg hGG hf hg lam hγ hρ hP E F
    i.1.property j.1.property i.2.1.property j.2.1.property S U hS hU
  · intro x hx
    simp only [codeObservation, dite_eq_left hx]
    exact measurableSet_singleton _
  · intro x hx
    simp only [codeObservation, dite_eq_left hx]
    exact measurableSet_singleton _

end Phi44.Proofs.GPPSLimit
