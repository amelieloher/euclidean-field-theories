module

public import Phi44.Proofs.Foundations.GPPS.Cluster.Modification
import Phi44.Proofs.Foundations.GPPS.Cluster.TanglingReplacement
import Phi44.Proofs.Foundations.GPPS.Cluster.CylinderTransfer
import Phi44.Proofs.Foundations.GPPS.Cluster.Moments
import Mathlib.Data.Finsupp.Encodable

/-! # Local insertion in the infinite mixed law

GPPS Propositions 5.9 and 5.11. The selected incident assignment fixes
the vacant bonds and bounds the degrees on the modified blocks.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSCluster

open Phi44.GPPS Phi44.Proofs.GPPSLimit

private abbrev Cur := Current (Option Site)
private abbrev Pair := TangledPair Site

private def countsEvent (S : Finset Site) (n m : Cur) : Set Pair :=
  {q | q.1 ∈ bareAtom (incidentBonds S) n m}

private theorem countsEvent_measurable (S : Finset Site) (n m : Cur) :
    MeasurableSet (countsEvent S n m) :=
  measurable_fst (measurable_bareAtom _ _ _)

private theorem countsEvent_cylinder (S : Finset Site) (n m : Cur) :
    IsCurrentCylinder (countsEvent S n m) := by
  refine ⟨incidentBonds S, ∅, fun p q h _ => ?_⟩
  exact and_congr
    (forall₂_congr fun e he => by rw [(h e he).1])
    (forall₂_congr fun e he => by rw [(h e he).2])

private theorem vacant_endpoints {S : Finset Site} {n m : Cur} {e : Edge (Option Site)}
    (he : e ∈ vacantBonds S n m) (x : Site) (hx : some x ∈ e) : x ∈ S := by
  obtain ⟨⟨y, k, hy, hz, rfl⟩, _⟩ := mem_vacantBonds.mp he
  rcases Sym2.mem_iff.mp hx with hh | hh
  · exact Option.some.inj hh ▸ hy
  · exact Option.some.inj hh ▸ hz

private theorem vacant_bondWeight {S U : Finset Site} (hSU : S ⊆ U) {n m : Cur} (η : Field)
    {e : Edge (Option Site)} (he : e ∈ vacantBonds S n m) :
    ¬ e.IsDiag ∧ 1 ≤ cutCoupling (latticeCoupling U η) U true e := by
  classical
  obtain ⟨⟨x, k, hx, hy, rfl⟩, _⟩ := mem_vacantBonds.mp he
  have hn : x + unitVec k ∈ latticeNeighbours x :=
    (mem_latticeNeighbours _ _).mpr ⟨k, Or.inl rfl⟩
  refine ⟨fun h => ne_of_mem_latticeNeighbours hn (Option.some.inj (Sym2.mk_isDiag_iff.mp h)), ?_⟩
  rw [ordinary_cut_coupling (hSU hx) (hSU hy), ordinary_lattice_coupling]
  unfold latticeInteriorCoupling
  have h₁ := Finset.single_le_sum (f := fun z : Site => ∑ j : Fin 4,
      if s(some x, some (x + unitVec k)) = s(some z, some (z + unitVec j)) ∧ z + unitVec j ∈ U
      then (1 : ℝ≥0) else 0) (fun _ _ => bot_le) (hSU hx)
  refine le_trans ?_ h₁
  have h₂ := Finset.single_le_sum (f := fun j : Fin 4 =>
    if s(some x, some (x + unitVec k)) = s(some x, some (x + unitVec j)) ∧ x + unitVec j ∈ U
    then (1 : ℝ≥0) else 0) (fun _ _ => bot_le) (Finset.mem_univ k)
  simpa only [hSU hy, and_self, ite_true] using h₂

private noncomputable def expandedSites (S : Finset Site) : Finset Site := by
  classical
  exact S ∪ S.biUnion latticeNeighbours

private theorem neighbours_subset_expanded (S : Finset Site) {x : Site} (hx : x ∈ S) :
    latticeNeighbours x ⊆ expandedSites S := by
  classical
  exact fun y hy => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)

private theorem sites_subset_expanded (S : Finset Site) : S ⊆ expandedSites S := by
  classical
  exact Finset.subset_union_left

private noncomputable def portBound (S : Finset Site) (n m : Cur) : ℕ := by
  classical
  let W := expandedSites S
  let F := vacantBonds S n m
  exact ∑ x ∈ S,
    ((portList W (selectCurrent (latticeIncident x) (n + doubleBonds F)) 0 x).length +
      (portList W (selectCurrent (latticeIncident x) m) 0 x).length)

private theorem inserted_portBound {g lam : ℝ} {S U : Finset Site} (hSU : expandedSites S ⊆ U)
    {η : Field} {n m n₀ m₀ : Cur}
    (hcounts : ((n : Edge (Option Site) → ℕ), (m : Edge (Option Site) → ℕ)) ∈
      bareAtom (incidentBonds S) n₀ m₀)
    (hn : currentWeight g lam U true (latticeCoupling U η) 0 (n + doubleBonds (vacantBonds S n₀ m₀)) ≠ 0)
    (hm : currentWeight g lam U false (latticeCoupling U η) 0 m ≠ 0) :
    ∀ x ∈ S, (portList U (n + doubleBonds (vacantBonds S n₀ m₀)) 0 x).length +
      (portList U m 0 x).length ≤ portBound S n₀ m₀ := by
  classical
  intro x hx
  let F := vacantBonds S n₀ m₀
  let W := expandedSites S
  have hN := neighbours_subset_expanded S hx
  have hI (e : Edge (Option Site)) (he : e ∈ latticeIncident x) : e ∈ incidentBonds S :=
    Finset.mem_biUnion.mpr ⟨x, hx, he⟩
  have hL : portList U (n + doubleBonds F) 0 x =
      portList W (selectCurrent (latticeIncident x) (n₀ + doubleBonds F)) 0 x :=
    portList_of_incident_assignment hSU hN hn
      (fun e he => by simp only [selectCurrent_apply, he, ite_true, Finsupp.add_apply]; exact congrArg (· + doubleBonds F e) (hcounts.1 e (hI e he)))
      (fun v hv => by rw [selectCurrent_apply, ite_eq_right hv])
  have hR : portList U m 0 x = portList W (selectCurrent (latticeIncident x) m₀) 0 x :=
    portList_of_incident_assignment hSU hN hm
      (fun e he => by rw [selectCurrent_apply, ite_eq_left he]; exact hcounts.2 e (hI e he))
      (fun v hv => by rw [selectCurrent_apply, ite_eq_right hv])
  change (portList U (n + doubleBonds F) 0 x).length + (portList U m 0 x).length ≤ _
  rw [hL, hR]
  exact Finset.single_le_sum (fun y _ => Nat.zero_le
    ((portList W (selectCurrent (latticeIncident y) (n₀ + doubleBonds F)) 0 y).length +
      (portList W (selectCurrent (latticeIncident y) m₀) 0 y).length)) hx

private theorem finite_insertion {g lam : ℝ} [IsProbabilityMeasure (singleLaw g lam)]
    (hmom : ∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam))
    {c : ℝ≥0} (hc : 0 < c) (hc₂ : (c : ℝ) ≤ singleMoment g lam 2) (hc₁ : c ≤ 1)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) (S : Finset Site) (n₀ m₀ : Cur)
    {κ : ℝ≥0} (hκ : ∀ s t : ℕ, Even s → Even t → s + t ≤ portBound S n₀ m₀ →
      ∀ p : LocalTangling s t, IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ s t p)
    (r : ℕ) (hU : expandedSites S ⊆ box r) {E : Set Pair} (hE : MeasurableSet E) :
    let F := vacantBonds S n₀ m₀
    (((1 / 2 : ℝ≥0∞) ^ F.card * (c : ℝ≥0∞) ^ (F.card * S.card)) *
      (κ : ℝ≥0∞) ^ S.card) *
        mixedLaw g lam ρ r (countsEvent S n₀ m₀ ∩ completeInsertion S F ⁻¹' E)
      ≤ mixedLaw g lam ρ r E := by
  classical
  intro F
  let U := box r
  let K := latticeCoupling U (plusBoundary r)
  let wp := currentWeight g lam U true K 0
  let wf := currentWeight g lam U false K 0
  let d := (1 / 2 : ℝ≥0∞) ^ F.card * (c : ℝ≥0∞) ^ (F.card * S.card)
  let f := completeInsertion S F
  let A := countsEvent S n₀ m₀
  let H (q : Pair) : ℝ≥0∞ := if q ∈ E then 1 else 0
  have hd : 0 < d := by
    refine ENNReal.mul_pos (pow_ne_zero _ (by norm_num))
      (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hc.ne'))
  have hSU : S ⊆ U := (sites_subset_expanded S).trans hU
  have hEnds (e : Edge (Option Site)) (he : e ∈ F) (x : Site) (hx : some x ∈ e) : x ∈ S :=
    vacant_endpoints he x hx
  have hcompare (n m : Cur) :
      (d * (κ : ℝ≥0∞) ^ S.card) * (∑' τ : LocalTanglings U n m 0 0,
        @ite _ (labelTanglings U n m 0 0 τ ∈ A ∩ f ⁻¹' E) (Classical.propDecidable _)
          (wp n * wf m * tanglingWeight ρ U n m 0 0 τ) 0) ≤
      ∑' τ : LocalTanglings U (n + doubleBonds F) m 0 0,
        if labelTanglings U (n + doubleBonds F) m 0 0 τ ∈ E
        then wp (n + doubleBonds F) * wf m * tanglingWeight ρ U (n + doubleBonds F) m 0 0 τ else 0 := by
    by_cases hn : wp n = 0
    · simp [hn]
    by_cases hm : wf m = 0
    · simp [hm]
    by_cases hA : ((n : Edge (Option Site) → ℕ), (m : Edge (Option Site) → ℕ)) ∈
        bareAtom (incidentBonds S) n₀ m₀
    · have hweight : d * wp n ≤ wp (n + doubleBonds F) :=
        currentWeight_doubleBonds_lower hmom hc₂ hc₁ hSU true K n
          (fun e he => (vacant_bondWeight hSU (plusBoundary r) he).1)
          (fun e he => (vacant_bondWeight hSU (plusBoundary r) he).2)
          (fun e he => (hA.1 e (vacantBonds_subset_incident he)).trans (mem_vacantBonds.mp he).2.1)
          hEnds
      have hn' : wp (n + doubleBonds F) ≠ 0 :=
        ((ENNReal.mul_pos hd.ne' hn).trans_le hweight).ne'
      have hT := tanglingReplacement_lower hρ hκ hSU
        (fun x hx => (neighbours_subset_expanded S hx).trans hU) hEnds hn hn' hm
        (inserted_portBound hU hA hn' hm) H
      have hmem (τ : LocalTanglings U n m 0 0) :
          labelTanglings U n m 0 0 τ ∈ A ∩ f ⁻¹' E ↔ f (labelTanglings U n m 0 0 τ) ∈ E :=
        and_iff_right hA
      simp only [hmem]
      simp_rw [show ∀ z w : ℝ≥0∞, ∀ q : Pair,
          (if q ∈ E then z * w else 0) = z * (w * H q) by
        intro z w q
        by_cases hq : q ∈ E <;> simp [H, hq]]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      rw [show ∀ z : ℝ≥0∞, d * (κ : ℝ≥0∞) ^ S.card * (wp n * wf m * z) =
        (d * wp n * wf m) * ((κ : ℝ≥0∞) ^ S.card * z) by intro z; ac_rfl]
      exact mul_le_mul' (mul_le_mul_left hweight _) hT
    · have hnot (τ : LocalTanglings U n m 0 0) : labelTanglings U n m 0 0 τ ∉ A ∩ f ⁻¹' E :=
        fun h => hA h.1
      simp [hnot]
  change (d * (κ : ℝ≥0∞) ^ S.card) * mixedLaw g lam ρ r (A ∩ f ⁻¹' E) ≤ _
  rw [mixed_law_apply_atoms r ((countsEvent_measurable _ _ _).inter ((measurable_completeInsertion _ _) hE)),
    mixed_law_apply_atoms r hE]
  rw [mul_left_comm]
  gcongr
  have hcomp (n m : Cur) := hcompare n m
  simp only [← ENNReal.tsum_mul_left] at hcomp ⊢
  refine (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun m => hcomp n m).trans ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun n : Cur => n + doubleBonds F) (fun _ _ h => add_right_cancel h)
    (fun n : Cur => ∑' m : Cur, ∑' τ : LocalTanglings U n m 0 0,
      if labelTanglings U n m 0 0 τ ∈ E then wp n * wf m * tanglingWeight ρ U n m 0 0 τ else 0)

/-- Positive-measure insertion for measurable events. The map is chosen
after observing the incoming incident counts. -/
public theorem positive_completeInsertion
    (h1 : GPPSCurrentExpansion.Stmt) (h2 : GPPSPositivityOfTanglings.Stmt)
    {g lam : ℝ} (hg : 0 < g) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {P : Measure (TangledPair Site)} (hP : IsMixedCurrentLimit g lam ρ P)
    (S : Finset Site) {A B : Set (TangledPair Site)}
    (hB : MeasurableSet B) (hpos : 0 < P A)
    (hAB : ∀ (n m : Current (Option Site)) q, q ∈ A →
      q.1 ∈ bareAtom (incidentBonds S) n m →
      completeInsertion S (vacantBonds S n m) q ∈ B) :
    0 < P B := by
  classical
  obtain ⟨n₀m₀, hpos'⟩ : ∃ nm : Cur × Cur, 0 < P (A ∩ countsEvent S nm.1 nm.2) := by
    apply exists_measure_pos_of_not_measure_iUnion_null
    have hu : (⋃ nm : Cur × Cur, A ∩ countsEvent S nm.1 nm.2) = A := by
      ext q
      simp only [mem_iUnion, mem_inter_iff]
      refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
      let F := incidentBonds S
      let n : Cur := Finsupp.onFinset F (fun e => if e ∈ F then q.1.1 e else 0)
        (fun e h => by contrapose! h; exact ite_eq_right h)
      let m : Cur := Finsupp.onFinset F (fun e => if e ∈ F then q.1.2 e else 0)
        (fun e h => by contrapose! h; exact ite_eq_right h)
      exact ⟨(n, m), h, fun e he => (ite_eq_left he).symm, fun e he => (ite_eq_left he).symm⟩
    rw [hu]
    exact hpos.ne'
  obtain ⟨n₀, m₀⟩ := n₀m₀
  let F := vacantBonds S n₀ m₀
  let f := completeInsertion S F
  obtain ⟨hp, hmom, _⟩ := h1 g hg lam
  have : IsProbabilityMeasure (singleLaw g lam) := hp
  have hm₂ : 0 < singleMoment g lam 2 := even_moment_pos hmom 1
  let c : ℝ≥0 := min 1 ⟨singleMoment g lam 2, hm₂.le⟩
  have hc : 0 < c := lt_min (by norm_num) hm₂
  have hc₂ : (c : ℝ) ≤ singleMoment g lam 2 := min_le_right _ _
  have hc₁ : c ≤ 1 := min_le_left _ _
  obtain ⟨κ, hκ₀, hκ⟩ := h2 g hg lam (portBound S n₀ m₀)
  let d : ℝ≥0 := (1 / 2) ^ F.card * c ^ (F.card * S.card) * κ ^ S.card
  have hd : 0 < d := by positivity
  have hf := measurable_completeInsertion S F
  have hdom : (d : ℝ≥0∞) • (P.restrict (countsEvent S n₀ m₀)).map f ≤ P := by
    apply limit_modification_comparison hP (countsEvent_measurable _ _ _) (countsEvent_cylinder _ _ _)
      hf (fun _ => completeInsertion_preimage_cylinder S F)
    intro E hE _
    filter_upwards [(eventually_all_finset _).mpr fun x (_ : x ∈ expandedSites S) => eventually_mem_box x]
      with r hr
    simpa only [d, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
      using finite_insertion hmom hc hc₂ hc₁ hρ S n₀ m₀ (hκ ρ hρ) r hr hE
  have hb : (d : ℝ≥0∞) * P (f ⁻¹' B ∩ countsEvent S n₀ m₀) ≤ P B := by
    have hh := Measure.le_iff'.mp hdom B
    rwa [Measure.smul_apply, smul_eq_mul, Measure.map_apply hf hB, Measure.restrict_apply (hf hB)] at hh
  have hmono : P (A ∩ countsEvent S n₀ m₀) ≤ P (f ⁻¹' B ∩ countsEvent S n₀ m₀) :=
    measure_mono fun q hq => ⟨hAB n₀ m₀ q hq.1 hq.2, hq.2⟩
  exact (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hd.ne') (hpos'.trans_le hmono).ne').trans_le hb

end Phi44.Proofs.GPPSCluster
