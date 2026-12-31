module

public import Phi44.Proofs.Foundations.GPPS.Mag.Gap
import Phi44.Proofs.Foundations.GPPS.Mag.FirstMoment
import all Phi44.Proofs.Foundations.GPPS.Limit.Incident
import Phi44.Proofs.Foundations.GPPS.Limit.CylinderAtoms
import Phi44.Proofs.Foundations.GPPS.Limit.Box
import all Phi44.Proofs.Foundations.GPPS.Switch.FiniteMass

/-! # Uniform truncation in the sourced finite-volume measure

The estimate for (6.2) deletes one copy of an interior bond. The resulting
weight inserts two further spin factors into the original sourced moment.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSLimit

private theorem restrict_monomial {S U : Finset Site} (hSU : S ⊆ U) {A : Moment Site}
    (hoff : ∀ z ∉ S, A z = 0) (φ : Field) :
    monomial U A (restrictTo U φ) = monomial S A (restrictTo S φ) := by
  classical
  unfold monomial restrictTo
  rw [Finset.prod_coe_sort U (fun x => φ x ^ A x),
    Finset.prod_coe_sort S (fun x => φ x ^ A x)]
  exact (Finset.prod_subset hSU fun z _ hz => show φ z ^ A z = 1 by rw [hoff z hz, pow_zero]).symm

private theorem free_monomial_ratio {g lam : ℝ} (he : GPPSCurrentExpansion.Stmt) (hg : 0 < g)
    (r : ℕ) (A : Moment Site) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    (currentMass g lam U false K A / currentMass g lam U false K 0).toReal =
      ∫ φ, monomial U A (restrictTo U φ) ∂boxGibbs g lam r := by
  intro U K
  obtain ⟨_, _, hExp, hSpec, _⟩ := he g hg lam
  have hLaw := (hSpec U 0 (fun _ _ => le_rfl)).2
  obtain ⟨_, hInt, _, _, _, hEq⟩ := hExp Site U false K A
  rw [← hEq, free_spinLaw, ← hLaw]
  have hmap : Measurable (restrictTo U) := by unfold restrictTo; fun_prop
  rw [free_spinLaw, ← hLaw] at hInt
  exact integral_map hmap.aemeasurable hInt.aestronglyMeasurable

private theorem bounded_ratio {g lam : ℝ} (he : GPPSCurrentExpansion.Stmt) (hg : 0 < g)
    {γ ν : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (hν : IsFreeState g lam ν) (ghost : Bool) {S : Finset Site} {A : Moment Site}
    (hoff : ∀ z ∉ S, A z = 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ r in atTop,
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      currentMass g lam U ghost K A / currentMass g lam U ghost K 0 ≤ C := by
  have hBox : ∀ᶠ r in atTop, S ⊆ box r := (eventually_all_finset _).mpr
    fun z _ => eventually_mem_box z
  let μ : ℕ → Measure Field := if ghost then
    (fun r => specification g lam 0 (box r) (plusBoundary r)) else boxGibbs g lam
  let ξ := if ghost then γ else ν
  have hc : ConvergesLocallyWithMoments μ ξ := by
    cases ghost
    · exact hν.2
    · exact hγ
  let c := ∫ φ, monomial S A (restrictTo S φ) ∂ξ
  have hb := (local_monomial_moments hc S A).2.eventually
    (gt_mem_nhds (show c < c + 1 by linarith))
  refine ⟨ENNReal.ofReal (c + 1), ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [hBox, hb] with r hSU hupper
  intro U K
  have hExp := (he g hg lam).2.2.1 Site U ghost K A
  have htop : currentMass g lam U ghost K A / currentMass g lam U ghost K 0 ≠ ⊤ :=
    ENNReal.div_ne_top hExp.2.2.2.2.1.ne hExp.2.2.1.ne'
  rw [← ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  have hv : (currentMass g lam U ghost K A / currentMass g lam U ghost K 0).toReal =
      ∫ φ, monomial U A (restrictTo U φ) ∂μ r := by
    cases ghost
    · exact free_monomial_ratio he hg r A
    · exact plus_monomial_ratio he hg r A
  rw [hv]
  rw [show (fun φ => monomial U A (restrictTo U φ)) =
    (fun φ => monomial S A (restrictTo S φ)) from funext (restrict_monomial hSU hoff)]
  exact hupper.le

private theorem lattice_bond_local {x y : Site} (_hy : y ∈ latticeNeighbours x)
    {U : Finset Site} (hxU : x ∈ U) (hyU : y ∈ U) (η : Field) (ghost : Bool) :
    cutCoupling (latticeCoupling U η) U ghost s(some x, some y) =
      latticeInteriorCoupling ({x, y} : Finset Site) s(some x, some y) := by
  classical
  have hsub : ({x, y} : Finset Site) ⊆ U := by exact Finset.insert_subset_iff.mpr ⟨hxU, Finset.singleton_subset_iff.mpr hyU⟩
  rw [ordinary_cut_coupling hxU hyU, ordinary_lattice_coupling]
  exact interior_coupling_local hsub ⟨x, Finset.mem_insert_self _ _⟩
    ⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private theorem incident_first_moment_bounded {g lam : ℝ} (he : GPPSCurrentExpansion.Stmt)
    (hg : 0 < g) {γ ν : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (hν : IsFreeState g lam ν) (ghost : Bool) {S : Finset Site} {A : Moment Site}
    (hoff : ∀ z ∉ S, A z = 0)
    {x y : Site} (hy : y ∈ latticeNeighbours x) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ r in atTop,
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      (∑' n, (n s(some x, some y) : ℝ≥0∞) * currentWeight g lam U ghost K A n) /
        currentMass g lam U ghost K 0 ≤ C := by
  classical
  let e := s(some x, some y)
  let D (z : Site) := degree (Finsupp.single e 1) (some z)
  have hxy := ne_of_mem_latticeNeighbours hy
  have hd : ¬ e.IsDiag := by simpa [e, Sym2.mk_isDiag_iff] using hxy
  have hoff' : ∀ z ∉ S ∪ {x, y}, (A + D) z = 0 := by
    intro z hz
    obtain ⟨hx, hy, hzS⟩ : z ≠ x ∧ z ≠ y ∧ z ∉ S := by simpa using hz
    simp [hoff z hzS, D, e, degree, Finsupp.sum_single_index, Sym2.mem_iff, hx, hy]
  obtain ⟨C, hC, hbound⟩ := bounded_ratio he hg hγ hν ghost hoff'
  let j := latticeInteriorCoupling ({x, y} : Finset Site) e
  refine ⟨(j : ℝ≥0∞) * C, ENNReal.mul_lt_top ENNReal.coe_lt_top hC, ?_⟩
  filter_upwards [hbound, eventually_mem_box x, eventually_mem_box y] with r hr hxU hyU
  dsimp only at hr ⊢
  rw [sourced_edge_first_moment _ _ _ _ _ _ _ hd,
    lattice_bond_local hy hxU hyU (plusBoundary r) ghost, mul_div_assoc]
  exact mul_le_mul_right hr _

private theorem sourced_degree_eq_incident_sum {g lam : ℝ} {U : Finset Site} {η : Field}
    {x : Site} (hU : latticeNeighbours x ⊆ U) {ghost : Bool} {A : Moment Site}
    {n : Current (Option Site)}
    (hn : currentWeight g lam U ghost (latticeCoupling U η) A n ≠ 0) :
    degree n (some x) = ∑ e ∈ latticeIncident x, n e := by
  classical
  let I := latticeIncident x
  have hm (e : Edge (Option Site)) (he : e ∈ I) : some x ∈ e ∧ ¬ e.IsDiag := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp he
    exact ⟨Sym2.mem_mk_left _ _, fun hd => ne_of_mem_latticeNeighbours hy
      (Option.some.inj (Sym2.mk_isDiag_iff.mp hd))⟩
  have hz (e : Edge (Option Site)) (he : e ∉ I) : (if some x ∈ e ∧ ¬ e.IsDiag then n e else 0) = 0 := by
    by_cases h : some x ∈ e ∧ ¬ e.IsDiag
    · obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp h.1
      rw [ite_eq_left h]
      by_contra hv
      have hK := incident_coupling_zero η x hU v he
      have hcut : cutCoupling (latticeCoupling U η) U ghost s(some x, v) = 0 := by
        simp [cutCoupling, hK]
      have hb : bondWeight (cutCoupling (latticeCoupling U η) U ghost) n = 0 := by
        refine Finsupp.prod_eq_zero_iff.mpr ⟨_, Finsupp.mem_support_iff.mpr hv, ?_⟩
        split_ifs with hdiag
        · rfl
        · simp [hcut, zero_pow hv]
      exact hn (by simp [currentWeight, hb])
    · exact ite_eq_right h
  unfold degree Finsupp.sum
  let f (e : Edge (Option Site)) : ℕ := if some x ∈ e ∧ ¬ e.IsDiag then n e else 0
  trans ∑ e ∈ n.support, f e
  · apply Finset.sum_congr rfl
    intro e _
    dsimp only [f]
    split_ifs <;> rfl
  trans ∑ e ∈ (n.support ∪ I), f e
  · apply Finset.sum_subset Finset.subset_union_left
    intro e _ he
    have hz' : n e = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using he
    dsimp only [f]
    rw [hz', ite_self]
  · trans ∑ e ∈ I, f e
    · exact (Finset.sum_subset Finset.subset_union_right fun e _ he => hz e he).symm
    · exact Finset.sum_congr rfl fun e he => ite_eq_left (hm e he)

public theorem sourced_degree_bounded {g lam : ℝ} (he : GPPSCurrentExpansion.Stmt)
    (hg : 0 < g) {γ ν : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (hν : IsFreeState g lam ν) (ghost : Bool) {S : Finset Site} {A : Moment Site}
    (hoff : ∀ z ∉ S, A z = 0) (x : Site) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ r in atTop,
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      (∑' n, (degree n (some x) : ℝ≥0∞) * currentWeight g lam U ghost K A n) /
        currentMass g lam U ghost K 0 ≤ C := by
  classical
  have hb (e : latticeIncident x) : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ r in atTop,
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      (∑' n, (n e.val : ℝ≥0∞) * currentWeight g lam U ghost K A n) /
        currentMass g lam U ghost K 0 ≤ C := by
    obtain ⟨y, hy, he'⟩ := Finset.mem_image.mp e.property
    rw [← he']
    exact incident_first_moment_bounded he hg hγ hν ghost hoff hy
  choose C hC hbound using hb
  refine ⟨∑ e, C e, ENNReal.sum_lt_top.mpr fun e _ => hC e, ?_⟩
  have hr := (Filter.eventually_all).mpr hbound
  have hU : ∀ᶠ r in atTop, latticeNeighbours x ⊆ box r := (eventually_all_finset _).mpr
    fun y _ => eventually_mem_box y
  filter_upwards [hr, hU] with r hr hU
  intro U K
  let w := currentWeight g lam U ghost K A
  have hterm (n : Current (Option Site)) :
      (degree n (some x) : ℝ≥0∞) * w n = ∑ e : latticeIncident x, (n e.val : ℝ≥0∞) * w n := by
    by_cases hn : w n = 0
    · simp [hn]
    rw [sourced_degree_eq_incident_sum hU hn, Nat.cast_sum, ← Finset.sum_attach,
      Finset.sum_mul]
    rw [Finset.univ_eq_attach]
  change (∑' n, (degree n (some x) : ℝ≥0∞) * w n) /
    currentMass g lam U ghost K 0 ≤ _
  simp_rw [hterm]
  have hsum : (∑' n : Current (Option Site), ∑ e : latticeIncident x, (n e.val : ℝ≥0∞) * w n) =
      ∑ e : latticeIncident x, ∑' n : Current (Option Site), (n e.val : ℝ≥0∞) * w n := by
    calc
      _ = ∑' n : Current (Option Site), ∑' e : latticeIncident x, (n e.val : ℝ≥0∞) * w n := by
        exact tsum_congr fun _ => (tsum_fintype _).symm
      _ = ∑' e : latticeIncident x, ∑' n : Current (Option Site), (n e.val : ℝ≥0∞) * w n :=
        ENNReal.tsum_comm
      _ = _ := tsum_fintype _
  rw [hsum, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_le_sum fun e _ => hr e

end Phi44.Proofs.GPPSMag
