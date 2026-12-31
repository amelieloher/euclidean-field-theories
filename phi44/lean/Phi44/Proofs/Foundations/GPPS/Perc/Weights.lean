module

public import Phi44.Proofs.Foundations.GPPS.Perc.Pairing
public import Phi44.Proofs.Foundations.GPPS.Limit.Incident
import Phi44.Proofs.Foundations.GPPS.Cluster.Moments
import Phi44.Proofs.Foundations.GPPS.Lifts.Graph
import Phi44.Proofs.Foundations.GPPS.Switch.LiftEvaluation
import all Phi44.Proofs.Foundations.GPPS.Limit.EvenDegree

/-! # Current weights after adding two local source labels -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSPerc

open Phi44.GPPS Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSCluster
open Phi44.Proofs.GPPS.Lifts Phi44.Proofs.GPPS.Switch

private theorem supported_of_weight {g lam : ℝ} {U : Finset Site} {ghost : Bool}
    {K : Edge (Option Site) → ℝ≥0} {n : Current (Option Site)}
    (hn : currentWeight g lam U ghost K 0 n ≠ 0) : Supported U ghost n := by
  by_contra hf
  have hb := bondWeight_zero_of_unsupported U ghost K n hf
  classical
  exact hn (by simp [currentWeight, hb])

/-- Insert two marks at each site of a finite set and keep all bond counts. -/
public theorem add_two_marks_lower {g lam : ℝ} [IsProbabilityMeasure (singleLaw g lam)]
    (hmom : ∀ k : ℕ, Integrable (fun s => s ^ k) (singleLaw g lam))
    {U S : Finset Site} (hSU : S ⊆ U) {ghost : Bool} (K : Edge (Option Site) → ℝ≥0)
    (n : Current (Option Site)) :
    ENNReal.ofReal (singleMoment g lam 2) ^ S.card * currentWeight g lam U ghost K 0 n ≤
      currentWeight g lam U ghost K (fun z => if z ∈ S then 2 else 0) n := by
  classical
  by_cases hn : HasSources U 0 n
  · have hs : HasSources U (fun z => if z ∈ S then 2 else 0) n := by
      intro z hz
      have hh := hn z hz
      by_cases h : z ∈ S <;> simpa [h] using hh
    simp only [currentWeight, hn, hs, ite_true, Pi.zero_apply, add_zero]
    rw [mul_left_comm]
    apply mul_le_mul_right
    let d : Site → ℝ≥0∞ := fun z => if z ∈ S then ENNReal.ofReal (singleMoment g lam 2) else 1
    have hd : ∏ z ∈ U, d z = ENNReal.ofReal (singleMoment g lam 2) ^ S.card := by
      rw [show (∏ z ∈ U, d z) = ∏ z ∈ U.filter (· ∈ S), ENNReal.ofReal (singleMoment g lam 2) from
        (Finset.prod_filter _ _).symm, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSU,
        Finset.prod_const]
    rw [← hd, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro z hz
    by_cases h : z ∈ S
    · simp only [d, h, ite_true, ← ENNReal.ofReal_mul (even_moment_pos hmom 1).le]
      apply ENNReal.ofReal_le_ofReal
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero (hn z hz))
      rw [hk, show k + k = 2 * k by omega, show 2 * k + 2 = 2 * (k + 1) by omega]
      exact even_moment_step hmom k
    · simp [d, h]
  · simp [currentWeight, hn]

public theorem twice_pairMoment {x y : Site} (hne : x ≠ y) :
    pairMoment x y + pairMoment x y = fun z => if z ∈ ({x, y} : Finset Site) then 2 else 0 := by
  classical
  funext z
  by_cases hx : z = x
  · subst z
    simp [pairMoment, hne]
  · by_cases hy : z = y
    · subst z
      simp [pairMoment, hne.symm]
    · simp [pairMoment, hx, hy]

/-- At interior sites the measured lattice degree counts all finite-volume
ports, since the incident ghost coupling vanishes there. -/
public theorem port_length_add_of_interior {g lam : ℝ} {U : Finset Site} {η : Field}
    {n m : Current (Option Site)}
    (hn : currentWeight g lam U true (latticeCoupling U η) 0 n ≠ 0)
    (hm : currentWeight g lam U false (latticeCoupling U η) 0 m ≠ 0)
    {x : U} (hx : latticeNeighbours x ⊆ U) {τ : LocalTanglings U n m 0 0} :
    (portList U n 0 x).length + (portList U m 0 x).length =
      latticeDegree (labelTanglings U n m 0 0 τ) x := by
  rw [card_portList (supported_of_weight hn), card_portList (supported_of_weight hm)]
  simp only [Pi.zero_apply, add_zero]
  rw [degree_eq_incident_sum hx hn, degree_eq_incident_sum hx hm,
    sum_latticeIncident, sum_latticeIncident, ← Finset.sum_add_distrib]
  unfold latticeDegree
  apply Finset.sum_congr rfl
  intro k _
  change _ = n _ + m _ + n _ + m _
  ac_rfl

end Phi44.Proofs.GPPSPerc
