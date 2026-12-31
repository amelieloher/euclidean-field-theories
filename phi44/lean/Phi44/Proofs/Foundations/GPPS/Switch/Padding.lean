module

public import Phi44.Proofs.Foundations.GPPS.Switch.MaskedSwitch
public import Phi44.Proofs.Foundations.GPPS.Lifts.Graph

/-! # Padding the second current outside its original volume

The fixed two-colour law also uses a sourceless second block at sites absent
from the smaller volume. Padding by independent isolated blocks implements
this convention. Cutting the macroscopic bonds before forming the microscopic
coupling keeps the intrablock exchange.
-/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPS.Switch

open Phi44.GPPS Phi44.Proofs.GPPS.Lifts

/-- Keep all intrablock bonds, and only the exterior bonds of the smaller
volume. -/
@[expose] public def paddedBonds {V : Type} {N : ℕ} (U' : Finset V) (ghost' : Bool)
    (e : Edge (Option (V × Fin N))) : Prop :=
  (e.map blockSite).IsDiag ∨ ∀ z ∈ e.map blockSite, InVolume U' ghost' z

/-- Forming the microscopic coupling after cutting the smaller macroscopic
volume implements exactly the padded restriction. -/
public theorem microCoupling_cut {V : Type} (g lam : ℝ) (N : ℕ) (U' : Finset V)
    (ghost' : Bool) (K : Edge (Option V) → ℝ≥0) :
    microCoupling g lam N (cutCoupling K U' ghost') =
      restrictCoupling (paddedBonds U' ghost') (microCoupling g lam N K) := by
  classical
  funext e
  by_cases hd : e.IsDiag
  · simp [microCoupling, hd, restrictCoupling]
  by_cases hp : (e.map blockSite).IsDiag
  · simp [microCoupling, hd, hp, paddedBonds, restrictCoupling]
  by_cases hU : ∀ z ∈ e.map blockSite, z.elim (ghost' = true) (· ∈ U')
  · simp only [microCoupling, hd, hp, paddedBonds, restrictCoupling, cutCoupling, InVolume,
      ite_false, false_or]
    rw [ite_eq_left hU, ite_eq_left hU]
  · simp only [microCoupling, hd, hp, paddedBonds, restrictCoupling, cutCoupling, InVolume,
      hU, ite_false, false_or, mul_zero]

/-- Additional isolated sourceless sites have unit macroscopic moment weight.
This is the equality of the padded and original projected weights. -/
public theorem padded_currentWeight {V : Type} (g lam : ℝ)
    (hprob : IsProbabilityMeasure (singleLaw g lam)) {U U' : Finset V}
    (hU : U' ⊆ U) {ghost ghost' : Bool} (hg : ghost' = true → ghost = true)
    (K : Edge (Option V) → ℝ≥0) (B : Moment V) (hB : ∀ x ∉ U', B x = 0)
    (n : Current (Option V)) :
    currentWeight g lam U ghost (cutCoupling K U' ghost') B n =
      currentWeight g lam U' ghost' K B n := by
  classical
  let : IsProbabilityMeasure (singleLaw g lam) := hprob
  have ha : cutCoupling (cutCoupling K U' ghost') U ghost = cutCoupling K U' ghost' := by
    funext e
    by_cases h : ∀ z ∈ e, InVolume U' ghost' z
    · have h' : ∀ z ∈ e, InVolume U ghost z := by
        intro z hz
        specialize h z hz
        cases z with
        | none => exact hg h
        | some z => exact hU h
      change ∀ z ∈ e, z.elim (ghost = true) (· ∈ U) at h'
      change (if ∀ z ∈ e, z.elim (ghost = true) (· ∈ U) then cutCoupling K U' ghost' e else 0) = _
      exact ite_eq_left h'
    · change ¬ ∀ z ∈ e, z.elim (ghost' = true) (· ∈ U') at h
      simp only [cutCoupling, h, ite_false, ite_self]
  unfold currentWeight
  rw [ha]
  by_cases hn : Supported U' ghost' n
  · have hz (x : V) (hx : x ∉ U') : degree n (some x) = 0 := by
      unfold degree Finsupp.sum
      refine Finset.sum_eq_zero fun e he => ite_eq_right fun h => ?_
      exact hx ((hn e he).2 _ h.1)
    have hsource : HasSources U B n ↔ HasSources U' B n :=
      ⟨fun h x hx => h x (hU hx), fun h x _ => by
        by_cases hx : x ∈ U'
        · exact h x hx
        · rw [hz x hx, hB x hx]⟩
    rw [hsource]
    have hm : singleMoment g lam 0 = 1 := by
      unfold singleMoment
      simp
    rw [← Finset.prod_subset hU (fun x _ hx => by rw [hz x hx, hB x hx, add_zero, hm]; simp)]
  · rw [bondWeight_zero_of_unsupported _ _ _ _ hn]
    split <;> split <;> simp

end Phi44.Proofs.GPPS.Switch
