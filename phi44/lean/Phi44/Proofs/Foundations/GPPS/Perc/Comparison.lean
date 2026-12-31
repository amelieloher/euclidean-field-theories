module

public import Phi44.Proofs.Foundations.GPPS.Perc.Completion
import all Phi44.Proofs.Foundations.GPPS.Switch.FiniteMass
import Phi44.Proofs.Foundations.GPPS.Limit.FiniteJoint

/-! # The finite comparison of GPPS equation (6.6) -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPSPerc

open Phi44.GPPS Phi44.Proofs.GPPSLimit

private theorem tangledSum_one {g lam : ℝ} {U : Finset Site} {K : Edge (Option Site) → ℝ≥0}
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ) (A : Moment Site)
    (hoff : ∀ z ∉ U, A z = 0) :
    tangledSum g lam ρ U U true false K A A (fun _ => 1) =
      currentMass g lam U true K A * currentMass g lam U false K A := by
  unfold tangledSum currentMass
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr fun m => ?_
  by_cases hn : currentWeight g lam U true K A n = 0
  · simp [hn]
  by_cases hm : currentWeight g lam U false K A m = 0
  · simp [hm]
  have hsum := Phi44.Proofs.GPPS.Switch.sum_tanglingWeight (Finset.Subset.refl U) hoff hρ hn hm
  rw [show (fun τ : LocalTanglings U n m A A => tanglingWeight ρ U n m A A τ * 1) =
    (fun τ => tanglingWeight ρ U n m A A τ) by simp, hsum, mul_one]

/-- The factor from two endpoint tanglings and two even reference moments. -/
@[expose] public noncomputable def insertionFactor (g lam : ℝ) (κ : ℝ≥0) : ℝ≥0∞ :=
  (κ : ℝ≥0∞) ^ 2 * ENNReal.ofReal (singleMoment g lam 2) ^ 2

public theorem finite_comparison
    (h1 : GPPSCurrentExpansion.Stmt) (h2 : GPPSTangledSwitching.Stmt) {g lam : ℝ} (hg : 0 < g)
    {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (hm : current_events_measurable) {κ : ℝ≥0} {M s r : ℕ}
    (hκ : ∀ a b : ℕ, Even a → Even b → a + b ≤ M + 2 → ∀ p : LocalTangling a b,
      IsAdmissible p → (κ : ℝ≥0∞) ≤ ρ a b p)
    (hs : box s ⊆ box r) {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r)
    (hne : x ≠ y) (hNx : latticeNeighbours x ⊆ box r) (hNy : latticeNeighbours y ⊆ box r) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    let A := pairMoment x y
    insertionFactor g lam κ * mixedLaw g lam ρ r (boundedConnection (box s) M x y) ≤
      (currentMass g lam U true K A / currentMass g lam U true K 0) *
        (currentMass g lam U false K A / currentMass g lam U false K 0) := by
  classical
  intro U K A
  obtain ⟨hp, hmom, _, hswt⟩ := h2 g hg lam
  let : IsProbabilityMeasure (singleLaw g lam) := hp
  have hc := comparison_mass_lower hmom hρ hκ hs (plusBoundary r) hx hy hne hNx hNy
  have hoff : ∀ z ∉ U, A z = 0 :=
    fun z hz => pairMoment_zero (fun he => hz (he.symm ▸ hx)) (fun he => hz (he.symm ▸ hy))
  have hpar : Even (∑ z ∈ U, A z) := by
    change Even (∑ z ∈ U, pairMoment x y z)
    rw [pairMoment_sum hx hy]
    decide
  obtain ⟨_, _, he⟩ := hswt ρ hρ Site U U (Finset.Subset.refl U)
    true false K A A (fun _ => rfl) (fun _ => hpar) hoff (fun _ => hpar)
    (fun _ => 1) (fun _ _ _ _ _ _ => rfl) ⟨1, fun _ => le_rfl⟩
  have hfree := (h1 g hg lam).2.2.1 Site U false K 0
  have hplus := (h1 g hg lam).2.2.1 Site U true K 0
  let Z := currentMass g lam U true K 0 * currentMass g lam U false K 0
  calc
    _ ≤ (tangledSum g lam ρ U U true false K (A + A) 0 (fun q =>
      if TangledPairing U false A A (uncolouredGraph U true q (A + A) 0).adj then 1 else 0)) * Z⁻¹ := by
        rw [mixed_law_apply_atoms r (measurable_boundedConnection hm _ _ _ _)]
        have hh := mul_le_mul_left hc Z⁻¹
        convert hh using 1
        unfold insertionFactor Z K U
        ac_rfl
    _ = _ := by
      have hInv := ENNReal.mul_inv (a := currentMass g lam U true K 0)
        (b := currentMass g lam U false K 0) (Or.inr hfree.2.2.2.1.ne) (Or.inl hplus.2.2.2.1.ne)
      rw [← he, tangledSum_one hρ A hoff, show Z⁻¹ = _ from hInv, div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl

end Phi44.Proofs.GPPSPerc
