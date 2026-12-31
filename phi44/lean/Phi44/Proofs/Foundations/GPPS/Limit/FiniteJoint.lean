module

public import Phi44.Proofs.Foundations.GPPS.Limit.FiniteLaw
public import Phi44.Proofs.Foundations.GPPS.Limit.LocalTangling

/-! # Finite-volume current events with local tangling observations -/

open MeasureTheory Set
open scoped ENNReal Classical

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

public abbrev BarePair := (Edge (Option Site) → ℕ) × (Edge (Option Site) → ℕ)
public abbrev BlockMatrix := ColouredPort Site → ColouredPort Site → Bool

/-- Total mass of the local numbered tanglings satisfying a labelled
block observation. -/
@[expose] public noncomputable def blockObservationMass (ρ : TanglingFamily)
    (L R : List (Port Site)) (T : Set BlockMatrix) : ℝ≥0∞ := by
  classical
  exact ∑ p : LocalTangling L.length R.length, if blockMatrix L R p ∈ T then ρ _ _ p else 0

private theorem restricted_block_product (U S : Finset Site) (hS : S ⊆ U)
    (f : Site → ℝ≥0∞) :
    (∏ x : U, if x.val ∈ S then f x.val else 1) = ∏ x ∈ S, f x := by
  classical
  rw [← Finset.prod_subtype U (fun _ => Iff.rfl) (fun x => if x ∈ S then f x else 1)]
  symm
  exact (Finset.prod_congr rfl fun x hx => (ite_eq_left hx).symm).trans
    (Finset.prod_subset hS fun _ _ h => ite_eq_right h)

private theorem sum_observed_tanglings {g lam : ℝ} {K : Edge (Option Site) → NNReal}
    {U S : Finset Site} (hS : S ⊆ U) {n m : Current (Option Site)} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ)
    (hn : currentWeight g lam U true K 0 n ≠ 0) (hm : currentWeight g lam U false K 0 m ≠ 0)
    (T : Site → Set BlockMatrix) :
    (∑' τ : LocalTanglings U n m 0 0,
      if ∀ x ∈ S, (labelTanglings U n m 0 0 τ).2 x ∈ T x
      then tanglingWeight ρ U n m 0 0 τ else 0) =
      ∏ x ∈ S, blockObservationMass ρ (portList U n 0 x) (portList U m 0 x) (T x) := by
  classical
  let G (x : U) (p : LocalTangling (portList U n 0 x).length (portList U m 0 x).length) :=
    x.val ∈ S → blockMatrix (portList U n 0 x) (portList U m 0 x) p ∈ T x
  have he (τ : LocalTanglings U n m 0 0) :
      (∀ x ∈ S, (labelTanglings U n m 0 0 τ).2 x ∈ T x) ↔ ∀ x : U, G x (τ x) := by
    constructor
    · intro h x hx
      rw [← labelTanglings_block τ x]
      exact h x hx
    · intro h x hx
      rw [labelTanglings_block τ (⟨x, hS hx⟩ : U)]
      exact h ⟨x, hS hx⟩ hx
  simp_rw [he]
  rw [sum_tanglingWeight_with_tests ρ U n m G, ← restricted_block_product U S hS]
  apply Finset.prod_congr rfl
  intro x _
  by_cases hx : x.val ∈ S
  · simp [G, hx, blockObservationMass]
  · obtain ⟨_, _, h⟩ := hρ
    simpa [G, hx] using (h _ _ (even_ports_of_weight_ne_zero hn x)
      (even_ports_of_weight_ne_zero hm x)).1

public theorem mixed_law_apply_atoms {g lam : ℝ} {ρ : TanglingFamily}
    (r : ℕ) {E : Set (TangledPair Site)} (hE : MeasurableSet E) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    mixedLaw g lam ρ r E =
      (currentMass g lam U true K 0 * currentMass g lam U false K 0)⁻¹ *
        ∑' n : Current (Option Site), ∑' m : Current (Option Site),
        ∑' τ : LocalTanglings U n m 0 0,
          if labelTanglings U n m 0 0 τ ∈ E then
            currentWeight g lam U true K 0 n * currentWeight g lam U false K 0 m *
              tanglingWeight ρ U n m 0 0 τ
          else 0 := by
  classical
  intro U K
  unfold mixedLaw
  simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hE]
  congr 1
  apply tsum_congr fun n => tsum_congr fun m => tsum_congr fun τ => ?_
  rw [Measure.dirac_apply' _ hE, Set.indicator_apply]
  dsimp only [U, K]
  by_cases h : labelTanglings (box r) n m 0 0 τ ∈ E <;> simp [h]

/-- GPPS Proposition 5.7's finite conditioning calculation. Once a bare
current event fixes the incident port lists, the block tests contribute
a fixed product of their local probabilities. -/
public theorem mixed_law_observed_blocks {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) (r : ℕ) (S : Finset Site) (hS : S ⊆ box r)
    (A : Set BarePair) (hA : MeasurableSet A) (T : Site → Set BlockMatrix)
    (hT : ∀ x ∈ S, MeasurableSet (T x)) (L R : Site → List (Port Site))
    (hLists : ∀ (n m : Current (Option Site)),
      currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n ≠ 0 →
      currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m ≠ 0 →
      ((n : Edge (Option Site) → ℕ), (m : Edge (Option Site) → ℕ)) ∈ A →
      ∀ x ∈ S, portList (box r) n 0 x = L x ∧ portList (box r) m 0 x = R x) :
    mixedLaw g lam ρ r {q | q.1 ∈ A ∧ ∀ x ∈ S, q.2 x ∈ T x} =
      mixedLaw g lam ρ r {q | q.1 ∈ A} * ∏ x ∈ S, blockObservationMass ρ (L x) (R x) (T x) := by
  classical
  let U := box r
  let K := latticeCoupling U (plusBoundary r)
  let wp := currentWeight g lam U true K 0
  let wf := currentWeight g lam U false K 0
  let C := ∏ x ∈ S, blockObservationMass ρ (L x) (R x) (T x)
  let E₀ : Set (TangledPair Site) := {q | q.1 ∈ A}
  let E : Set (TangledPair Site) := {q | q.1 ∈ A ∧ ∀ x ∈ S, q.2 x ∈ T x}
  have hE₀ : MeasurableSet E₀ := measurable_fst hA
  have hE : MeasurableSet E := by
    have hset : E = E₀ ∩ ⋂ x ∈ S, {q : TangledPair Site | q.2 x ∈ T x} := by
      ext q
      simp [E, E₀]
    rw [hset]
    exact hE₀.inter (Finset.measurableSet_biInter S fun x hx =>
      ((measurable_pi_apply x).comp measurable_snd) (hT x hx))
  change mixedLaw g lam ρ r E = mixedLaw g lam ρ r E₀ * C
  rw [mixed_law_apply_atoms r hE, mixed_law_apply_atoms r hE₀, mul_assoc]
  congr 1
  simp only [← ENNReal.tsum_mul_right]
  apply tsum_congr fun n => tsum_congr fun m => ?_
  by_cases hn : wp n = 0
  · have hn' : currentWeight g lam (box r) true (latticeCoupling (box r) (plusBoundary r)) 0 n = 0 := hn
    simp [hn']
  by_cases hm : wf m = 0
  · have hm' : currentWeight g lam (box r) false (latticeCoupling (box r) (plusBoundary r)) 0 m = 0 := hm
    simp [hm']
  by_cases ha : ((n : Edge (Option Site) → ℕ), (m : Edge (Option Site) → ℕ)) ∈ A
  · have hC :
      (∑' τ : LocalTanglings U n m 0 0,
        if ∀ x ∈ S, (labelTanglings U n m 0 0 τ).2 x ∈ T x
        then tanglingWeight ρ U n m 0 0 τ else 0) = C := by
      rw [sum_observed_tanglings hS hρ hn hm T]
      apply Finset.prod_congr rfl
      intro x hx
      obtain ⟨hL, hR⟩ := hLists n m hn hm ha x hx
      rw [hL, hR]
    have h₀ (τ : LocalTanglings (box r) n m 0 0) : labelTanglings (box r) n m 0 0 τ ∈ E₀ := ha
    have h₁ (τ : LocalTanglings (box r) n m 0 0) : labelTanglings (box r) n m 0 0 τ ∈ E ↔
        ∀ x ∈ S, (labelTanglings (box r) n m 0 0 τ).2 x ∈ T x := and_iff_right ha
    simp only [h₀, h₁, ite_true]
    trans ∑' τ : LocalTanglings (box r) n m 0 0,
      wp n * wf m * (if ∀ x ∈ S, (labelTanglings (box r) n m 0 0 τ).2 x ∈ T x
        then tanglingWeight ρ (box r) n m 0 0 τ else 0)
    · apply tsum_congr
      intro τ
      split_ifs
      · rfl
      · rw [mul_zero]
    · rw [ENNReal.tsum_mul_left]
      have hC' : (∑' τ : LocalTanglings (box r) n m 0 0,
        if ∀ x ∈ S, (labelTanglings (box r) n m 0 0 τ).2 x ∈ T x
        then tanglingWeight ρ (box r) n m 0 0 τ else 0) = C := hC
      rw [hC']
      change wp n * wf m * C = ∑' τ : LocalTanglings U n m 0 0,
        wp n * wf m * tanglingWeight ρ U n m 0 0 τ * C
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, sum_tanglingWeight hρ hn hm, mul_one]
  · have h₀ (τ : LocalTanglings (box r) n m 0 0) : labelTanglings (box r) n m 0 0 τ ∉ E₀ := ha
    have h₁ (τ : LocalTanglings (box r) n m 0 0) : labelTanglings (box r) n m 0 0 τ ∉ E :=
      fun h => ha h.1
    simp only [h₀, h₁, ite_false, tsum_zero, zero_mul]

end Phi44.Proofs.GPPSLimit
