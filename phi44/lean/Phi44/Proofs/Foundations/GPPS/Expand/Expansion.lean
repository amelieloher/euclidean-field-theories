module

public import Phi44.Proofs.Foundations.GPPS.Expand.Bonds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! The integrated current expansion for a real bond coefficient on a finite volume. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal Classical

namespace Phi44.Proofs.GPPSExpand

open GPPS

variable {V : Type} {U : Finset V}

/-- Admissible ambient bonds for the finite volume with the ghost present. -/
@[expose] def admissible (U : Finset V) (e : Edge (Option V)) : Prop :=
  ¬ e.IsDiag ∧ ∀ z ∈ e, z.elim True (· ∈ U)

/-- Real current coefficients with zero factors on inadmissible occupied bonds. -/
@[expose] def realWeight (g lam : ℝ) (U : Finset V) (K : Edge (Option V) → ℝ)
    (A : Moment V) (n : Current (Option V)) : ℝ := by
  classical
  exact if HasSources U A n then
    (n.prod fun e k => if admissible U e then K e ^ k / (k.factorial : ℝ) else 0) *
      ∏ x ∈ U, singleMoment g lam (degree n (some x) + A x)
  else 0

/-- The full log density obtained from the unordered bonds. -/
@[expose] def volumeLog (g lam : ℝ) (U : Finset V) (K : Edge (Option V) → ℝ) (φ : U → ℝ) : ℝ :=
  referenceLog g lam φ + ∑ e : Bond U, interaction left right (K ∘ bondEmbedding U) e φ

theorem continuous_volumeLog (g lam : ℝ) (U : Finset V) (K : Edge (Option V) → ℝ) :
    Continuous (volumeLog g lam U K) :=
  (continuous_referenceLog g lam).add
    (continuous_finsetSum Finset.univ fun e _ => continuous_interaction left right _ e)

theorem integrable_volumeLog_monomial {g : ℝ} (hg : 0 < g) (lam : ℝ) (K : Edge (Option V) → ℝ)
    (A : Moment V) :
    Integrable (fun φ => Real.exp (volumeLog g lam U K φ) * monomial U A φ) :=
  integrable_volume_interaction hg lam left right (K ∘ bondEmbedding U) (fun i => A i.val)

theorem integrable_volumeLog {g : ℝ} (hg : 0 < g) (lam : ℝ) (K : Edge (Option V) → ℝ) :
    Integrable (fun φ => Real.exp (volumeLog g lam U K φ)) := by
  simpa only [monomial, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] using
    integrable_volumeLog_monomial (U := U) hg lam K 0

private theorem realWeight_off_range (g lam : ℝ) (K : Edge (Option V) → ℝ) (A : Moment V)
    (n : Current (Option V)) (hn : n ∉ Set.range (toCurrent U)) :
    realWeight g lam U K A n = 0 := by
  classical
  rw [mem_range_toCurrent, Set.not_subset] at hn
  obtain ⟨e, he, he'⟩ := hn
  have hea : ¬ admissible U e := mt (mem_range_bondEmbedding e).mpr he'
  unfold realWeight
  split
  · have hp : (n.prod fun e k => if admissible U e then K e ^ k / (k.factorial : ℝ) else 0) = 0 :=
      Finsupp.prod_eq_zero_iff.mpr ⟨e, he, ite_eq_right_iff.mpr (fun h => (hea h).elim)⟩
    rw [hp, zero_mul]
  · rfl

private theorem realWeight_toCurrent {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (K : Edge (Option V) → ℝ) (A : Moment V) (n : Bond U → ℕ) :
    realWeight g lam U K A (toCurrent U n) =
      (∏ e, K (bondEmbedding U e) ^ n e / (n e).factorial) *
        ∏ i : U, singleMoment g lam (endpointCount left right n i + A i.val) := by
  classical
  by_cases h : HasSources U A (toCurrent U n)
  · rw [realWeight, ite_eq_left h, ← Finset.prod_coe_sort]
    simp_rw [toCurrent_degree]
    congr 1
    rw [toCurrent, Finsupp.prod_embDomain]
    have ha (e : Bond U) : admissible U (bondEmbedding U e) :=
      (mem_range_bondEmbedding _).mp ⟨e, rfl⟩
    simp only [ha, ite_true]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
  · rw [realWeight, ite_eq_right h]
    simp only [HasSources, not_forall] at h
    obtain ⟨x, hx, hp⟩ := h
    let i : U := ⟨x, hx⟩
    have hc : endpointCount left right n i % 2 ≠ A x % 2 := by
      rwa [← toCurrent_degree]
    have ho : Odd (endpointCount left right n i + A i.val) := by
      apply Nat.odd_iff.mpr
      change (endpointCount left right n i + A x) % 2 = 1
      omega
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (singleMoment_odd hg lam ho), mul_zero]

/-- GPPS Proposition 3.1, p. 20. The integrated coefficients sum to the spin integral
divided by the product of reference partition functions. -/
theorem hasSum_realWeight {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (K : Edge (Option V) → ℝ) (A : Moment V) :
    HasSum (realWeight g lam U K A)
      ((∫ φ, Real.exp (volumeLog g lam U K φ) * monomial U A φ) /
        (singlePartition g lam ^ Fintype.card U)) := by
  classical
  apply (toCurrent_injective U).hasSum_iff (realWeight_off_range g lam K A)
    |>.mp
  change HasSum (fun n => realWeight g lam U K A (toCurrent U n)) _
  simp_rw [realWeight_toCurrent hg lam]
  exact hasSum_volume_moments hg lam left right (K ∘ bondEmbedding U) (fun i => A i.val)

/-- Integrability, positivity and the expectation ratio for the spin law in unordered coordinates. -/
theorem tilted_volume (g : ℝ) (hg : 0 < g) (lam : ℝ)
    (K : Edge (Option V) → ℝ) (A : Moment V) :
    IsProbabilityMeasure (volume.tilted (volumeLog g lam U K)) ∧
    Integrable (monomial U A) (volume.tilted (volumeLog g lam U K)) ∧
    0 < (∑' n, realWeight g lam U K 0 n) ∧
    (∫ φ, monomial U A φ ∂volume.tilted (volumeLog g lam U K)) =
      (∑' n, realWeight g lam U K A n) / (∑' n, realWeight g lam U K 0 n) := by
  have hz := integrable_volumeLog (U := U) hg lam K
  have hp := integral_exp_pos hz
  have hsingle := pow_pos (singlePartition_pos hg lam) (Fintype.card U)
  have hzero := (hasSum_realWeight (U := U) hg lam K 0).tsum_eq
  simp only [monomial, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hzero
  refine ⟨isProbabilityMeasure_tilted hz, (integrable_tilted_iff hz (monomial U A)).mpr
    (integrable_volumeLog_monomial hg lam K A), ?_, ?_⟩
  · rw [hzero]
    exact div_pos hp hsingle
  · rw [(hasSum_realWeight hg lam K A).tsum_eq, hzero, integral_tilted]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_right_comm (Real.exp _), integral_mul_const]
    field_simp [hp.ne', hsingle.ne']

/-- The product of reference densities is the exponential of the sum of their logarithms. -/
theorem prod_singleWeight (g lam : ℝ) (φ : U → ℝ) :
    (∏ x : U, singleWeight g lam (φ x)) = ENNReal.ofReal (Real.exp (referenceLog g lam φ)) := by
  unfold singleWeight referenceLog logDensity
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

/-- The spin integrand on the pair of endpoints of an unordered bond. -/
@[expose] def edgeProduct (φ : U → ℝ) (e : Edge (Option U)) : ℝ :=
  Sym2.lift ⟨fun x y => pinned φ x * pinned φ y, fun _ _ => mul_comm _ _⟩ e

theorem edgeProduct_mk (φ : U → ℝ) (x y : Option U) :
    edgeProduct φ s(x, y) = pinned φ x * pinned φ y := rfl

/-- Ordered-coordinate form of the bond term, used in the fixed spin densities. -/
theorem volumeLog_pairs (g lam : ℝ) (K : Edge (Option V) → ℝ) (φ : U → ℝ) :
    volumeLog g lam U K φ = referenceLog g lam φ +
      (∑ p ∈ Finset.univ.filter (fun p : Option U × Option U => p.1 ≠ p.2),
        K s(p.1.map Subtype.val, p.2.map Subtype.val) * pinned φ p.1 * pinned φ p.2) / 2 := by
  classical
  unfold volumeLog
  congr 1
  let F : Sym2 (Option U) → ℝ :=
    fun e => K (e.map (Option.map Subtype.val)) * edgeProduct φ e
  have h := sum_unordered F
  have he (e : Bond U) : interaction left right (K ∘ bondEmbedding U) e φ = F e.val := by
    change K (bondEmbedding U e) * (pinned φ (left e) * pinned φ (right e)) =
      K (bondEmbedding U e) * edgeProduct φ e.val
    rw [← edgeProduct_mk, bond_mk_endpoints]
  simp_rw [he]
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [F, Sym2.map_mk, edgeProduct_mk, mul_assoc]

end Phi44.Proofs.GPPSExpand
