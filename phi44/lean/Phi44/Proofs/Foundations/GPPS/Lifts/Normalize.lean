module

public import Phi44.Proofs.Foundations.GPPS.Lifts.Expansion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Normalizing the lift weights at each ordinary site -/

open Finset Phi44.GPPS
open scoped ENNReal NNReal

namespace Phi44.Proofs.GPPS.Lifts

variable {V : Type} {N : ℕ} {U : Finset V} {ghost : Bool} {n : Current (Option V)}

private theorem sum_site_eq_one {y : V} (hy : y ∈ U) : by
  classical
  exact (∑ x : U, if x.val = y then 1 else 0 : ℕ) = 1 := by
  classical
  rw [sum_eq_single (⟨y, hy⟩ : U)]
  · simp
  · intro x _ hx
    exact ite_eq_right fun h => hx (Subtype.ext h)
  · simp

private theorem endpoint_count (e : Edge (Option V)) (nd : ¬ e.IsDiag)
    (hv : ∀ x ∈ e, InVolume U ghost x) : by
  classical
  exact (∑ x : U, if some x.val ∈ e then 1 else 0 : ℕ) = if none ∈ e then 1 else 2 := by
  classical
  induction e using Sym2.ind with
  | _ y z =>
    cases y with
    | none =>
      cases z with
      | none => exact (nd rfl).elim
      | some z =>
        have hz : z ∈ U := hv _ (Sym2.mem_mk_right _ _)
        simpa [Sym2.mem_iff] using sum_site_eq_one hz
    | some y =>
      have hy : y ∈ U := hv _ (Sym2.mem_mk_left _ _)
      cases z with
      | none => simpa [Sym2.mem_iff] using sum_site_eq_one hy
      | some z =>
        have hz : z ∈ U := hv _ (Sym2.mem_mk_right _ _)
        have hne : y ≠ z := fun h => nd (congrArg some h)
        have h (x : U) : (if some x.val ∈ s(some y, some z) then (1 : ℕ) else 0) =
            (if x.val = y then 1 else 0) + (if x.val = z then 1 else 0) := by
          by_cases h₁ : x.val = y <;> by_cases h₂ : x.val = z
          · exact (hne (h₁.symm.trans h₂)).elim
          · simp [Sym2.mem_iff, h₁, hne]
          · simp [Sym2.mem_iff, h₂, hne.symm]
          · simp [Sym2.mem_iff, h₁, h₂]
        simp_rw [h]
        rw [sum_add_distrib, sum_site_eq_one hy, sum_site_eq_one hz]
        simp [Sym2.mem_iff]

private theorem sum_degree (hn : Supported U ghost n) : by
  classical
  exact (∑ x : U, degree n (some x.val)) =
      ∑ e : n.support, (if none ∈ e.val then 1 else 2) * n e.val := by
  classical
  have hd (x : U) : degree n (some x.val) =
      ∑ e : n.support, (if some x.val ∈ e.val then 1 else 0) * n e.val := by
    unfold degree Finsupp.sum
    rw [← sum_attach n.support]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : some x.val ∈ e.val <;> simp [h, (hn e.val e.property).1]
  simp_rw [hd]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← sum_mul, endpoint_count e.val (hn e.val e.property).1 (hn e.val e.property).2]

private theorem exterior_coefficient (hn : Supported U ghost n)
    (g : ℝ) (N : ℕ) (K : Edge (Option V) → ℝ≥0) :
    (∏ e : n.support, extIntensity g N K e.val ^ n e.val / ((n e.val).factorial : ℝ≥0∞)) =
      bondWeight (cutCoupling K U ghost) n *
        ENNReal.ofReal (spinScale g N) ^ (∑ x : U, degree n (some x.val)) := by
  classical
  have hw : bondWeight (cutCoupling K U ghost) n = ∏ e : n.support,
      if e.val.IsDiag then 0 else
        (cutCoupling K U ghost e.val : ℝ≥0∞) ^ n e.val / ((n e.val).factorial : ℝ≥0∞) := by
    unfold bondWeight Finsupp.prod
    rw [← prod_attach n.support]
    apply Finset.prod_congr rfl
    intro e _
    by_cases h : e.val.IsDiag <;> simp [h]
  rw [hw, sum_degree hn, ← Finset.prod_pow_eq_pow_sum, ← prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  have he := hn e.val e.property
  have hc : cutCoupling K U ghost e.val = K e.val := by
    unfold cutCoupling
    exact ite_eq_left he.2
  rw [hc, ite_eq_right he.1]
  simp only [extIntensity, mul_pow, ← pow_mul, div_eq_mul_inv]
  ring

/-- The factor in GPPS (3.5), with the same denominator for both subclasses. -/
@[expose] public noncomputable def normFactor (g lam : ℝ) (N : ℕ) (U : Finset V)
    (A : Moment V) : ℝ≥0∞ :=
  radius g N ^ (∑ x ∈ U, A x) / blockMass g lam N ∅ ^ U.card

private theorem coefficient_product (g lam : ℝ) (N : ℕ) (A : Moment V) :
    normFactor g lam N U A *
        ENNReal.ofReal (spinScale g N) ^ (∑ x : U, degree n (some x.val)) =
      ∏ x : U, radius g N ^ A x.val *
        ENNReal.ofReal (spinScale g N) ^ degree n (some x.val) / blockMass g lam N ∅ := by
  classical
  have ha : ∑ x ∈ U, A x = ∑ x : U, A x.val := (Finset.sum_attach U _).symm
  have hz : (∏ _ : U, (blockMass g lam N ∅)⁻¹) = (blockMass g lam N ∅ ^ U.card)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ENNReal.inv_pow]
  simp only [normFactor, ha, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hz]
  ring

@[expose] public def EndpointTest (onlyGood : Bool) {d a : ℕ}
    (f : Fin d → Fin N) : Prop :=
  onlyGood = true → GoodEndpoints (blockMarks N 0 a) f

private theorem localMass_sum (g lam : ℝ) (N a d : ℕ) (onlyGood : Bool) : by
    classical
    exact localMass g lam N a d (EndpointTest (a := a) onlyGood) =
      ∑ f : Fin d → Fin N,
        if EndpointTest (a := a) onlyGood f then radius g N ^ a *
          ENNReal.ofReal (spinScale g N) ^ d *
          (blockMass g lam N (toggleMarks (blockMarks N 0 a) f) / blockMass g lam N ∅)
        else 0 := by
  classical
  simp only [localMass, Finset.mul_sum, mul_ite, mul_zero]

public theorem normalized_labeled (hn : Supported U ghost n) (onlyGood : Bool)
    (g lam : ℝ) (K : Edge (Option V) → ℝ≥0) (A : Moment V) :
    normFactor g lam N U A * rawMass g lam N U ghost K A n (fun P => onlyGood = true → P) =
      bondWeight (cutCoupling K U ghost) n *
        ∏ x : U, localMass g lam N (A x.val) (degree n (some x.val))
          (EndpointTest (a := A x.val) onlyGood) := by
  classical
  rw [raw_labeled hn, exterior_coefficient hn]
  rw [← mul_assoc, mul_left_comm (normFactor g lam N U A), mul_assoc,
    coefficient_product]
  simp_rw [localMass_sum]
  rw [Fintype.prod_sum]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  let F (f : (x : U) → Fin (degree n (some x.val)) → Fin N) :=
    ∏ x : U, if EndpointTest (a := A x.val) onlyGood (f x) then radius g N ^ A x.val *
      ENNReal.ofReal (spinScale g N) ^ degree n (some x.val) *
      (blockMass g lam N (toggleMarks (blockMarks N 0 (A x.val)) (f x)) /
        blockMass g lam N ∅)
    else 0
  trans ∑' w, F (wordEquiv hn w)
  · apply tsum_congr
    intro w
    unfold F
    rw [propext (word_good hn A w), mul_ite, mul_zero]
    let H (x : U) := EndpointTest (a := A x.val) onlyGood (wordEquiv hn w x)
    have he : (onlyGood = true →
        ∀ x : U, GoodEndpoints (blockMarks N 0 (A x.val)) (wordEquiv hn w x)) ↔ ∀ x, H x := by
      unfold H EndpointTest
      exact ⟨fun h x ht => h ht x, fun h ht x => h x ht⟩
    rw [propext he]
    by_cases hh : ∀ x : U, H x
    · rw [ite_eq_left hh, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro x _
      rw [word_marks hn, ite_eq_left (hh x), div_eq_mul_inv, div_eq_mul_inv]
      ring
    · rw [ite_eq_right hh]
      obtain ⟨x, hx⟩ := not_forall.mp hh
      exact (Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)).symm
  · exact ((wordEquiv hn).tsum_eq F).trans (tsum_fintype F)

end Phi44.Proofs.GPPS.Lifts
