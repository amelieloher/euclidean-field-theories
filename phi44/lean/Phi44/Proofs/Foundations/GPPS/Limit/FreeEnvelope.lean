module

public import Phi44.Proofs.Foundations.GPPS.Limit.BondTests
public import Phi44.Statements.Foundations.P1.Gibbs

/-! # Uniform exponential envelopes for free-state tests -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

/-- The box estimates at lowered masses pass to each free-state marginal
with a bound depending only on the cardinality of its set of sites. -/
public theorem free_exponential_envelope (hm : GibbsMoments.Stmt)
    (hf : FreeStateExists.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ) (N d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ V : Finset Site, V.card ≤ d →
      (∫⁻ φ, ENNReal.ofReal (Real.exp ((N : ℝ) * ∑ y ∈ V, φ y ^ 2))
        ∂freeState g lam) ≤ ENNReal.ofReal B := by
  let : IsProbabilityMeasure (freeState g lam) := (hf g hg lam).2.1
  obtain ⟨C, hC⟩ := local_exponential_moment hm hg lam 0 N
  refine ⟨Real.exp ((N : ℝ) * (max C 0 * d)), Real.exp_nonneg _, ?_⟩
  intro V hV
  let f (φ : Field) := Real.exp ((N : ℝ) * ∑ y ∈ V, φ y ^ 2)
  have heq (φ : Field) :
      bondRemovalTest (Finset.univ : Finset V) id id (fun _ => -(N : ℝ)) (fun _ => 0)
        (restrictTo V φ) = f φ := by
    unfold bondRemovalTest f
    simp only [pow_zero, Finset.prod_const_one, one_mul, neg_mul, Finset.sum_neg_distrib,
      neg_neg, id_eq]
    rw [← Finset.attach_eq_univ]
    simp only [restrictTo, mul_assoc, ← pow_two, ← Finset.mul_sum]
    rw [Finset.sum_attach V (fun y => φ y ^ 2)]
  have h := free_bond_removal_test_limit hm hg lam (hf g hg lam).2.2
    (Finset.univ : Finset V) id id (fun _ => -(N : ℝ)) (fun _ => 0)
  rw [show (fun φ => bondRemovalTest (Finset.univ : Finset V) id id (fun _ => -(N : ℝ))
      (fun _ => 0) (restrictTo V φ)) = f from funext heq] at h
  have hf0 : ∀ φ, 0 ≤ f φ := fun _ => Real.exp_nonneg _
  have hx : (∫ φ, f φ ∂freeState g lam) ≤ Real.exp ((N : ℝ) * (max C 0 * d)) := by
    apply le_of_tendsto h.2.2
    filter_upwards [(eventually_all_finset V).mpr (fun x _ => eventually_mem_box x)] with r hr
    have H := hC (box r) V hr 0 0 (fun x _ => by simp)
    have Hb : (∫⁻ φ, ENNReal.ofReal (f φ) ∂boxGibbs g lam r) ≤
        ENNReal.ofReal (Real.exp ((N : ℝ) * (max C 0 * d))) := by
      refine (by simpa [f, boxGibbs] using H :
        (∫⁻ φ, ENNReal.ofReal (f φ) ∂boxGibbs g lam r) ≤
          ENNReal.ofReal (Real.exp ((N : ℝ) * (C * V.card)))).trans ?_
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact mul_le_mul (le_max_left _ _) (by exact_mod_cast hV)
        (Nat.cast_nonneg _) (le_max_right _ _)
    have hm' : Measurable f := by unfold f; fun_prop
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hm'.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top Hb
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ hf0)]
  exact ENNReal.ofReal_le_ofReal hx

/-- Real-valued versions of the exponential envelopes are integrable
and retain the same cardinality bound. -/
public theorem free_integrable_exp_squares (hm : GibbsMoments.Stmt)
    (hf : FreeStateExists.Stmt) {g : ℝ} (hg : 0 < g) (lam C : ℝ) (d : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ V : Finset Site, V.card ≤ d →
      let f (φ : Field) := Real.exp (C * ∑ y ∈ V, φ y ^ 2)
      Integrable f (freeState g lam) ∧ (∫ φ, f φ ∂freeState g lam) ≤ B := by
  obtain ⟨N, hN⟩ := exists_nat_ge C
  obtain ⟨B, hB, h⟩ := free_exponential_envelope hm hf hg lam N d
  refine ⟨B, hB, fun V hV => ?_⟩
  let f (φ : Field) := Real.exp (C * ∑ y ∈ V, φ y ^ 2)
  have hnon : ∀ φ, 0 ≤ f φ := fun _ => Real.exp_nonneg _
  have hmeas : Measurable f := by unfold f; fun_prop
  have hL : (∫⁻ φ, ENNReal.ofReal (f φ) ∂freeState g lam) ≤ ENNReal.ofReal B := by
    refine (lintegral_mono fun φ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)).trans (h V hV)
    exact mul_le_mul_of_nonneg_right hN (Finset.sum_nonneg fun y _ => sq_nonneg (φ y))
  have hi : Integrable f (freeState g lam) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnon)]
    exact hL.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnon) hmeas.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hL

/-- An exponential bound in finitely many spin squares suffices for
absolute integrability in the free state. -/
public theorem free_integrable_of_exp_squares (hm : GibbsMoments.Stmt)
    (hf : FreeStateExists.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (V : Finset Site) {f : Field → ℝ} (hfm : Measurable f) {B C : ℝ}
    (hbound : ∀ φ, |f φ| ≤ B * Real.exp (C * ∑ y ∈ V, φ y ^ 2)) :
    Integrable f (freeState g lam) := by
  obtain ⟨_, _, h⟩ := free_integrable_exp_squares hm hf hg lam C V.card
  exact ((h V le_rfl).1.const_mul B).mono' hfm.aestronglyMeasurable
    (ae_of_all _ fun φ => by simpa only [Real.norm_eq_abs] using hbound φ)

end Phi44.Proofs.GPPSLimit
