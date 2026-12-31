module

public import Phi44.Proofs.Foundations.GPPS.Limit.BondShift
public import Phi44.Proofs.Foundations.GPPS.Limit.PlusMixing

/-! # Spin-test mixing and invariance for exact lattice assignments -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSLimit

open GPPS

private noncomputable def localOrientedTest (E : Finset (Site × Fin 4))
    (n : Current (Option Site)) (z : bondSites E → ℝ) : ℝ :=
  let u (e : E) : bondSites E := ⟨e.val.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.property)⟩
  let v (e : E) : bondSites E := ⟨e.val.1 + unitVec e.val.2, Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun e => e.1 + unitVec e.2) e.property)⟩
  (∏ e : E, (z (u e) * z (v e)) ^ n (positiveBond e.val)) *
    Real.exp (-(∑ e : E, z (u e) * z (v e)))

private theorem localOrientedTest_continuous (E : Finset (Site × Fin 4)) (n : Current (Option Site)) :
    Continuous (localOrientedTest E n) := by
  unfold localOrientedTest
  fun_prop

private theorem localOrientedTest_eq (E : Finset (Site × Fin 4)) (n : Current (Option Site)) (φ : Field) :
    localOrientedTest E n (restrictTo (bondSites E) φ) = orientedTest E n φ := by
  unfold localOrientedTest orientedTest weakeningLog bondValue
  simp only [restrictTo, one_mul]
  rw [← Finset.attach_eq_univ]
  rw [Finset.prod_attach E (fun e => (φ e.1 * φ (e.1 + unitVec e.2)) ^ n (positiveBond e)),
    Finset.sum_attach E (fun e => φ e.1 * φ (e.1 + unitVec e.2))]

private theorem oriented_envelope (E : Finset (Site × Fin 4)) (n : Current (Option Site)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, |orientedTest E n φ| ≤ Real.exp (C * spinSquares (bondSites E) φ) := by
  let D : ℝ := ↑(∑ e ∈ E, n (positiveBond e))
  refine ⟨D + E.card, add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun φ => ?_⟩
  let S := spinSquares (bondSites E) φ
  have H (e : Site × Fin 4) (he : e ∈ E) : |bondValue e φ| ≤ Real.exp S :=
    (bondValue_le_spinSquares he φ).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp S))
  have hP : |∏ e ∈ E, bondValue e φ ^ n (positiveBond e)| ≤ Real.exp (D * S) := by
    rw [Finset.abs_prod, Real.exp_nat_mul, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [abs_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun e he =>
      pow_le_pow_left₀ (abs_nonneg _) (H e he) _
  unfold orientedTest
  rw [abs_mul, add_mul, Real.exp_add]
  have hE := (weakeningExp_envelope E (fun _ => 1)).2.2.2 φ
  have hE' : |Real.exp (weakeningLog E (fun _ => 1) φ)| ≤ Real.exp (↑E.card * S) := by
    simpa only [one_mul, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one] using hE
  exact mul_le_mul hP hE' (abs_nonneg _) (Real.exp_nonneg _)

private theorem oriented_memLp_plus
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    (E : Finset (Site × Fin 4)) (n : Current (Option Site)) :
    MemLp (orientedTest E n) 2 γ := by
  let V := bondSites E
  let f := localOrientedTest E n
  have hf := localOrientedTest_continuous E n
  obtain ⟨C, hC, htest⟩ := oriented_envelope E n
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * C)
  obtain ⟨B, _, hB⟩ := plus_box_exponential_moment hm hg lam N V
  have hbound (φ : Field) : f (restrictTo V φ) ^ 2 ≤ Real.exp ((N : ℝ) * spinSquares V φ) := by
    change localOrientedTest E n (restrictTo (bondSites E) φ) ^ 2 ≤ _
    rw [localOrientedTest_eq, ← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (htest φ) _).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN (spinSquares_nonneg V φ)
  have H := square_bound_at_limit (plus_box_convergence he hm hext hfkg hg lam hγ) hf
    (hB.mono fun r hr => (lintegral_mono fun φ => ENNReal.ofReal_le_ofReal (hbound φ)).trans hr)
  have heq : orientedTest E n = fun φ => f (restrictTo V φ) :=
    funext fun φ => (localOrientedTest_eq E n φ).symm
  have hmeas : Measurable (orientedTest E n) := by
    rw [heq]
    exact hf.measurable.comp (Measurable.of_eval fun x => measurable_pi_apply x.val)
  apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
  refine ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun φ => sq_nonneg (orientedTest E n φ))]
  have hh : (∫⁻ φ, ENNReal.ofReal (orientedTest E n φ ^ 2) ∂γ) ≤ ENNReal.ofReal B := by
    simpa only [localOrientedTest_eq] using H
  exact hh.trans_lt ENNReal.ofReal_lt_top

public theorem oriented_test_plus_covariance
    (he : GPPSCurrentExpansion.Stmt) (hm : GibbsMoments.Stmt)
    (hext : ExtremalMeasures.Stmt) (hfkg : FKGContinuous.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {γ : Measure Field} (hγ : IsLargestTemperedGibbs g lam γ)
    (E F : Finset (Site × Fin 4)) (n m : Current (Option Site)) :
    Tendsto (fun a : Site => spinCov γ (orientedTest E n) (orientedTest F m ∘ shiftField a))
      cofinite (𝓝 0) := by
  have hpm := plus_spin_mixing he hm hext hfkg hg lam hγ
  have hE : MemLp (fun φ => localOrientedTest E n (restrictTo (bondSites E) φ)) 2 γ := by
    simpa only [localOrientedTest_eq] using oriented_memLp_plus he hm hext hfkg hg lam hγ E n
  have hF : MemLp (fun φ => localOrientedTest F m (restrictTo (bondSites F) φ)) 2 γ := by
    simpa only [localOrientedTest_eq] using oriented_memLp_plus he hm hext hfkg hg lam hγ F m
  have H := hpm (bondSites E) (bondSites F) (localOrientedTest E n) (localOrientedTest F m)
    (localOrientedTest_continuous E n).measurable (localOrientedTest_continuous F m).measurable hE hF
  simpa only [localOrientedTest_eq, spinCov, Function.comp_apply] using H

public theorem oriented_test_free_covariance (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (E F : Finset (Site × Fin 4)) (n m : Current (Option Site)) :
    Tendsto (fun a : Site => spinCov (freeState g lam) (orientedTest E n)
      (orientedTest F m ∘ shiftField a)) cofinite (𝓝 0) := by
  have H := free_full_tests_mixing hm hGG hf hg lam (orientedTest_poly E n)
    (assignedCopies F m) Sigma.fst E F (fun _ => 1) (fun _ hi => assignedCopies_mem hi)
  change Tendsto (fun a : Site => spinCov (freeState g lam)
    (fun φ => (∏ e ∈ E, bondValue e φ ^ n (positiveBond e)) * Real.exp (weakeningLog E (fun _ => 1) φ))
    ((fun φ => (∏ e ∈ F, bondValue e φ ^ m (positiveBond e)) * Real.exp (weakeningLog F (fun _ => 1) φ)) ∘
      shiftField a)) cofinite (𝓝 0)
  simpa only [assignedCopies_prod] using H

public theorem oriented_test_free_shift (hm : GibbsMoments.Stmt)
    (hGG : GriffithsGinibre.Stmt) (hf : FreeStateExists.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) (E : Finset (Site × Fin 4))
    (n : Current (Option Site)) (a : Site) :
    (∫ φ, orientedTest E n (shiftField a φ) ∂freeState g lam) =
      ∫ φ, orientedTest E n φ ∂freeState g lam :=
  free_full_test_shift hm hGG hf hg lam (orientedTest_poly E n) E (fun _ => 1) a

public theorem oriented_test_plus_shift {γ : Measure Field} (hinv : IsTranslationInvariant γ)
    (E : Finset (Site × Fin 4)) (n : Current (Option Site)) (a : Site) :
    (∫ φ, orientedTest E n (shiftField a φ) ∂γ) = ∫ φ, orientedTest E n φ ∂γ := by
  have hm : Measurable (orientedTest E n) := by unfold orientedTest bondValue weakeningLog; fun_prop
  have hs : Measurable (shiftField a) := by unfold shiftField; fun_prop
  rw [← integral_map hs.aemeasurable hm.aestronglyMeasurable, hinv a]

end Phi44.Proofs.GPPSLimit
