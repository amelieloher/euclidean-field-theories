module

public import SigmaModel.Proofs.Stable.Free.Site
import Mathlib.MeasureTheory.Integral.Pi

/-! `RotorFreeCoefficients`: the factorial bound and the moment limit at L6493–L6495. -/

public section

open Filter Finset MeasureTheory MvPolynomial
open scoped Topology

namespace SigmaModel

noncomputable section

namespace RotorFree

private def siteIndex {V : Type*} {n : ℕ} (a : V × Fin n →₀ ℕ) (i : V) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => a (i, j))

private theorem siteIndex_apply {V : Type*} {n : ℕ} (a : V × Fin n →₀ ℕ) (i : V)
    (j : Fin n) : siteIndex a i j = a (i, j) :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j => a (i, j))) j

private theorem sum_siteIndices_apply {V : Type*} [Fintype V] {n : ℕ}
    (b : V → Fin n →₀ ℕ) (i : V) (j : Fin n) :
    (∑ v, Finsupp.mapDomain (Prod.mk v) (b v)) (i, j) = b i j := by
  classical
  rw [Finsupp.finsetSum_apply, sum_eq_single_of_mem i (mem_univ _)]
  · exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => congrArg Prod.snd h) _ _
  · intro v _ hv
    exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨_, h⟩ => hv (congrArg Prod.fst h))

private theorem sum_siteIndices_eq_iff {V : Type*} [Fintype V] {n : ℕ}
    (b : V → Fin n →₀ ℕ) (a : V × Fin n →₀ ℕ) :
    (∑ i, Finsupp.mapDomain (Prod.mk i) (b i)) = a ↔ ∀ i, b i = siteIndex a i := by
  constructor
  · intro h i
    ext j
    simpa only [sum_siteIndices_apply, siteIndex_apply] using
      congrArg (fun f : V × Fin n →₀ ℕ => f (i, j)) h
  · intro h
    ext ⟨i, j⟩
    rw [sum_siteIndices_apply, h i, siteIndex_apply]

private theorem product_monomial {ι σ : Type*} (s : Finset ι) (b : ι → σ →₀ ℕ)
    (c : ι → ℂ) :
    (∏ i ∈ s, monomial (b i) (c i)) = monomial (∑ i ∈ s, b i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, prod_insert hi, monomial_mul_monomial]

private theorem coeff_product_sites {V : Type*} [Fintype V] {n : ℕ}
    (p : V → MvPolynomial (Fin n) ℂ) (a : V × Fin n →₀ ℕ) :
    (∏ i, rename (Prod.mk i) (p i)).coeff a = ∏ i, (p i).coeff (siteIndex a i) := by
  classical
  have hsum (i : V) : rename (Prod.mk i) (p i) = ∑ b : (p i).support,
      monomial (Finsupp.mapDomain (Prod.mk i) (b : Fin n →₀ ℕ)) ((p i).coeff b) := by
    conv_lhs => rw [(p i).as_sum]
    simp only [map_sum, rename_monomial, ← sum_attach (p i).support]
    rfl
  simp_rw [hsum, Fintype.prod_sum]
  simp only [coeff_sum, product_monomial, coeff_monomial, sum_siteIndices_eq_iff]
  by_cases h : ∀ i, siteIndex a i ∈ (p i).support
  · let b : (i : V) → (p i).support := fun i => ⟨siteIndex a i, h i⟩
    rw [sum_eq_single_of_mem b (mem_univ _)]
    · simp [b]
    · intro c _ hc
      refine ite_eq_right fun he => hc ?_
      funext i
      exact Subtype.ext (he i)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : (∏ i, (p i).coeff (siteIndex a i)) = 0 :=
      prod_eq_zero (mem_univ i) (notMem_support_iff.mp hi)
    rw [hz]
    refine sum_eq_zero fun b _ => ?_
    have hn : ¬ ∀ v, (b v : Fin n →₀ ℕ) = siteIndex a v := by
      intro he
      exact hi (he i ▸ (b i).property)
    rw [ite_eq_right hn]

private theorem map_rotorSiteFactor {V : Type*} (d : ℕ) (i : V) (N : ℕ) :
    map Complex.ofRealHom (rotorSiteFactor (d := d) i N 0) =
      rename (Prod.mk i) (sitePolynomial d N) := by
  simp only [rotorSiteFactor, sitePolynomial, Pi.zero_apply, C_0, add_zero,
    Bg.laguerreFactor, map_sum, map_mul, map_pow, lorentzSquare, lorentzPair,
    Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    RingHom.comp_apply, map_C, map_sub, map_X, rename_C, rename_X]

private theorem factorialWeight_sites {V : Type*} [Fintype V] {n : ℕ}
    (a : V × Fin n →₀ ℕ) :
    factorialWeight a = ∏ i, factorialWeight (siteIndex a i) := by
  simp only [factorialWeight_eq_prod, siteIndex_apply, Fintype.prod_prod_type]

private theorem integral_signedMonomial_sites {V : Type*} [Fintype V] {d : ℕ}
    (a : V × Fin (d + 1) →₀ ℕ) :
    (∫ q, signedMonomial a q ∂productUnif V (d + 1)) =
      ∏ i, ∫ q, spinPower (siteIndex a i) q ∂sphUnif (d + 1) := by
  have := isProbabilityMeasure_sphUnif (Nat.zero_lt_succ d)
  have h (q : Config V (d + 1)) : signedMonomial a q = ∏ i, spinPower (siteIndex a i) (q i) := by
    rw [signedMonomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
    simp only [spinPower, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), siteIndex_apply]
  simp_rw [h, productUnif]
  exact integral_fintype_prod_eq_prod _

private theorem coeff_rotorProduct {V : Type*} [Fintype V] {d : ℕ}
    (N : V → ℕ) (a : V × Fin (d + 1) →₀ ℕ) :
    ((rotorProduct N).coeff a : ℂ) =
      (∏ i, (cutoff (N i) ((siteIndex a i).degree / 2) : ℂ)) *
        ((∫ q, signedMonomial a q ∂productUnif V (d + 1)) / (factorialWeight a : ℂ)) := by
  change Complex.ofRealHom _ = _
  rw [← coeff_map, rotorProduct, map_prod]
  simp_rw [map_rotorSiteFactor]
  rw [coeff_product_sites]
  simp_rw [coeff_sitePolynomial, prod_mul_distrib, prod_div_distrib,
    integral_signedMonomial_sites, factorialWeight_sites, Complex.ofReal_prod]

private theorem tendsto_eval_atTop {V : Type*} (i : V) :
    Tendsto (fun N : V → ℕ => N i) atTop atTop :=
  (show Monotone (fun N : V → ℕ => N i) from fun _ _ h => h i).tendsto_atTop_atTop
    (fun n => ⟨fun _ => n, le_rfl⟩)

end RotorFree

open RotorFree

theorem RotorFreeCoefficients.proof : RotorFreeCoefficients.Stmt := by
  classical
  intro d V _ a f m
  have hm : m = signedMonomial a := by
    funext q
    apply prod_congr rfl
    intro j _
    have hj : j.2.val = 0 ↔ j.2 = 0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [signedCoordinate, hj]
  have hf : f = factorialWeight a := rfl
  rw [hm, hf]
  constructor
  · intro N
    rw [← Complex.norm_real, coeff_rotorProduct, norm_mul, norm_prod, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (factorialWeight_pos a).le, inv_eq_one_div]
    refine (mul_le_of_le_one_left
      (div_nonneg (norm_nonneg _) (factorialWeight_pos a).le) ?_).trans ?_
    · exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg _ _)]
        exact cutoff_le_one _ _
    · exact div_le_div_of_nonneg_right (norm_integral_signedMonomial_le a)
        (factorialWeight_pos a).le
  · simp_rw [coeff_rotorProduct]
    have h (i : V) :
        Tendsto (fun N : V → ℕ => (cutoff (N i) ((siteIndex a i).degree / 2) : ℂ))
          atTop (𝓝 1) := by
      have hc : Tendsto Complex.ofReal (𝓝 (1 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa using Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)).tendsto
      exact hc.comp ((tendsto_cutoff _).comp (tendsto_eval_atTop i))
    simpa using (tendsto_finsetProd univ (fun i _ => h i)).mul_const
      ((∫ q, signedMonomial a q ∂productUnif V (d + 1)) / (factorialWeight a : ℂ))

end

end SigmaModel
