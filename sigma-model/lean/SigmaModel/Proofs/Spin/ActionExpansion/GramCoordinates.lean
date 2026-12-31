module

public import SigmaModel.Statements.Spin.Pairings
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Gram coordinates and ordered monomials for SpinActionExpansion

L3477 uses Gram expressions with degree two and four after pulling back to
the local tangent coordinates.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {J K E : Type} [Fintype J] [Fintype K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The Gram matrix expressed in the local tangent vectors. -/
@[expose] def localGram (u : K → E) (i : K × K) : ℝ := inner ℝ (u i.1) (u i.2)

omit [Fintype K] in
private theorem sum_single_map [DecidableEq J] (L : (J → ℝ) →L[ℝ] (K → E)) (z : J → ℝ) :
    L z = ∑ j, z j • L (Pi.single j 1) := by
  have he (j : J) : z j • Pi.single j (1 : ℝ) = Pi.single j (z j) := by
    ext i
    by_cases h : i = j <;> simp [h]
  calc
    L z = L (∑ j, Pi.single j (z j)) :=
      congrArg L (LinearMap.sum_single_apply (fun _ : J => ℝ) z).symm
    _ = _ := by simp only [map_sum, ← he, map_smul]

open Classical in
private def gramBasis (L : (J → ℝ) →L[ℝ] (K → E)) (v : Fin 2 → J) : K × K → ℝ :=
  fun k => inner ℝ (L (Pi.single (v 0) 1) k.1) (L (Pi.single (v 1) 1) k.2)

omit [Fintype K] in
private theorem localGram_sum (L : (J → ℝ) →L[ℝ] (K → E)) (z : J → ℝ) :
    localGram (L z) = ∑ v : Fin 2 → J, (∏ j, z (v j)) • gramBasis L v := by
  classical
  ext k
  rw [localGram, sum_single_map]
  simp only [Finset.sum_apply, Pi.smul_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, gramBasis, smul_eq_mul, Fin.prod_univ_two]
  calc
    _ = ∑ a : J × J, z a.1 * (z a.2 *
        inner ℝ (L (Pi.single a.2 1) k.1) (L (Pi.single a.1 1) k.2)) :=
      (Fintype.sum_prod_type _).symm
    _ = _ := Fintype.sum_equiv ((Equiv.prodComm J J).trans (finTwoArrowEquiv J).symm)
      _ _ (fun a => by simp; ring)

private theorem gramBasis_norm_le (L : (J → ℝ) →L[ℝ] (K → E)) (v : Fin 2 → J) :
    ‖gramBasis L v‖ ≤ ‖L‖ ^ 2 := by
  classical
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg ‖L‖)).2
  intro k
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hb (a : J) (i : K) : ‖L (Pi.single a (1 : ℝ)) i‖ ≤ ‖L‖ := by
    refine (norm_le_pi_norm _ _).trans ?_
    simpa only [Pi.norm_single, norm_one, mul_one] using L.le_opNorm (Pi.single a (1 : ℝ))
  exact (mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) (norm_nonneg L)).trans_eq (pow_two _).symm

/-- Linear functions of the Gram entries give a quadratic ordered polynomial. -/
theorem gram_linear_coefficients (L : (J → ℝ) →L[ℝ] (K → E))
    (A : (K × K → ℝ) →L[ℝ] ℝ) :
    ∃ a : (Fin 2 → J) → ℝ, (∀ z, spinWickEval a z = A (localGram (L z))) ∧
      ∀ v, |a v| ≤ ‖A‖ * ‖L‖ ^ 2 := by
  refine ⟨fun v => A (gramBasis L v), fun z => ?_, fun v => ?_⟩
  · rw [localGram_sum, map_sum, spinWickEval]
    simp [mul_comm]
  · rw [← Real.norm_eq_abs]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (gramBasis_norm_le _ _) (norm_nonneg _))

private def quarticIndex : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

private def gramSlots : (Fin 4 → J) ≃ (Fin 2 → Fin 2 → J) where
  toFun v i j := v (quarticIndex (i, j))
  invFun v k := v (quarticIndex.symm k).1 (quarticIndex.symm k).2
  left_inv v := by funext k; simp
  right_inv v := by funext i j; simp

/-- A bilinear function of the Gram entries gives a quartic ordered polynomial. -/
theorem gram_bilinear_coefficients (L : (J → ℝ) →L[ℝ] (K → E))
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => K × K → ℝ) ℝ) :
    ∃ a : (Fin 4 → J) → ℝ, (∀ z, spinWickEval a z = A (fun _ => localGram (L z))) ∧
      ∀ v, |a v| ≤ ‖A‖ * ‖L‖ ^ 4 := by
  classical
  let a : (Fin 4 → J) → ℝ := fun v => A (fun i => gramBasis L (gramSlots v i))
  refine ⟨a, fun z => ?_, fun v => ?_⟩
  · rw [localGram_sum, spinWickEval, A.map_sum]
    refine Fintype.sum_equiv gramSlots _ _ fun v => ?_
    rw [A.map_smul_univ, smul_eq_mul, mul_comm]
    congr 1
    change (∏ k : Fin 4, z (v k)) = ∏ i : Fin 2, ∏ j : Fin 2, z (v (quarticIndex (i, j)))
    calc
      _ = ∏ ij : Fin 2 × Fin 2, z (v (quarticIndex ij)) :=
        (Fintype.prod_equiv quarticIndex _ _ (fun _ => rfl)).symm
      _ = _ := Fintype.prod_prod_type _
  · rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖A‖ * ∏ i, ‖gramBasis L (gramSlots v i)‖ := A.le_opNorm _
      _ ≤ ‖A‖ * ∏ _i : Fin 2, ‖L‖ ^ 2 := by
        rw [Fin.prod_univ_two, Fin.prod_univ_two]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (gramBasis_norm_le _ _) (gramBasis_norm_le _ _)
            (norm_nonneg _) (sq_nonneg ‖L‖)) (norm_nonneg _)
      _ = _ := by simp [← pow_mul]

theorem localGram_norm_le (u : K → E) : ‖localGram u‖ ≤ ‖u‖ ^ 2 := by
  apply (pi_norm_le_iff_of_nonneg (sq_nonneg ‖u‖)).2
  intro i
  rw [localGram, Real.norm_eq_abs, pow_two]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_le_pi_norm u i.1) (norm_le_pi_norm u i.2) (norm_nonneg _) (norm_nonneg _))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def gramDerivative (L : V →L[ℝ] (K → E)) (x : V) :
    V →L[ℝ] (K × K → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (innerSL ℝ (L x i.2)).comp ((ContinuousLinearMap.proj i.1).comp L) +
      (innerSL ℝ (L x i.1)).comp ((ContinuousLinearMap.proj i.2).comp L)

omit [Fintype K] in
private theorem gram_hasFDerivAt (L : V →L[ℝ] (K → E)) (x : V) :
    HasFDerivAt (fun x => localGram (L x)) (gramDerivative L x) x := by
  change HasFDerivAt (fun y i => localGram (L y) i) (ContinuousLinearMap.pi _) x
  apply hasFDerivAt_pi.mpr
  intro i
  let L₁ := (ContinuousLinearMap.proj (R := ℝ) i.1).comp L
  let L₂ := (ContinuousLinearMap.proj (R := ℝ) i.2).comp L
  have hf := (L₁.hasFDerivAt (x := x)).inner ℝ (L₂.hasFDerivAt (x := x))
  have he : (fderivInnerCLM ℝ (L₁ x, L₂ x)).comp (L₁.prod L₂) =
      (innerSL ℝ (L x i.2)).comp L₁ + (innerSL ℝ (L x i.1)).comp L₂ := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, add_apply, innerSL_apply_apply, L₁, L₂,
      ContinuousLinearMap.proj_apply]
    rw [real_inner_comm (L x i.2) (L h i.1), add_comm]
  exact he ▸ hf

omit [Fintype K] in
theorem localGram_differentiableAt (L : V →L[ℝ] (K → E)) (x : V) :
    DifferentiableAt ℝ (fun x => localGram (L x)) x :=
  (gram_hasFDerivAt L x).differentiableAt

theorem localGram_fderiv_norm_le (L : V →L[ℝ] (K → E)) (x : V) :
    ‖fderiv ℝ (fun x => localGram (L x)) x‖ ≤ 2 * ‖L‖ ^ 2 * ‖x‖ := by
  rw [(gram_hasFDerivAt L x).fderiv]
  have hn₀ : 0 ≤ 2 * ‖L‖ ^ 2 * ‖x‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound (f := gramDerivative L x) hn₀ fun h => ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  have hn (z : V) (j : K) : ‖L z j‖ ≤ ‖L‖ * ‖z‖ :=
    (norm_le_pi_norm _ _).trans (L.le_opNorm _)
  change ‖inner ℝ (L x i.2) (L h i.1) + inner ℝ (L x i.1) (L h i.2)‖ ≤ _
  calc
    _ ≤ ‖inner ℝ (L x i.2) (L h i.1)‖ + ‖inner ℝ (L x i.1) (L h i.2)‖ :=
      norm_add_le _ _
    _ ≤ (‖L‖ * ‖x‖) * (‖L‖ * ‖h‖) + (‖L‖ * ‖x‖) * (‖L‖ * ‖h‖) := by
      simp only [Real.norm_eq_abs]
      exact add_le_add
        ((abs_real_inner_le_norm _ _).trans (by gcongr <;> apply hn))
        ((abs_real_inner_le_norm _ _).trans (by gcongr <;> apply hn))
    _ = _ := by ring

end

end SigmaModel.SpinActionExpansion
