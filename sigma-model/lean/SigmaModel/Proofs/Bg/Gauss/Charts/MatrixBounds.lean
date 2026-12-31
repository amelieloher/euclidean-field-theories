module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef

/-! Matrix bounds at the evaluation point for `JetNormMatrixLogDet` at L1509–1514. -/

public section

open Matrix
open scoped Matrix.Norms.Operator NNReal

namespace SigmaModel.Bg.ChartEstimates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normMatrixOfEntryBound {A : Matrix ι ι ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i j, ‖A i j‖ ≤ K) : ‖A‖ ≤ (Fintype.card ι : ℝ) * K := by
  rw [Matrix.linfty_opNorm_def]
  let k : ℝ≥0 := ⟨K, hK⟩
  change (↑(Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) : ℝ) ≤ _
  have hs : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (Fintype.card ι : ℝ≥0) * k := by
    refine Finset.sup_le fun i _ => ?_
    calc
      _ ≤ ∑ _j : ι, k := Finset.sum_le_sum fun j _ => h i j
      _ = _ := by simp
  exact_mod_cast hs

theorem normEntryLeMatrix (A : Matrix ι ι ℝ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  change (↑‖A i j‖₊ : ℝ) ≤ ‖A‖
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast
    (Finset.single_le_sum (f := fun l => ‖A i l‖₊) (fun _ _ => zero_le)
      (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun k => ∑ l, ‖A k l‖₊) (Finset.mem_univ i))

@[expose] noncomputable def matrixEntry (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun (A : Matrix ι ι ℝ) => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun A => by
      change ‖A i j‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using normEntryLeMatrix A i j)

@[simp] theorem matrixEntry_apply (i j : ι) (A : Matrix ι ι ℝ) :
    matrixEntry i j A = A i j := rfl

theorem normMatrixEntry (i j : ι) (A : Matrix ι ι ℝ) : ‖matrixEntry i j A‖ ≤ ‖A‖ :=
  normEntryLeMatrix A i j

private theorem eigenvalueLower {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {γ : ℝ}
    (h : (A - γ • 1).PosSemidef) (i : ι) : γ ≤ hA.eigenvalues i := by
  let v := hA.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.norm_eq_one i
  have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← show star v.ofLp = v.ofLp from rfl, ← EuclideanSpace.inner_eq_star_dotProduct]
    simp [hv]
  have hm := h.dotProduct_mulVec_nonneg v.ofLp
  rw [show star v.ofLp = v.ofLp from rfl, sub_mulVec, smul_mulVec, one_mulVec,
    hA.mulVec_eigenvectorBasis i, dotProduct_sub, dotProduct_smul, dotProduct_smul, hvv] at hm
  simpa [smul_eq_mul, sub_nonneg] using hm

theorem shiftedPositiveMatrixBounds (A : Matrix ι ι ℝ) (γ K : ℝ) (hγ : 0 < γ)
    (hK : 0 ≤ K) (hA : (A - γ • 1).PosSemidef) (hAK : ∀ i j, ‖A i j‖ ≤ K) :
    0 < A.det ∧ ‖A⁻¹‖ ≤ (Fintype.card ι : ℝ) ^ 2 * γ⁻¹ ∧
      ‖Real.log A.det‖ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * K + γ⁻¹) := by
  let d := (Fintype.card ι : ℝ)
  have hA' : A.PosDef := by
    have h := (Matrix.PosDef.one (n := ι) (R := ℝ)).smul hγ
    simpa using Matrix.PosDef.posSemidef_add hA h
  let lam := hA'.isHermitian.eigenvalues
  have hlam : ∀ i, γ ≤ lam i := eigenvalueLower hA'.isHermitian hA
  have hlamp : ∀ i, 0 < lam i := fun i => hγ.trans_le (hlam i)
  refine ⟨hA'.det_pos, ?_, ?_⟩
  · let U : Matrix ι ι ℝ := hA'.isHermitian.eigenvectorUnitary
    have hU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
    have hdiag : A = U * Matrix.diagonal lam * star U := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply] using hA'.isHermitian.spectral_theorem
    let J := U * Matrix.diagonal (fun i => (lam i)⁻¹) * star U
    have hAJ : A * J = 1 := by
      rw [hdiag]
      dsimp only [J]
      calc
        _ = U * Matrix.diagonal lam * (star U * U) *
            Matrix.diagonal (fun i => (lam i)⁻¹) * star U := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
          simpa [mul_inv_cancel₀ (hlamp _).ne', Matrix.diagonal_one] using hU'
    have hentry (i j : ι) : ‖U i j‖ ≤ 1 := by
      rw [show U i j = hA'.isHermitian.eigenvectorBasis j i from rfl]
      exact (PiLp.norm_apply_le (hA'.isHermitian.eigenvectorBasis j) i).trans
        (hA'.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one j).le
    have hUn : ‖U‖ ≤ d := by simpa [d] using normMatrixOfEntryBound zero_le_one hentry
    have hUs : ‖star U‖ ≤ d := by
      simpa only [mul_one] using normMatrixOfEntryBound (A := star U) zero_le_one
        (fun i j => by simpa [Matrix.star_apply] using hentry j i)
    have hDn : ‖Matrix.diagonal (fun i => (lam i)⁻¹)‖ ≤ γ⁻¹ := by
      rw [Matrix.linfty_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hlamp i).le)]
      exact inv_anti₀ hγ (hlam i)
    rw [Matrix.inv_eq_right_inv hAJ]
    have hJ : ‖J‖ ≤ d * γ⁻¹ * d := by
      exact (norm_mul_le _ _).trans
        (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul hUn hDn (norm_nonneg _) (by positivity))) hUs (norm_nonneg _)
          (by positivity))
    exact hJ.trans_eq (by ring)
  · have hlamupper (i : ι) : lam i ≤ d * K := by
      calc
        lam i ≤ ∑ j, lam j := Finset.single_le_sum (fun j _ => (hlamp j).le) (Finset.mem_univ i)
        _ = A.trace := hA'.isHermitian.trace_eq_sum_eigenvalues.symm
        _ ≤ _ := by
          unfold Matrix.trace
          calc
            _ ≤ ∑ _j : ι, K :=
              Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hAK j j)
            _ = _ := by simp [d]
    have hlog (i : ι) : ‖Real.log (lam i)‖ ≤ d * K + γ⁻¹ := by
      rw [Real.norm_eq_abs, abs_le]
      have hupper := (Real.log_le_sub_one_of_pos (hlamp i)).trans (by linarith [hlamupper i] :
        lam i - 1 ≤ d * K)
      have hlower := Real.log_le_sub_one_of_pos (inv_pos.mpr (hlamp i))
      rw [Real.log_inv] at hlower
      have hi := inv_anti₀ hγ (hlam i)
      constructor <;> linarith [mul_nonneg (show 0 ≤ d by positivity) hK, inv_pos.mpr hγ]
    rw [hA'.isHermitian.det_eq_prod_eigenvalues]
    change ‖Real.log (∏ i, lam i)‖ ≤ _
    rw [Real.log_prod (fun i _ => (hlamp i).ne')]
    exact (norm_sum_le_of_le _ (fun i _ => hlog i)).trans_eq (by simp [d, mul_add])

end SigmaModel.Bg.ChartEstimates
