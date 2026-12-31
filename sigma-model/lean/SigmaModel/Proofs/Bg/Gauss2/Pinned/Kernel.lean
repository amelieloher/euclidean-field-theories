module

public import SigmaModel.Statements.Bg.Gauss2.PinnedGaussian
import SigmaModel.Proofs.Bg.Gauss.Algebra.GaussianAlgebra

/-!
# Pinned Gaussian kernel

The cofactor and covariance after fixing a pin, as used at L3159–3166 and L3174–3177.
-/

public section

open Matrix Finset
open scoped Matrix

namespace SigmaModel.Bg

private theorem add_constant_projection_posDef {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (o : ι) (hK : K.PosSemidef)
    (hker : ∀ u : ι → ℝ, K *ᵥ u = 0 → ∃ c : ℝ, u = fun _ => c) :
    (K + Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)).PosDef := by
  let a : ℝ := Fintype.card ι
  let J : Matrix ι ι ℝ := fun _ _ => a⁻¹
  have : Nonempty ι := ⟨o⟩
  have ha : 0 < a := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  have hJ : J.IsHermitian := by
    ext i j
    change star (a⁻¹) = a⁻¹
    exact star_trivial _
  have hquad (u : ι → ℝ) : star u ⬝ᵥ (J *ᵥ u) = a⁻¹ * (∑ i, u i) ^ 2 := by
    simp only [star_trivial, mulVec, dotProduct, J, ← mul_sum, ← sum_mul]
    ring
  change (K + J).PosDef
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hK.isHermitian.add hJ, fun u hu => ?_⟩
  rw [add_mulVec, dotProduct_add, hquad]
  have hk := hK.dotProduct_mulVec_nonneg u
  have hj : 0 ≤ a⁻¹ * (∑ i, u i) ^ 2 := mul_nonneg (inv_nonneg.mpr ha.le) (sq_nonneg _)
  by_contra! hn
  have hk0 : star u ⬝ᵥ (K *ᵥ u) = 0 := by linarith
  have hj0 : a⁻¹ * (∑ i, u i) ^ 2 = 0 := by linarith
  have hs : ∑ i, u i = 0 :=
    by simpa using (mul_eq_zero.mp hj0).resolve_left (inv_ne_zero ha.ne')
  obtain ⟨c, rfl⟩ := hker u (hK.dotProduct_mulVec_zero_iff.mp hk0)
  have hc : a * c = 0 := by simpa [a] using hs
  exact hu (funext fun _ => (mul_eq_zero.mp hc).resolve_left ha.ne')

private theorem mul_add_projection_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (o : ι) (hK : K.IsHermitian)
    (hrow : ∀ i, ∑ j, K i j = 0)
    (hH : (K + Matrix.of (fun _ _ => (Fintype.card ι : ℝ)⁻¹)).PosDef) :
    let J := Matrix.of (fun _ _ : ι => (Fintype.card ι : ℝ)⁻¹)
    K * (K + J)⁻¹ = 1 - J := by
  intro J
  have : Nonempty ι := ⟨o⟩
  have ha : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hcol (j : ι) : ∑ i, K i j = 0 := by
    rw [← hrow j]
    exact sum_congr rfl fun i _ => hK.isSymm.apply j i
  have hJK : J * K = 0 := by
    ext i j
    change ∑ l, (Fintype.card ι : ℝ)⁻¹ * K l j = 0
    rw [← mul_sum, hcol, mul_zero]
  have hJJ : J * J = J := by
    ext i j
    change ∑ _l : ι, (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ)⁻¹ = _
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    rfl
  have hJH : J * (K + J) = J := by rw [mul_add, hJK, hJJ, zero_add]
  have hunit : IsUnit (K + J).det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hJB : J * (K + J)⁻¹ = J := by
    calc
      J * (K + J)⁻¹ = (J * (K + J)) * (K + J)⁻¹ := by rw [hJH]
      _ = J := mul_nonsing_inv_cancel_right _ _ hunit
  have h := mul_nonsing_inv (K + J) hunit
  rw [add_mul, hJB] at h
  exact eq_sub_of_add_eq h

private theorem pinned_inv_from_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K B : Matrix ι ι ℝ) (o : ι) (c : ℝ) (hrow : ∀ i, ∑ j, K i j = 0)
    (hA : (pinnedMatrix K o).PosDef)
    (hKB : K * B = 1 - Matrix.of (fun _ _ => c)) :
    ∀ x y : {x : ι // x ≠ o},
      (pinnedMatrix K o)⁻¹ x y = B x y - B x o - B o y + B o o := by
  let A := pinnedMatrix K o
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  let D : Matrix {x : ι // x ≠ o} {x : ι // x ≠ o} ℝ :=
    fun x y => (B x y - B x o) - (B o y - B o o)
  have hD : A * D = 1 := by
    ext x y
    let f (j : ι) := K x j * ((B j y - B j o) - (B o y - B o o))
    have hs := Fintype.sum_eq_add_sum_subtype_ne f o
    have hpin : f o = 0 := by simp [f]
    change (∑ j : {j : ι // j ≠ o}, f j) = _
    rw [hpin, zero_add] at hs
    rw [← hs]
    have he (j : ι) : ∑ l, K x l * B l j = (1 : Matrix ι ι ℝ) x j - c :=
      congrFun (congrFun hKB x) j
    simp only [f, mul_sub, sum_sub_distrib]
    rw [he, he, ← sum_mul, ← sum_mul, hrow]
    simp only [zero_mul, sub_zero]
    simp [one_apply, x.property, Subtype.ext_iff]
  have hInv : D = A⁻¹ := by
    calc
      D = (A⁻¹ * A) * D := by rw [nonsing_inv_mul _ hunit, one_mul]
      _ = A⁻¹ := by rw [mul_assoc, hD, mul_one]
  intro x y
  change A⁻¹ x y = _
  rw [← hInv]
  change (B x y - B x o) - (B o y - B o o) = _
  ring

theorem PinnedGaussianKernel.proof : PinnedGaussianKernel.Stmt := by
  intro ι _ _ K o hK hrow hker a J G A
  have : Nonempty ι := ⟨o⟩
  have ha : a ≠ 0 := by
    change (Fintype.card ι : ℝ) ≠ 0
    positivity
  have hH : (K + J).PosDef := add_constant_projection_posDef K o hK hker
  have hdet : (K + J).det = a⁻¹ * a ^ 2 * A.det := by
    have hJ : J = a⁻¹ • Matrix.of (fun _ _ : ι => (1 : ℝ)) := by
      ext i j
      change a⁻¹ = a⁻¹ * 1
      rw [mul_one]
    rw [hJ]
    exact GaussianPinnedDet.proof K o a⁻¹ hK.isHermitian hrow
  have hcofactor : A.det = (K + J).det / a := by
    rw [hdet]
    field_simp
  have hA : A.PosDef :=
    (hK.submatrix Subtype.val).posDef_iff_det_ne_zero.mpr
      (hcofactor ▸ div_ne_zero hH.det_pos.ne' ha)
  refine ⟨hA, hH, hcofactor, fun x y => ?_⟩
  let B := (K + J)⁻¹
  have hKB : K * B = 1 - Matrix.of (fun _ _ => a⁻¹) :=
    mul_add_projection_inv K o hK.isHermitian hrow hH
  rw [pinned_inv_from_columns K B o a⁻¹ hrow hA hKB]
  change B x y - B x o - B o y + B o o =
    (B x y - a⁻¹) - (B x o - a⁻¹) - (B o y - a⁻¹) + (B o o - a⁻¹)
  ring

end SigmaModel.Bg


