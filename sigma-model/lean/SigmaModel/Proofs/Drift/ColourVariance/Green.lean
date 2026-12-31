module

public import SigmaModel.Statements.Drift.ColourVariance
public import SigmaModel.Proofs.Bg.Lattice.Green.TorusGreen
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Green matrix for the drift Wick calculation

The covariance, Laplacian and traces in `DriftWickDecomposition` and
`DriftQuadraticVariance`, L2513 and L2537–2545.
-/

public section

open Finset Matrix
open SigmaModel.Bg SigmaModel.Bg.TorusGreenLemmas

namespace SigmaModel.DriftColourVariance

noncomputable section

variable {s : ℕ} [NeZero s]

/-- The site Laplacian on the square torus. -/
abbrev laplaceMatrix (s : ℕ) [NeZero s] : Matrix (Site s s) (Site s s) ℝ :=
  (siteGradient s s)ᵀ * siteGradient s s

/-- The covariance of a single colour. -/
abbrev green (s : ℕ) [NeZero s] : Matrix (Site s s) (Site s s) ℝ :=
  fun x y => torusGreen (y - x)

/-- The quadratic coefficient matrix in L2539. -/
def quadraticMatrix (d s : ℕ) [NeZero s] : Matrix (Site s s) (Site s s) ℝ :=
  (torusGreen (0 : Site s s) - driftEdgeVariance s / 2) • laplaceMatrix s +
    (((d : ℝ) - 1) / (s : ℝ) ^ 2) • 1

theorem quadraticMatrix_apply (d : ℕ) (x y : Site s s) :
    quadraticMatrix d s x y =
      (torusGreen (0 : Site s s) - driftEdgeVariance s / 2) * laplaceMatrix s x y +
        if x = y then ((d : ℝ) - 1) / (s : ℝ) ^ 2 else 0 := by
  by_cases h : x = y <;> simp [quadraticMatrix, h, Matrix.smul_apply]

theorem quadraticMatrix_symm (d : ℕ) : (quadraticMatrix d s).IsSymm := by
  change (quadraticMatrix d s)ᵀ = _
  simp [quadraticMatrix, transpose_mul]

theorem microscopicCov_posSemidef (d : ℕ) (hs : 3 ≤ s) :
    (driftMicroscopicCov d s).PosSemidef := by
  have hg : (green s).PosSemidef := (TorusGreen.proof s s hs hs).2.2.2.1
  rw [posSemidef_iff_dotProduct_mulVec] at hg ⊢
  refine ⟨?_, fun z => ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext ⟨x, a⟩ ⟨y, b⟩
    change (if b = a then green s y x else 0) = if a = b then green s x y else 0
    by_cases h : a = b <;> simp [h, eq_comm (a := b), hg.1.isSymm.apply]
  · have hm (x : Site s s) (a : Fin d) :
        ((driftMicroscopicCov d s) *ᵥ z) (x, a) =
          (green s *ᵥ (fun y => z (y, a))) x := by
      simp only [mulVec_apply, dotProduct]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun y _ => ?_
      simp [driftMicroscopicCov, green, ite_mul]
    have he : star z ⬝ᵥ (driftMicroscopicCov d s) *ᵥ z =
        ∑ a : Fin d, (star (fun x : Site s s => z (x, a))) ⬝ᵥ
          (green s) *ᵥ (fun x => z (x, a)) := by
      rw [dotProduct, Fintype.sum_prod_type, sum_comm]
      simp only [dotProduct, Pi.star_apply, hm]
    rw [he]
    exact sum_nonneg fun a _ => hg.2 _

private theorem site_count : (Fintype.card (Site s s) : ℝ) = (s : ℝ) ^ 2 := by
  rw [site_card, pow_two]

theorem quadraticMatrix_trace (d : ℕ) (hs : 3 ≤ s) :
    let v := (s : ℝ) ^ 2
    let G := torusGreen (0 : Site s s)
    let G₁ := G - driftEdgeVariance s / 2
    ((quadraticMatrix d s * green s) * (quadraticMatrix d s * green s)).trace =
      (v - 1) * G₁ ^ 2 + 2 * G₁ * ((d : ℝ) - 1) * G +
        ((d : ℝ) - 1) ^ 2 * driftGreenMeanSq s := by
  intro v G G₁
  have hv : v ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne s)
  let J : Matrix (Site s s) (Site s s) ℝ := Matrix.of fun _ _ => v⁻¹
  let Q : Matrix (Site s s) (Site s s) ℝ := 1 - J
  let c : ℝ := ((d : ℝ) - 1) / v
  have hT := TorusGreen.proof s s hs hs
  have hAG : laplaceMatrix s * green s = Q := by
    simpa only [Q, J, v, pow_two] using hT.2.2.2.2.1
  have hBJ : quadraticMatrix d s * green s = G₁ • Q + c • green s := by
    simp only [quadraticMatrix, Matrix.add_mul, Matrix.smul_mul, hAG, Matrix.one_mul]
    rfl
  have hJ : J * J = J := by
    ext x y
    simp only [J, Matrix.mul_apply, Matrix.of_apply, sum_const, card_univ, nsmul_eq_mul,
      site_count]
    change v * (v⁻¹ * v⁻¹) = v⁻¹
    rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]
  have hQ : Q * Q = Q := by
    simp [Q, Matrix.sub_mul, Matrix.mul_sub, hJ]
  have hJG : J * green s = 0 := by
    ext x y
    simp only [Matrix.mul_apply, J, Matrix.of_apply, Matrix.zero_apply, ← mul_sum]
    change v⁻¹ * (∑ z : Site s s, torusGreen (y - z)) = 0
    have he : (∑ z : Site s s, torusGreen (y - z)) = ∑ z : Site s s, torusGreen z :=
      (Equiv.subLeft y).sum_comp torusGreen
    rw [he, green_mean, mul_zero]
  have hQG : Q * green s = green s := by
    simp [Q, Matrix.sub_mul, hJG]
  have htrQ : Q.trace = v - 1 := by
    have htrJ : J.trace = 1 := by
      simp only [J, Matrix.trace, Matrix.diag, Matrix.of_apply, sum_const, card_univ,
        nsmul_eq_mul, site_count]
      exact mul_inv_cancel₀ hv
    rw [Matrix.trace_sub, Matrix.trace_one, site_count, htrJ]
  have htrG : (green s).trace = v * G := by
    simpa only [v, G, pow_two] using hT.2.2.2.2.2.2.2.1
  have htrGG : (green s * green s).trace = v * ∑ x : Site s s, torusGreen x ^ 2 := by
    simpa only [v, pow_two] using hT.2.2.2.2.2.2.2.2.1
  have ht : (green s * Q).trace = (green s).trace := by rw [trace_mul_comm, hQG]
  rw [hBJ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, hQ, hQG, ht, htrQ, htrG, htrGG, driftGreenMeanSq]
  change _ = (v - 1) * G₁ ^ 2 + 2 * G₁ * ((d : ℝ) - 1) * G +
    ((d : ℝ) - 1) ^ 2 * (v⁻¹ * ∑ x : Site s s, torusGreen x ^ 2)
  dsimp only [c]
  field_simp
  ring

private theorem laplaceMatrix_apply (x y : Site s s) :
    laplaceMatrix s x y = ∑ i : Fin 2,
      (2 * (if x = y then 1 else 0) -
       (if x + step s s i = y then 1 else 0) - (if x - step s s i = y then 1 else 0)) := by
  have h := laplacian_apply (fun z : Site s s => if z = y then (1 : ℝ) else 0) x
  simpa [mulVec_apply, dotProduct, mul_ite, laplacian] using h

theorem laplaceMatrix_row_sum (x : Site s s) : ∑ y, laplaceMatrix s x y = 0 := by
  have h := laplacian_apply (fun _ : Site s s => (1 : ℝ)) x
  norm_num [mulVec_apply, dotProduct, laplacian] at h
  exact h

theorem laplaceMatrix_col_sum (y : Site s s) : ∑ x, laplaceMatrix s x y = 0 := by
  have h : (laplaceMatrix s).IsSymm := by
    change (laplaceMatrix s)ᵀ = _
    simp [transpose_mul]
  simpa only [h.apply y] using laplaceMatrix_row_sum y

theorem laplaceMatrix_mul_green_entry (x y : Site s s) :
    laplaceMatrix s x y * green s x y =
      (torusGreen (0 : Site s s) - driftEdgeVariance s / 2) * laplaceMatrix s x y +
        if x = y then 1 - ((s : ℝ) ^ 2)⁻¹ else 0 := by
  let G₁ := torusGreen (0 : Site s s) - driftEdgeVariance s / 2
  have hstep (i : Fin 2) : torusGreen (step s s i) = G₁ := by
    simp only [G₁, square_step_value, driftEdgeVariance, pow_two]
    ring
  have hp (i : Fin 2) :
      (if x + step s s i = y then (1 : ℝ) else 0) * (green s x y - G₁) = 0 := by
    split
    · rename_i he
      simp [← he, green, hstep]
    · exact zero_mul _
  have hm (i : Fin 2) :
      (if x - step s s i = y then (1 : ℝ) else 0) * (green s x y - G₁) = 0 := by
    split
    · rename_i he
      have he' : y - x = -step s s i := by rw [← he]; abel
      simp [green, he', green_even, hstep]
    · exact zero_mul _
  have h : laplaceMatrix s x y * (green s x y - G₁) =
      if x = y then 1 - ((s : ℝ) ^ 2)⁻¹ else 0 := by
    simp_rw [laplaceMatrix_apply, sum_mul, sub_mul, hp, hm, sub_zero]
    by_cases he : x = y
    · subst y
      simp [green, G₁, driftEdgeVariance]
      ring
    · simp [he]
  change _ = G₁ * laplaceMatrix s x y + _
  rw [← h]
  ring

theorem radius_energy_matrix (R : Site s s → ℝ) :
    (∑ x, ∑ i : Fin 2, (R x - R (x + step s s i)) ^ 2) =
      ∑ x, ∑ y, laplaceMatrix s x y * (R x * R y) := by
  let D := siteGradient s s
  calc
    _ = (D *ᵥ R) ⬝ᵥ (D *ᵥ R) := by
      rw [dotProduct, Fintype.sum_prod_type (α₁ := Site s s) (α₂ := Fin 2)]
      simp_rw [D, gradient_apply]
      refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
      ring
    _ = R ⬝ᵥ (laplaceMatrix s *ᵥ R) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    _ = _ := by
      simp only [dotProduct, mulVec_apply, mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      change R x * (laplaceMatrix s x y * R y) = _
      ring

end

end SigmaModel.DriftColourVariance
