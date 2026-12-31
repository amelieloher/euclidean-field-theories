module

public import Phi44.Defs.S7.Admissible
import Phi44.Proofs.S7.Deltaw
import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.Fnd.Inequalities

/-!
# Form comparison for the Gaussian step

A symmetric kernel with a known constant mode and exponential entry decay has
the quadratic form bound used in Step 5 of `l.metric`, paper lines 3992–4001.
The proof uses the weighted Laplacian comparison (e.deltaw).
-/

open scoped Matrix

namespace Phi44.Proofs

private theorem transfer_symm_row_form {X : Type*} [Fintype X] (P : Matrix X X ℝ) (s : ℝ)
    (hSym : P.IsSymm) (hRow : ∀ x, ∑ y, P x y = s) (v : X → ℝ) :
    v ⬝ᵥ (P *ᵥ v) =
      s * ∑ x, v x ^ 2 - (1 / 2) * ∑ x, ∑ y, P x y * (v x - v y) ^ 2 := by
  have hRow' : ∀ y, ∑ x, P x y = s := by
    intro y
    rw [← hRow y]
    exact Finset.sum_congr rfl fun x _ => hSym.apply y x
  have hFirst : (∑ x, ∑ y, P x y * v x ^ 2) = s * ∑ x, v x ^ 2 := by
    simp only [← Finset.sum_mul, hRow, Finset.mul_sum]
  have hSecond : (∑ x, ∑ y, P x y * v y ^ 2) = s * ∑ x, v x ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hRow', Finset.mul_sum]
  have hCross : (∑ x, ∑ y, P x y * (2 * v x * v y)) = 2 * (v ⬝ᵥ (P *ᵥ v)) := by
    simp only [Matrix.dot_mulVec_eq_sum_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have he : (∑ x, ∑ y, P x y * (v x - v y) ^ 2) =
      (∑ x, ∑ y, P x y * v x ^ 2) + (∑ x, ∑ y, P x y * v y ^ 2) -
        (∑ x, ∑ y, P x y * (2 * v x * v y)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [he, hFirst, hSecond, hCross]
  ring

/-- An upper comparison with the Laplacian, with constant uniform in the torus.
The row sum gives the constant-mode contribution exactly. -/
public theorem transfer_kernel_form_bound (r : ℝ) (hr : 0 < r) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (P : Matrix (TorusSite N) (TorusSite N) ℝ)
      (A s : ℝ), 0 ≤ A → P.IsSymm → (∀ x, ∑ y, P x y = s) →
      (∀ x y, |P x y| ≤ A * Real.exp (-r * torusDist x y)) →
      ∀ v : TorusField N,
        v ⬝ᵥ (P *ᵥ v) ≤ s * (∑ x, v x ^ 2) + A * C * (v ⬝ᵥ (-laplacian N *ᵥ v)) := by
  obtain ⟨C, hC, hL⟩ := boundsAtEveryFieldDeltaw r hr
  refine ⟨C / 2, by positivity, ?_⟩
  intro N _ P A s hA hSym hRow hP v
  have hW : IsWeight (1 : TorusField N) := fun _ => ⟨zero_le_one, le_rfl⟩
  have h := hL N 1 v hW
  rw [weightedLaplacian_form] at h
  simp only [neg_neg, Pi.one_apply, one_mul] at h
  have hterm : -(∑ x, ∑ y, P x y * (v x - v y) ^ 2) ≤
      A * ∑ x, ∑ y, Real.exp (-r * torusDist x y) * (v x - v y) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← neg_mul]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have hp := (neg_le_abs (P x y)).trans (hP x y)
    calc
      _ ≤ (A * Real.exp (-r * torusDist x y)) * (v x - v y) ^ 2 :=
        mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = _ := by ring
  rw [transfer_symm_row_form P s hSym hRow v]
  have hle := mul_le_mul_of_nonneg_left (hterm.trans (mul_le_mul_of_nonneg_left h hA))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  linarith only [hle]

/-- The Schur bounds of paper line 3877. The rectangular bound uses the
exact norm of the adjoint of the block average. -/
public theorem transfer_reference_schur (hRef : GaussianReference.Stmt) (hSchur : SchurTest.Stmt) :
    ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∃ K > (0 : ℝ),
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (j : ℕ) (ν t : ℝ),
        ν ∈ Set.Icc (1 / 2 : ℝ) 2 → t ∈ Set.Ioc (0 : ℝ) 1 →
        (∀ f g : TorusField (b * N), |f ⬝ᵥ (refGamma b j N ν t *ᵥ g)| ≤
          K * Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ x, g x ^ 2)) ∧
        ∀ (f : TorusField (b * N)) (g : TorusField N), |f ⬝ᵥ (refJ b j N ν t *ᵥ g)| ≤
          K * Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ y, g y ^ 2) := by
  obtain ⟨c, hc, C, hC, hRef⟩ := hRef
  intro b _ hb hodd
  let r := c / (b : ℝ)
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hr : 0 < r := div_pos hc hb₀
  let K := C * convexExpMass r
  have hK : 0 < K := mul_pos hC (convexExpMass_pos hr)
  refine ⟨K, hK, ?_⟩
  intro N _ hN j ν t hν ht
  let Γ := refGamma b j N ν t
  let T := blockAvg b N
  have hdecay (x y) : |Γ x y| ≤ C * Real.exp (-r * torusDist x y) := by
    have H := (hRef b hb hodd).2 N hN j ν hν t ht x y
    rwa [show -r * torusDist x y = -c * torusDist x y / (b : ℝ) by dsimp [r]; ring]
  have hrow (x) : ∑ y, |Γ x y| * (1 : ℝ) ≤ K := by
    simp only [mul_one]
    calc
      _ ≤ ∑ y, C * Real.exp (-r * torusDist x y) := Finset.sum_le_sum fun y _ => hdecay x y
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (convex_sum_exp r hr x) hC.le
  have hcol (y) : ∑ x, |Γ x y| * (1 : ℝ) ≤ K := by
    simp only [mul_one]
    calc
      _ ≤ ∑ x, C * Real.exp (-r * torusDist y x) :=
        Finset.sum_le_sum fun x _ => by rw [torusDist_comm y x]; exact hdecay x y
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (convex_sum_exp r hr y) hC.le
  have hΓ (f g : TorusField (b * N)) : |f ⬝ᵥ (Γ *ᵥ g)| ≤
      K * Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ x, g x ^ 2) := by
    have h := hSchur _ _ Γ (fun _ => 1) (fun _ => 1) K K (fun _ => zero_lt_one)
      (fun _ => zero_lt_one) (fun x => by simpa only [mul_one] using hrow x)
      (fun y => by simpa only [mul_one] using hcol y) f g
    rwa [← sq, Real.sqrt_sq hK.le] at h
  refine ⟨hΓ, fun f g => ?_⟩
  let u := Tᵀ *ᵥ g
  have hu : ∑ x, u x ^ 2 = ((b : ℝ) ^ 2)⁻¹ * ∑ y, g y ^ 2 := by
    simp only [sq]
    change (Tᵀ *ᵥ g) ⬝ᵥ (Tᵀ *ᵥ g) = ((b : ℝ) * (b : ℝ))⁻¹ * (g ⬝ᵥ g)
    rw [← Matrix.dotProduct_transpose_mulVec Tᵀ g (Tᵀ *ᵥ g), Matrix.transpose_transpose,
      Matrix.mulVec_mulVec]
    have hTT : T * Tᵀ = ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ) :=
      blockAvgMulTranspose b hodd N
    rw [hTT, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sq]
  have hn : ∑ x, u x ^ 2 ≤ ∑ y, g y ^ 2 := by
    rw [hu]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))
  change |f ⬝ᵥ ((Γ * Tᵀ) *ᵥ g)| ≤ _
  rw [← Matrix.mulVec_mulVec]
  exact (hΓ f u).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn)
    (mul_nonneg hK.le (Real.sqrt_nonneg _)))

end Phi44.Proofs
