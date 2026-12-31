module

public import Phi44.Proofs.S1314.Cubic.SourceLocalization
public import Phi44.Proofs.S1314.Cubic.WeightedInverse
public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Weighted inverse for the three-index kernel

The tensor operator moves one index at a time. Its exponential
conjugation costs a uniform multiple of the square of the weight rate,
giving the estimate in line 4798.
-/

open Matrix Finset
open scoped Matrix Kronecker

namespace Phi44.Proofs

private noncomputable def tensorDist {N : ℕ} (p q : TorusSite N × TorusSite N × TorusSite N) : ℝ :=
  2 * torusDist p.1 q.1 + torusDist p.2.1 q.2.1 + torusDist p.2.2 q.2.2

private theorem cubic_relativeWeight_lipschitz {N : ℕ} [NeZero N]
    (p q : TorusSite N × TorusSite N × TorusSite N) :
    |cubicRelativeWeight p - cubicRelativeWeight q| ≤ tensorDist p q := by
  have hd (x y z w : TorusSite N) : torusDist x y - torusDist z w ≤ torusDist x z + torusDist y w := by
    have h₁ := coercive_dist_triangle x z y
    have h₂ := coercive_dist_triangle z w y
    rw [coercive_dist_comm w y] at h₂
    linarith only [h₁, h₂]
  rw [abs_sub_le_iff]
  unfold cubicRelativeWeight tensorDist
  constructor
  · linarith only [hd p.1 p.2.1 q.1 q.2.1, hd p.1 p.2.2 q.1 q.2.2]
  · have h₁ := hd q.1 q.2.1 p.1 p.2.1
    have h₂ := hd q.1 q.2.2 p.1 p.2.2
    rw [coercive_dist_comm q.1 p.1, coercive_dist_comm q.2.1 p.2.1] at h₁
    rw [coercive_dist_comm q.1 p.1, coercive_dist_comm q.2.2 p.2.2] at h₂
    linarith only [h₁, h₂]

private theorem cubic_dist_expMoment {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    (x : TorusSite N) :
    ∑ y, (torusDist x y) ^ 2 * Real.exp (-(c / 2) * torusDist x y) ≤
      (32 / c ^ 2) * coerciveExpMass (c / 4) := by
  have hpt (y : TorusSite N) : (torusDist x y) ^ 2 * Real.exp (-(c / 2) * torusDist x y) ≤
      (32 / c ^ 2) * Real.exp (-(c / 4) * torusDist x y) := by
    let d := torusDist x y
    have hd : 0 ≤ d := coercive_dist_nonneg x y
    have ha := Real.pow_div_factorial_le_exp (x := c / 4 * d) (show 0 ≤ c / 4 * d by positivity) 2
    norm_num at ha
    have h : d ^ 2 ≤ (32 / c ^ 2) * Real.exp (c / 4 * d) := by
      rw [mul_comm (32 / c ^ 2), ← mul_div_assoc]
      exact (le_div_iff₀ (show 0 < c ^ 2 by positivity)).mpr (by nlinarith only [ha])
    calc
      _ ≤ ((32 / c ^ 2) * Real.exp (c / 4 * d)) * Real.exp (-(c / 2) * d) :=
        mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  refine (sum_le_sum fun y _ => hpt y).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (coercive_sum_exp (c / 4) (by positivity) x) (by positivity)

private theorem cubic_tensor_row_bound {N : ℕ} [NeZero N]
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K)
    (hA : ∀ i j, |A i j| ≤ K * Real.exp (-c * torusDist i j))
    (p : TorusSite N × TorusSite N × TorusSite N) :
    ∑ q, |cubicTensorMatrix A 0 p q| * ((tensorDist p q) ^ 2 * Real.exp (c / 4 * tensorDist p q)) ≤
      6 * K * ((32 / c ^ 2) * coerciveExpMass (c / 4)) := by
  let I : Matrix (TorusSite N) (TorusSite N) ℝ := 1
  let L : (TorusSite N × TorusSite N × TorusSite N) → ℝ :=
    fun q => (tensorDist p q) ^ 2 * Real.exp (c / 4 * tensorDist p q)
  have he (q : TorusSite N × TorusSite N × TorusSite N) :
      |cubicTensorMatrix A 0 p q| * L q ≤
        (|(A ⊗ₖ (I ⊗ₖ I)) p q| + |(I ⊗ₖ (A ⊗ₖ I)) p q| + |(I ⊗ₖ (I ⊗ₖ A)) p q|) * L q := by
    apply mul_le_mul_of_nonneg_right _ (by dsimp [L]; positivity)
    simp only [cubicTensorMatrix, zero_smul, zero_add, Matrix.add_apply, I]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  have h₁ : (∑ q, |(A ⊗ₖ (I ⊗ₖ I)) p q| * L q) =
      ∑ x, |A p.1 x| * ((2 * torusDist p.1 x) ^ 2 * Real.exp (c / 4 * (2 * torusDist p.1 x))) := by
    rcases p with ⟨i, j, k⟩
    simp only [I, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, abs_ite, abs_zero, sum_ite_eq, mem_univ, ite_true]
    simp [L, tensorDist, coercive_dist_self]
  have h₂ : (∑ q, |(I ⊗ₖ (A ⊗ₖ I)) p q| * L q) =
      ∑ x, |A p.2.1 x| * ((torusDist p.2.1 x) ^ 2 * Real.exp (c / 4 * torusDist p.2.1 x)) := by
    rcases p with ⟨i, j, k⟩
    simp only [I, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul, abs_ite, abs_zero]
    simp [L, tensorDist, coercive_dist_self]
  have h₃ : (∑ q, |(I ⊗ₖ (I ⊗ₖ A)) p q| * L q) =
      ∑ x, |A p.2.2 x| * ((torusDist p.2.2 x) ^ 2 * Real.exp (c / 4 * torusDist p.2.2 x)) := by
    rcases p with ⟨i, j, k⟩
    simp only [I, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, abs_ite, abs_zero]
    simp [L, tensorDist, coercive_dist_self]
  let B := (32 / c ^ 2) * coerciveExpMass (c / 4)
  have hsum (x : TorusSite N) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2) :
      (∑ y, |A x y| * ((t * torusDist x y) ^ 2 * Real.exp (c / 4 * (t * torusDist x y)))) ≤
        (t ^ 2 * K) * B := by
    calc
      _ ≤ ∑ y, (t ^ 2 * K) * (torusDist x y ^ 2 * Real.exp (-(c / 2) * torusDist x y)) := by
        refine sum_le_sum fun y _ => ?_
        let d := torusDist x y
        have hd : 0 ≤ d := coercive_dist_nonneg x y
        have hm : -c * d + c / 4 * (t * d) ≤ -(c / 2) * d := by
          nlinarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ c * d by positivity)]
        calc
          _ ≤ (K * Real.exp (-c * d)) * ((t * d) ^ 2 * Real.exp (c / 4 * (t * d))) :=
            mul_le_mul_of_nonneg_right (hA x y) (by positivity)
          _ = (t ^ 2 * K) * (d ^ 2 * Real.exp (-c * d + c / 4 * (t * d))) := by
            rw [Real.exp_add]
            ring
          _ ≤ _ := by gcongr
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (cubic_dist_expMoment hc x) (by positivity)
  have hu₁ := hsum p.1 2 (by norm_num) le_rfl
  have hu₂ := hsum p.2.1 1 (by norm_num) (by norm_num)
  have hu₃ := hsum p.2.2 1 (by norm_num) (by norm_num)
  simp only [one_mul] at hu₂ hu₃
  change (∑ q, |cubicTensorMatrix A 0 p q| * L q) ≤ 6 * K * B
  refine (sum_le_sum fun q _ => he q).trans ?_
  simp only [add_mul, sum_add_distrib, h₁, h₂, h₃]
  linarith only [hu₁, hu₂, hu₃]

private theorem cubic_tensorMatrix_zero_posSemidef {N : ℕ} [NeZero N]
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (hA : A.PosSemidef) :
    (cubicTensorMatrix A 0).PosSemidef := by
  simpa only [cubicTensorMatrix, zero_smul, zero_add] using
    ((hA.kronecker (Matrix.PosSemidef.one.kronecker Matrix.PosSemidef.one)).add
      (Matrix.PosSemidef.one.kronecker (hA.kronecker Matrix.PosSemidef.one))).add
      (Matrix.PosSemidef.one.kronecker (Matrix.PosSemidef.one.kronecker hA))

/-- The exponentially weighted norm of the cubic resolvent kernel.
The admissible rate and constant are independent of the torus side. -/
public theorem cubic_tensor_weighted_inverse {N : ℕ} [NeZero N]
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (hA : A.PosSemidef)
    {c K u t : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hu : 0 < u)
    (hdec : ∀ i j, |A i j| ≤ K * Real.exp (-c * torusDist i j))
    (ht : 0 ≤ t) (htc : t ≤ c / 4)
    (hsmall : t ^ 2 * (6 * K * ((32 / c ^ 2) * coerciveExpMass (c / 4))) ≤ u)
    (Z : TorusSite N × TorusSite N × TorusSite N → ℝ) :
    let F := (cubicTensorMatrix A u)⁻¹ *ᵥ Z
    Real.sqrt (∑ p, (Real.exp (t * cubicRelativeWeight p) * F p) ^ 2) ≤
      (2 / u) * Real.sqrt (∑ p, (Real.exp (t * cubicRelativeWeight p) * Z p) ^ 2) := by
  intro F
  have hp := cubic_tensorMatrix_zero_posSemidef A hA
  have hs : (cubicTensorMatrix A 0).IsSymm := by
    unfold Matrix.IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hp.isHermitian.eq
  apply cubic_weighted_inverse_lipschitz _ hs hp.dotProduct_mulVec_nonneg
    cubicRelativeWeight tensorDist cubic_relativeWeight_lipschitz ht htc hu hsmall
    (cubic_tensor_row_bound A hc hK hdec)
  have he : cubicTensorMatrix A 0 + u • 1 = cubicTensorMatrix A u := by
    unfold cubicTensorMatrix
    simp only [zero_smul, zero_add]
    abel
  rw [he]
  exact cubic_tensor_resolvent_mulVec hA hu Z

end Phi44.Proofs
