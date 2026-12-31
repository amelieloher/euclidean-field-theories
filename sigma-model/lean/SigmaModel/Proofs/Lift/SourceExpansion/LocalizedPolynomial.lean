module

public import SigmaModel.Proofs.Lift.SourceExpansion.PolynomialDerivative
public import SigmaModel.Proofs.Lift.SourceExpansion.ModelSource

/-!
# Spatial sums of the source polynomials (L4042)

The derivative pays for one argument leg of each anchored polynomial.
The prediction coefficient joins that leg to the source.
-/

public section

namespace SigmaModel.LiftSource

open MvPolynomial

variable {S I J : Type*} [Fintype I] [Fintype J]

/-- Exponential coefficient sums for a family of local directional derivatives.
The distance assumptions are those of the paper's doubled places. -/
theorem localized_direction
    (dist : S → S → ℝ) (hn : ∀ x y, 0 ≤ dist x y)
    (hsym : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (site : I → S) (anchor : J → S) (Y : S)
    (a B M : ℝ) (ha : 0 < a) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (U : J → MvPolynomial I ℝ) (v : I → MvPolynomial I ℝ) (d k : ℕ)
    (hd : 0 < d) (hd₄ : d ≤ 4) (hk₂ : k ≤ 2)
    (hU : ∀ j, (U j).totalDegree ≤ d ∧
      liftPolyNorm (fun i => Real.exp (16 * a * dist (site i) (anchor j))) (U j) ≤ B)
    (hv : ∀ i, (v i).totalDegree ≤ k)
    (hvN : ∀ i x, liftPolyNorm (fun j => Real.exp (a * dist (site j) x)) (v i) ≤
      M * Real.exp (-(16 * a) * dist (site i) Y) * (Real.exp (a * dist (site i) x)) ^ k) :
    liftPolyNorm (fun i => Real.exp (a * dist (site i) Y)) (direction (∑ j, U j) v) ≤
      M * d * B * ∑ j, Real.exp (-a * dist (anchor j) Y) := by
  classical
  let w (x : S) (i : I) := Real.exp (a * dist (site i) x)
  let W (x : S) (i : I) := Real.exp (16 * a * dist (site i) x)
  have hw (x : S) (i : I) : 0 ≤ w x i := (Real.exp_pos _).le
  have hW (x : S) (i : I) : w x i ≤ W x i :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (hn _ _))
  have hlocal (j : J) :
      liftPolyNorm (w (anchor j)) (direction (U j) v) ≤
        M * Real.exp (-(8 * a) * dist (anchor j) Y) * d * B := by
    let x := anchor j
    have hv' (i : I) : liftPolyNorm (w x) (v i) ≤
        (M * Real.exp (-(8 * a) * dist x Y)) * W x i := by
      refine (hvN i x).trans ?_
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hM
      apply Real.exp_le_exp.mpr
      have htri' := htri x (site i) Y
      rw [hsym x (site i)] at htri'
      have hk : (k : ℝ) ≤ 2 := by exact_mod_cast hk₂
      have h₁ := mul_le_mul_of_nonneg_left htri' (show 0 ≤ 8 * a by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hk (mul_nonneg ha.le (hn (site i) x))
      have h₃ := mul_nonneg ha.le (hn (site i) Y)
      have h₄ := mul_nonneg ha.le (hn (site i) x)
      nlinarith
    have hh := polyNorm_direction_twoWeights (w x) (W x) (hw x) (hW x) (U j) v
      (M * Real.exp (-(8 * a) * dist x Y)) (by positivity) hv'
    refine hh.trans ?_
    have hd' : (U j).totalDegree ≤ d := (hU j).1
    have hnonneg : 0 ≤ liftPolyNorm (W x) (U j) :=
      LiftFlat.polyNorm_nonneg _ (fun _ => (Real.exp_pos _).le) _
    calc
      _ = (M * Real.exp (-(8 * a) * dist x Y)) *
          ((U j).totalDegree * liftPolyNorm (W x) (U j)) := by ring
      _ ≤ (M * Real.exp (-(8 * a) * dist x Y)) * (d * B) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (show ((U j).totalDegree : ℝ) ≤ d by exact_mod_cast hd')
            (hU j).2 hnonneg (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by ring
  have hmove (j : J) :
      liftPolyNorm (w Y) (direction (U j) v) ≤
        M * d * B * Real.exp (-a * dist (anchor j) Y) := by
    let x := anchor j
    let T := Real.exp (a * dist x Y)
    have hT : 1 ≤ T := Real.one_le_exp (mul_nonneg ha.le (hn _ _))
    have hweight (i : I) : w Y i ≤ T * w x i := by
      rw [show T * w x i = Real.exp (a * dist x Y + a * dist (site i) x) from
        (Real.exp_add _ _).symm]
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left (htri (site i) x Y) ha.le]
    have hdeg : (direction (U j) v).totalDegree ≤ 5 :=
      (degree_direction (U j) v d k hd (hU j).1 hv).trans (by omega)
    calc
      _ ≤ liftPolyNorm (fun i => T * w x i) (direction (U j) v) :=
        LiftFlat.polyNorm_mono (hw Y) hweight _
      _ ≤ T ^ 5 * liftPolyNorm (w x) (direction (U j) v) :=
        polyNorm_scaleWeight (w x) (hw x) T hT _ 5 hdeg
      _ ≤ T ^ 5 * (M * Real.exp (-(8 * a) * dist x Y) * d * B) :=
        mul_le_mul_of_nonneg_left (hlocal j) (by positivity)
      _ = M * d * B * Real.exp (-(3 * a) * dist x Y) := by
        dsimp [T]
        rw [← Real.exp_nat_mul]
        norm_num only [Nat.cast_ofNat]
        have he : (5 : ℝ) * (a * dist x Y) + -(8 * a) * dist x Y =
            -(3 * a) * dist x Y := by ring
        rw [show Real.exp (5 * (a * dist x Y)) *
            (M * Real.exp (-(8 * a) * dist x Y) * d * B) =
          M * d * B * (Real.exp (5 * (a * dist x Y)) *
            Real.exp (-(8 * a) * dist x Y)) by ring, ← Real.exp_add, he]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (hn _ _))) (by positivity)
  have hsum : direction (∑ j, U j) v = ∑ j, direction (U j) v := by
    unfold direction
    simp only [map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum]
  refine (LiftFlat.polyNorm_sum _ (hw Y) _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hmove j

end SigmaModel.LiftSource
