module

public import SigmaModel.Statements.Del.RefinementPieces
public import SigmaModel.Proofs.Compact.Margins.Distance

/-!
# DelRefinementEstimates: local matrix actions
Exponential rows allow the recurrence and the prediction to be evaluated in a smaller square,
P2:L4436–4448 and P2:L4461.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact
open scoped Matrix

/-- A uniformly bounded field with a smaller bound in a graph ball has a corresponding
bound after a single exponentially localized matrix row. -/
theorem local_row_action {R : ℕ} [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ)
    (v : Site R R → ℝ) {a A e B : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (he : 0 ≤ e) (hB : 0 ≤ B) (x : Site R R) (m : ℕ)
    (hK : ∀ y, |K x y| ≤ A*Real.exp (-a*siteDist x y))
    (hv : ∀ y, |v y| ≤ B) (hv' : ∀ y, siteDist x y ≤ m → |v y| ≤ e) :
    |(K *ᵥ v) x| ≤ A*CompactMargins.expMass (a/2)*(e+B*Real.exp (-(a/2)*m)) := by
  unfold Matrix.mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y : Site R R,
        (A*(e+B*Real.exp (-(a/2)*m)))*Real.exp (-(a/2)*siteDist x y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul]
      by_cases hxy : siteDist x y ≤ m
      · have hex : Real.exp (-a*siteDist x y) ≤ Real.exp (-(a/2)*siteDist x y) := by
          apply Real.exp_le_exp.mpr
          nlinarith [Nat.cast_nonneg (α := ℝ) (siteDist x y)]
        have h := mul_le_mul
          ((hK y).trans (mul_le_mul_of_nonneg_left hex hA)) (hv' y hxy) (abs_nonneg _)
          (by positivity)
        refine h.trans ?_
        rw [mul_assoc A, mul_comm (Real.exp _), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hA)
          (by positivity)
      · have hxy' : (m : ℝ) ≤ siteDist x y := by exact_mod_cast (le_of_lt (lt_of_not_ge hxy))
        have hex : Real.exp (-a*siteDist x y) ≤
            Real.exp (-(a/2)*m)*Real.exp (-(a/2)*siteDist x y) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith
        have h := mul_le_mul
          ((hK y).trans (mul_le_mul_of_nonneg_left hex hA)) (hv y) (abs_nonneg _)
          (by positivity)
        refine h.trans ?_
        rw [show (A*(Real.exp (-(a/2)*m)*Real.exp (-(a/2)*siteDist x y)))*B =
          (A*(B*Real.exp (-(a/2)*m)))*Real.exp (-(a/2)*siteDist x y) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left he) hA) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := CompactMargins.site_exp_sum (show 0 < a/2 by positivity) x
      calc
        _ ≤ (A*(e+B*Real.exp (-(a/2)*m)))*CompactMargins.expMass (a/2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring

/-- The scalar action in a fixed Euclidean coordinate is the corresponding coordinate of
the finite-volume prediction. -/
theorem predict_coord {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (V : Config g.Y n) (x : g.X) (j : Fin n) :
    g.predict φ K V x j = (g.P φ K *ᵥ fun Y => (V Y : Amb n) j) x := by
  simp only [Grid.predict, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rfl

/-- Comparing to the parent spin removes the constant part of the prediction. -/
theorem predict_sub_parent {g : Grid} {n : ℕ} (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (V : Config g.Y n) (x : g.X) {a B d : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hd : 0 ≤ d)
    (hP : g.PredictionBound φ K a B) (hr : ∑ y, g.P φ K x y = 1)
    (hV : ∀ e : Bond g.coarse, chord V e ≤ d) :
    ‖g.predict φ K V x - V (g.index x)‖ ≤
      B*(2/a)*CompactMargins.expMass (a/2)*d := by
  have hre : g.predict φ K V x - (V (g.index x) : Amb n) =
      ∑ y, g.P φ K x y • ((V y : Amb n)-V (g.index x)) := by
    simp only [Grid.predict, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hr, one_smul]
  rw [hre]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ y : g.Y, (B*(2/a)*d)*Real.exp (-(a/2)*siteDist (g.index x) y) := by
      refine Finset.sum_le_sum fun y _ => ?_
      let D := (siteDist (g.index x) y : ℝ)
      have hD : 0 ≤ D := by positivity
      have hp := (le_add_of_nonneg_right (show
        0 ≤ (g.L : ℝ)*|g.P φ K (x+step g.fine g.fine 0) y-g.P φ K x y| by positivity)).trans
        (hP x y 0)
      have hV' : ‖(V y : Amb n)-V (g.index x)‖ ≤ D*d := by
        rw [norm_sub_rev]
        exact CompactMargins.chord_path V hV _ _
      have ht : D ≤ (2/a)*Real.exp ((a/2)*D) := by
        have hx := Real.add_one_le_exp ((a/2)*D)
        have hy : (a/2)*D ≤ Real.exp ((a/2)*D) := by linarith
        rw [show 2/a = 1/(a/2) by ring, one_div, inv_mul_eq_div]
        exact (le_div_iff₀ (show 0 < a/2 by positivity)).mpr (by rwa [mul_comm D])
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul hp hV' (norm_nonneg _) (by positivity)).trans ?_
      change B*Real.exp (-a*D)*(D*d) ≤ B*(2/a)*d*Real.exp (-(a/2)*D)
      calc
        _ ≤ B*Real.exp (-a*D)*(((2/a)*Real.exp ((a/2)*D))*d) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hd) (by positivity)
        _ = _ := by
          rw [show -a*D = -(a/2)*D - (a/2)*D by ring, Real.exp_sub]
          field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := CompactMargins.site_exp_sum (show 0 < a/2 by positivity) (g.index x)
      calc
        _ ≤ B*(2/a)*d*CompactMargins.expMass (a/2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring

end SigmaModel.DelRefinementEstimates
