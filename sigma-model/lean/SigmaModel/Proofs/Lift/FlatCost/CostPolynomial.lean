module

public import SigmaModel.Proofs.Lift.FlatCost.PolynomialNorm
public import SigmaModel.Proofs.Lift.FlatCost.CostGraph
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! Degree and coefficient estimates for the LiftFlatCost quartic (L3894–L3896). -/

@[expose] public section

open scoped RealInnerProductSpace
open MvPolynomial

namespace SigmaModel.LiftFlat

noncomputable section

variable {n : ℕ}

def polyDot {I : Type*} (x y : Fin n → MvPolynomial I ℝ) : MvPolynomial I ℝ :=
  ∑ i, x i * y i

theorem degree_polyDot {I : Type*} (x y : Fin n → MvPolynomial I ℝ)
    (d e : ℕ) (hx : ∀ i, (x i).totalDegree ≤ d) (hy : ∀ i, (y i).totalDegree ≤ e) :
    (polyDot x y).totalDegree ≤ d + e :=
  degree_sum_le _ _ _ fun i _ => (totalDegree_mul _ _).trans (add_le_add (hx i) (hy i))

theorem norm_polyDot {I : Type*} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x y : Fin n → MvPolynomial I ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (hx : ∀ i, liftPolyNorm w (x i) ≤ A) (hy : ∀ i, liftPolyNorm w (y i) ≤ B) :
    liftPolyNorm w (polyDot x y) ≤ (n : ℝ) * (A * B) := by
  refine (polyNorm_sum w hw _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin n => A * B) fun i _ => ?_).trans_eq ?_)
  · exact (polyNorm_mul w hw _ _).trans
      (mul_le_mul (hx i) (hy i) (by
        unfold liftPolyNorm
        exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg
          fun j _ => pow_nonneg (hw j) _)) hA)
  · simp

def costQuarticPoly {K : Type*} [Fintype K] (weight : K → ℝ) (e : Sph n) :
    MvPolynomial (Option K × Fin n) ℝ :=
  let x := fun k : K => fun j : Fin n => X (some k, j)
  let w := fun j : Fin n => X (none, j)
  let u := fun i => w i - C ((e : Amb n) i) * ∑ j, C ((e : Amb n) j) * w j
  let m := fun i => ∑ k, C (weight k) * x k i
  let a := ∑ k, C (weight k) * polyDot (x k) (x k)
  let δ := polyDot m m - polyDot u u
  C (-1 / 2) * ((a - polyDot m m) * polyDot (fun j => u j - m j) m) + C (1 / 8) * (δ * δ)

theorem costQuarticPoly_degree {K : Type*} [Fintype K] (weight : K → ℝ) (e : Sph n) :
    (costQuarticPoly weight e).totalDegree ≤ 4 := by
  classical
  dsimp only [costQuarticPoly]
  have hx (k : K) (j : Fin n) :
      (X (some k, j) : MvPolynomial (Option K × Fin n) ℝ).totalDegree ≤ 1 := by simp
  have hm (i : Fin n) :
      (∑ k : K, C (weight k) * X (some k, i)).totalDegree ≤ 1 :=
    degree_sum_le _ _ _ fun k _ => (degree_C_mul_le _ _).trans (hx k i)
  have hu (i : Fin n) : (X (none, i) - C ((e : Amb n) i) *
      ∑ j : Fin n, C ((e : Amb n) j) * X (none, j) :
      MvPolynomial (Option K × Fin n) ℝ).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp
    · exact (degree_C_mul_le _ _).trans (degree_sum_le _ _ _ fun j _ =>
        (degree_C_mul_le _ _).trans (by simp))
  have hM := degree_polyDot _ _ 1 1 hm hm
  have hU := degree_polyDot _ _ 1 1 hu hu
  have hA : (∑ k : K, C (weight k) *
      polyDot (fun j : Fin n => X (some k, j)) (fun j : Fin n => X (some k, j))).totalDegree ≤ 2 :=
    degree_sum_le _ _ _ fun k _ => (degree_C_mul_le _ _).trans
      (degree_polyDot _ _ 1 1 (hx k) (hx k))
  have hD := degree_polyDot _ _ 1 1
    (fun i => (totalDegree_sub _ _).trans (max_le (hu i) (hm i))) hm
  have hδ := (totalDegree_sub _ _).trans (max_le hM hU)
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (degree_C_mul_le _ _).trans ((totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_sub _ _).trans (max_le hA hM)) hD))
  · exact (degree_C_mul_le _ _).trans ((totalDegree_mul _ _).trans (add_le_add hδ hδ))

theorem eval_costQuarticPoly {K : Type*} [Fintype K] (weight : K → ℝ) (e : Sph n)
    (q : Option K → Amb n) :
    eval (fun i => q i.1 i.2) (costQuarticPoly weight e) =
      let u := Bg.spinProj e (q none)
      let m := ∑ k, weight k • q (some k)
      let a := ∑ k, weight k * ‖q (some k)‖ ^ 2
      (- (a / 2 - ‖m‖ ^ 2 / 2)) * inner ℝ (u - m) m + ((‖m‖ ^ 2 - ‖u‖ ^ 2) / 2) ^ 2 / 2 := by
  let ev := eval (fun i : Option K × Fin n => q i.1 i.2)
  have hdot (x y : Fin n → MvPolynomial (Option K × Fin n) ℝ) :
      ev (polyDot x y) = inner ℝ (WithLp.toLp 2 (fun j => ev (x j)) : Amb n)
        (WithLp.toLp 2 (fun j => ev (y j)) : Amb n) := by
    simp [polyDot, PiLp.inner_apply, mul_comm]
  have hU :
      (WithLp.toLp 2 (fun i : Fin n => ev (X (none, i) - C ((e : Amb n) i) *
        ∑ j : Fin n, C ((e : Amb n) j) * X (none, j))) : Amb n) = Bg.spinProj e (q none) := by
    ext i
    simp [ev, Bg.spinProj, PiLp.inner_apply, mul_comm]
  have hM :
      (WithLp.toLp 2 (fun i : Fin n => ev (∑ k, C (weight k) * X (some k, i))) : Amb n) =
        ∑ k, weight k • q (some k) := by
    ext i
    simp [ev]
  change ev (costQuarticPoly weight e) = _
  have hx (i : K) : (WithLp.toLp 2 (fun j => ev (X (some i, j))) : Amb n) = q (some i) := by
    ext j
    simp [ev]
  simp only [map_mul, map_sub, map_sum] at hU hM
  simp only [costQuarticPoly, map_add, map_mul, map_sub, map_sum, hdot, real_inner_self_eq_norm_sq,
    hx]
  have hsub (x y : Fin n → ℝ) :
      (WithLp.toLp 2 (fun j => x j - y j) : Amb n) =
        (WithLp.toLp 2 x : Amb n) - (WithLp.toLp 2 y : Amb n) := rfl
  rw [hsub]
  simp only [hU, hM]
  simp only [ev, eval_C]
  ring

theorem costQuarticPoly_norm {K : Type*} [Fintype K] (weight : K → ℝ)
    (hw : ∀ k, 0 ≤ weight k) (hs : ∑ k, weight k = 1) (e : Sph n) :
    liftPolyNorm (fun _ => 1) (costQuarticPoly weight e) ≤
      (n : ℝ) * ((n : ℝ) * ((n : ℝ) + 2)) +
        (n + (n : ℝ) * (1 + n) ^ 2) ^ 2 / 8 := by
  classical
  let w : Option K × Fin n → ℝ := fun _ => 1
  have hw₀ : ∀ i, 0 ≤ w i := fun _ => zero_le_one
  change liftPolyNorm w _ ≤ _
  dsimp only [costQuarticPoly]
  have he (i : Fin n) : |(e : Amb n) i| ≤ 1 :=
    (PiLp.norm_apply_le (e : Amb n) i).trans (by simp)
  have hm (i : Fin n) : liftPolyNorm w (∑ k : K, C (weight k) * X (some k, i)) ≤ 1 := by
    refine (polyNorm_sum w hw₀ _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq hs)
    exact (polyNorm_C_mul_le w hw₀ _ _).trans_eq (by
      rw [polyNorm_X, abs_of_nonneg (hw k), show w (some k, i) = 1 by rfl, mul_one])
  have hu (i : Fin n) : liftPolyNorm w (X (none, i) - C ((e : Amb n) i) *
      ∑ j : Fin n, C ((e : Amb n) j) * X (none, j)) ≤ 1 + n := by
    refine (polyNorm_sub w hw₀ _ _).trans ?_
    rw [polyNorm_X, show w (none, i) = 1 by rfl]
    refine add_le_add_right ?_ _
    have hb : liftPolyNorm w (∑ j : Fin n, C ((e : Amb n) j) * X (none, j)) ≤ n := by
      refine (polyNorm_sum w hw₀ _ _).trans ((Finset.sum_le_sum
        (g := fun _ : Fin n => (1 : ℝ)) fun j _ => ?_).trans_eq ?_)
      · exact (polyNorm_C_mul_le w hw₀ _ _).trans (by
          simpa only [polyNorm_X, show w (none, j) = 1 by rfl, mul_one] using he j)
      · simp
    exact (polyNorm_C_mul_le w hw₀ _ _).trans (by
      simpa using mul_le_mul (he i) hb (polyNorm_nonneg w hw₀ _) (by norm_num : 0 ≤ (1 : ℝ)))
  have hM := norm_polyDot w hw₀ _ _ 1 1 zero_le_one hm hm
  have hU := norm_polyDot w hw₀ _ _ (1 + n) (1 + n) (by positivity) hu hu
  have hA : liftPolyNorm w (∑ k : K, C (weight k) *
      polyDot (fun j : Fin n => X (some k, j)) (fun j : Fin n => X (some k, j))) ≤ n := by
    refine (polyNorm_sum w hw₀ _ _).trans ((Finset.sum_le_sum
      (g := fun k => weight k * n) fun k _ => ?_).trans_eq ?_)
    · refine (polyNorm_C_mul_le w hw₀ _ _).trans ?_
      rw [abs_of_nonneg (hw k)]
      apply mul_le_mul_of_nonneg_left _ (hw k)
      simpa [polyNorm_X, w] using norm_polyDot w hw₀ (fun j => X (some k, j))
        (fun j => X (some k, j)) 1 1 zero_le_one (fun j => (polyNorm_X w (some k, j)).le)
        (fun j => (polyNorm_X w (some k, j)).le)
    · rw [← Finset.sum_mul, hs, one_mul]
  have hD := norm_polyDot w hw₀ _ _ ((1 + n) + 1) 1 (by positivity)
    (fun i => (polyNorm_sub w hw₀ _ _).trans (add_le_add (hu i) (hm i))) hm
  have hδ := (polyNorm_sub w hw₀ _ _).trans (add_le_add hM hU)
  refine (polyNorm_add w hw₀ _ _).trans (add_le_add ?_ ?_)
  · refine (polyNorm_C_mul_le w hw₀ _ _).trans (mul_le_mul_of_nonneg_left
      ((polyNorm_mul w hw₀ _ _).trans (mul_le_mul
        ((polyNorm_sub w hw₀ _ _).trans (add_le_add hA hM)) hD
        (polyNorm_nonneg w hw₀ _) (by positivity))) (abs_nonneg _)) |>.trans_eq ?_
    rw [abs_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
    ring
  · refine (polyNorm_C_mul_le w hw₀ _ _).trans (mul_le_mul_of_nonneg_left
      ((polyNorm_mul w hw₀ _ _).trans (mul_le_mul hδ hδ (polyNorm_nonneg w hw₀ _)
        (by positivity))) (abs_nonneg _)) |>.trans_eq ?_
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    ring

end

end SigmaModel.LiftFlat
