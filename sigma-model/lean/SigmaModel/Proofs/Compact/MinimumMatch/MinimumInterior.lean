module

public import SigmaModel.Proofs.Compact.MinimumMatch.Coercivity
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import SigmaModel.Statements.Compact.Kernels

/-!
# Interior control for the conditional minimum (P2:L1049–1051).
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact Finset

/-- Extend a single-site unit-vector derivative bound by homogeneity. -/
theorem linear_site_scale {X : Type*} [Fintype X] [DecidableEq X]
    {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    (A : (∀ x, E x) →L[ℝ] ℝ) (R : X → ℝ)
    (h : ∀ x (v : E x), ‖v‖ ≤ 1 → |A (Pi.single x v)| ≤ R x) :
    ∀ x (v : E x), |A (Pi.single x v)| ≤ R x * ‖v‖ := by
  intro x v
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hn : ‖w‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']
  have he : v = ‖v‖ • w := by dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  conv_lhs => rw [he]
  rw [Pi.single_smul, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hp.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (h x w hn) hp.le

/-- Right-hand-side estimate for an individual minimum coordinate. -/
theorem coordinate_bound {g : Grid} {n : ℕ} (T : Config g.X n)
    {F : TangentCoords T → ℝ} {r a ε B R : ℝ} (hr : 0 ≤ r) (ha : 0 < a)
    (hε : 0 < ε) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hMass : ∀ o : g.Y, ∑ x, Real.exp (-(2 * ε) * siteDist o (g.index x)) ≤ B)
    (hs : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ r) → ContDiffAt ℝ 2 F z)
    (hh : ∀ o : g.Y, ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ r) →
      ∀ d : TangentCoords T,
      a * ∑ x, (Real.exp (-ε * siteDist o (g.index x)) * ‖d x‖) ^ 2 ≤
        iteratedFDeriv ℝ 2 F z ![d, fun x => Real.exp (-ε * siteDist o (g.index x)) ^ 2 • d x])
    (hgrad : ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 → |fderiv ℝ F 0 (Pi.single x v)| ≤ R)
    (u : TangentCoords T) (hu : ∀ x, ‖u x‖ ≤ r)
    (hmin : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ r) → F u ≤ F z) :
    ∀ x, ‖u x‖ ≤ (Real.sqrt B / a) * R := by
  intro x
  let w (y : g.X) := Real.exp (-ε * siteDist (g.index x) (g.index y))
  have hw : ∀ y, w y ∈ Set.Icc (0 : ℝ) 1 := fun y =>
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (by positivity))⟩
  have h := weighted_minimum_bound ha hu (v := 0) (by simpa using hr)
    hmin hs w hw (hh (g.index x)) (fun _ => R) (linear_site_scale _ _ hgrad)
  have hcoord : ‖u x‖ ^ 2 ≤ ∑ y, (w y * ‖(0 : TangentCoords T) y - u y‖) ^ 2 := by
    have hwx : w x = 1 := by simp [w, siteDist]
    have hsum := Finset.single_le_sum
      (f := fun y : g.X => (w y * ‖(0 : TangentCoords T) y - u y‖) ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    simpa only [hwx, Pi.zero_apply, zero_sub, norm_neg, one_mul] using hsum
  have hm : ∑ y : g.X, (w y * R) ^ 2 ≤ B * R ^ 2 := by
    simp_rw [mul_pow, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
    simpa only [w, ← Real.exp_nat_mul, Nat.cast_ofNat, show ∀ d : ℝ,
      2 * (-ε * d) = -(2 * ε) * d by intro; ring] using hMass (g.index x)
  have hsq : a ^ 2 * ‖u x‖ ^ 2 ≤ B * R ^ 2 :=
    (mul_le_mul_of_nonneg_left hcoord (sq_nonneg a)).trans (h.trans hm)
  have hsqrt := Real.sq_sqrt hB
  have hpos : 0 ≤ Real.sqrt B * R := by positivity
  have hle : a * ‖u x‖ ≤ Real.sqrt B * R := by
    by_contra hn
    have hlt := lt_of_not_ge hn
    have hmul := mul_self_lt_mul_self hpos hlt
    nlinarith
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hle)

/-- The site derivative is bounded on the whole box by its value at zero and
a row budget for the Hessian. -/
theorem gradient_box_bound {g : Grid} {n : ℕ} (T : Config g.X n)
    {F : TangentCoords T → ℝ} {r G B : ℝ} (hr : 0 ≤ r)
    (hs : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ r) → ContDiffAt ℝ 2 F z)
    (hzero : ∀ x (v : Bg.SpinTangent (T x)), ‖v‖ ≤ 1 →
      |fderiv ℝ F 0 (Pi.single x v)| ≤ G)
    (K : g.X → g.X → ℝ) (hK : ∀ x y, 0 ≤ K x y)
    (hrow : ∀ y, ∑ x, K x y ≤ B)
    (hess : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ r) → ∀ x y
      (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y)),
      |iteratedFDeriv ℝ 2 F z ![Pi.single x v, Pi.single y w]| ≤ K x y * ‖v‖ * ‖w‖)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ r)
    (y : g.X) (v : Bg.SpinTangent (T y)) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ F z (Pi.single y v)| ≤ G + B * r := by
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∀ x, ‖(t • z) x‖ ≤ r := by
    intro x
    change ‖t • z x‖ ≤ r
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc
      _ ≤ 1 * ‖z x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ ≤ r := by simpa using hz x
  have hess' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |iteratedFDeriv ℝ 2 F (t • z) ![z, Pi.single y v]| ≤ B * r := by
    rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      bilinear_site_sum]
    calc
      _ ≤ ∑ x, ∑ j, |(fderiv ℝ (fderiv ℝ F) (t • z))
          (Pi.single x (z x)) (Pi.single j ((Pi.single y v : TangentCoords T) j))| := by
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => abs_sum_le_sum_abs _ _)
      _ = ∑ x, |iteratedFDeriv ℝ 2 F (t • z) ![Pi.single x (z x), Pi.single y v]| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single y]
        · simp [iteratedFDeriv_two_apply]
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
      _ ≤ ∑ x, K x y * r := by
        refine Finset.sum_le_sum fun x _ => (hess _ (hline t ht) x y (z x) v).trans ?_
        calc
          _ ≤ K x y * r * 1 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hz x) (hK x y)) hv
              (norm_nonneg _) (mul_nonneg (hK x y) hr)
          _ = _ := mul_one _
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow y) hr
  have hlo := line_gradient_lower (u := 0) (v := z) (p := Pi.single y v) (a := -(B * r))
    (fun t ht => by simp only [sub_zero, zero_add]; exact hs _ (hline t ht))
    (fun t ht => by simp only [sub_zero, zero_add]; exact (abs_le.mp (hess' t ht)).1)
  have hhi := line_gradient_lower (u := 0) (v := z) (p := -Pi.single y v) (a := -(B * r))
    (fun t ht => by simp only [sub_zero, zero_add]; exact hs _ (hline t ht))
    (fun t ht => by
      simp only [sub_zero, zero_add, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_neg]
      have h := (abs_le.mp (hess' t ht)).2
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith)
  rw [map_neg, map_neg] at hhi
  have h := abs_le.mp (hzero y v hv)
  rw [abs_le]
  constructor <;> linarith

/-- Pointwise comparison of a minimum with a feasible spin copy, from a weighted
sum of its residual gradients. -/
theorem comparison_point_bound {g : Grid} {n : ℕ} (T : Config g.X n)
    {F : TangentCoords T → ℝ} {r a ε B h : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hB : 0 ≤ B) (hh : 0 ≤ h) (u v : TangentCoords T)
    (hu : ∀ x, ‖u x‖ ≤ r) (hv : ∀ x, ‖v x‖ ≤ r)
    (hmin : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ r) → F u ≤ F z)
    (hs : ∀ z : TangentCoords T, (∀ x, ‖z x‖ ≤ r) → ContDiffAt ℝ 2 F z)
    (x : g.X)
    (hH : ∀ z : TangentCoords T, (∀ y, ‖z y‖ ≤ r) → ∀ d : TangentCoords T,
      a * ∑ y, (Real.exp (-ε * siteDist (g.index x) (g.index y)) * ‖d y‖) ^ 2 ≤
        iteratedFDeriv ℝ 2 F z
          ![d, fun y => Real.exp (-ε * siteDist (g.index x) (g.index y)) ^ 2 • d y])
    (R : g.X → ℝ) (hR : ∀ y (p : Bg.SpinTangent (T y)), ‖p‖ ≤ 1 →
      |fderiv ℝ F v (Pi.single y p)| ≤ R y)
    (hres : ∑ y, (Real.exp (-ε * siteDist (g.index x) (g.index y)) * R y) ^ 2 ≤ B * h ^ 2) :
    ‖v x - u x‖ ≤ (Real.sqrt B / a) * h := by
  let w (y : g.X) := Real.exp (-ε * siteDist (g.index x) (g.index y))
  have hw : ∀ y, w y ∈ Set.Icc (0 : ℝ) 1 := fun y =>
    ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (by positivity))⟩
  have hcoord : ‖v x - u x‖ ^ 2 ≤ ∑ y, (w y * ‖v y - u y‖) ^ 2 := by
    have hwx : w x = 1 := by simp [w, siteDist]
    simpa only [hwx, one_mul] using Finset.single_le_sum
      (f := fun y : g.X => (w y * ‖v y - u y‖) ^ 2)
      (fun y _ => sq_nonneg _) (Finset.mem_univ x)
  have hsq : a ^ 2 * ‖v x - u x‖ ^ 2 ≤ B * h ^ 2 :=
    (mul_le_mul_of_nonneg_left hcoord (sq_nonneg a)).trans
      ((weighted_minimum_bound ha hu hv hmin hs w hw hH R
        (linear_site_scale _ _ hR)).trans hres)
  have hle : a * ‖v x - u x‖ ≤ Real.sqrt B * h := by
    by_contra hn
    have hlt := lt_of_not_ge hn
    have hmul := mul_self_lt_mul_self (show 0 ≤ Real.sqrt B * h by positivity) hlt
    nlinarith [Real.sq_sqrt hB]
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact hle)

end SigmaModel.CompactMinimumComparison
