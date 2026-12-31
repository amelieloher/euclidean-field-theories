module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weighted Hessian comparison, P2:L1065 and L1074

The estimates work on a finite product of normed spaces, including distinct tangent
planes at each site.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open scoped BigOperators

section Product

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]

omit [∀ x, NormedSpace ℝ (E x)] in
/-- The product vector is the sum of its single-site components. -/
private theorem sum_single (v : ∀ x, E x) : (∑ x, Pi.single x (v x)) = v := by
  ext x
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Pi.single_eq_of_ne (Ne.symm hy)]
  · simp

/-- Expand a continuous bilinear form over site insertions. -/
theorem bilinear_site_sum (H : (∀ x, E x) →L[ℝ] (∀ x, E x) →L[ℝ] ℝ)
    (v w : ∀ x, E x) :
    H v w = ∑ x, ∑ y, H (Pi.single x (v x)) (Pi.single y (w y)) := by
  conv_lhs => rw [← sum_single v, ← sum_single w]
  rw [map_sum]
  simp only [sum_apply, map_sum]
  exact Finset.sum_comm

omit [DecidableEq X] in
/-- An absolute row and column budget bounds a bilinear error against the square norm. -/
theorem sum_pair_le_sq (K : X → X → ℝ) (B : ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y ≤ B)
    (hcol : ∀ y, ∑ x, K x y ≤ B) (v : X → ℝ) :
    ∑ x, ∑ y, K x y * v x * v y ≤ B * ∑ x, v x ^ 2 := by
  calc
    _ ≤ ∑ x, ∑ y, K x y * ((v x ^ 2 + v y ^ 2) / 2) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hK x y)
      nlinarith [sq_nonneg (v x - v y)]
    _ = ((∑ x, (∑ y, K x y) * v x ^ 2) +
        ∑ y, (∑ x, K x y) * v y ^ 2) / 2 := by
      simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_add, Finset.sum_add_distrib]
      congr 1
      congr 1
      · simp_rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ ≤ _ := by
      have h1 : ∑ x, (∑ y, K x y) * v x ^ 2 ≤ B * ∑ x, v x ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (hrow x) (sq_nonneg _)
      have h2 : ∑ y, (∑ x, K x y) * v y ^ 2 ≤ B * ∑ y, v y ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)
      linarith

/-- A positive site weight preserves coercivity up to its row and column error budget. -/
theorem weighted_bilinear_lower
    (H : (∀ x, E x) →L[ℝ] (∀ x, E x) →L[ℝ] ℝ)
    (a B : ℝ) (K : X → X → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, ∑ y, K x y ≤ B)
    (hcol : ∀ y, ∑ x, K x y ≤ B)
    (hcoer : ∀ v : ∀ x, E x, a * ∑ x, ‖v x‖ ^ 2 ≤ H v v)
    (w : X → ℝ) (hw : ∀ x, 0 < w x)
    (herr : ∀ x y (u : E x) (v : E y),
      |w y / w x - 1| * |H (Pi.single x u) (Pi.single y v)| ≤ K x y * ‖u‖ * ‖v‖)
    (v : ∀ x, E x) :
    (a - B) * ∑ x, (w x * ‖v x‖) ^ 2 ≤ H v (fun x => w x ^ 2 • v x) := by
  let p : ∀ x, E x := fun x => w x • v x
  have hp : ∀ x, ‖p x‖ = w x * ‖v x‖ := by
    intro x
    simp [p, norm_smul, Real.norm_eq_abs, abs_of_pos (hw x)]
  have hco := hcoer p
  simp_rw [hp] at hco
  have hdiff : H p p - H v (fun x => w x ^ 2 • v x) ≤
      B * ∑ x, (w x * ‖v x‖) ^ 2 := by
    calc
      _ = ∑ x, ∑ y, (w x * w y - w y ^ 2) *
          H (Pi.single x (v x)) (Pi.single y (v y)) := by
        rw [bilinear_site_sum H p p, bilinear_site_sum H v]
        simp only [p, Pi.single_smul, map_smul, smul_apply,
          smul_eq_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring
      _ ≤ ∑ x, ∑ y, K x y * (w x * ‖v x‖) * (w y * ‖v y‖) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have h := herr x y (v x) (v y)
        have hid : w x * w y - w y ^ 2 = -(w y / w x - 1) * (w x * w y) := by
          field_simp [ne_of_gt (hw x)]
          ring
        rw [hid]
        apply le_trans (le_abs_self _)
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (mul_pos (hw x) (hw y))]
        calc
          _ = (w x * w y) * (|w y / w x - 1| *
              |H (Pi.single x (v x)) (Pi.single y (v y))|) := by ring
          _ ≤ (w x * w y) * (K x y * ‖v x‖ * ‖v y‖) :=
            mul_le_mul_of_nonneg_left h (mul_nonneg (hw x).le (hw y).le)
          _ = _ := by ring
      _ ≤ _ := sum_pair_le_sq K B hK hrow hcol _
  linarith

end Product

/-- Integrate a lower bound on a Hessian along a line segment. -/
theorem line_gradient_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {u v p : E} {a : ℝ}
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 F (u + t • (v - u)))
    (hh : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      a ≤ iteratedFDeriv ℝ 2 F (u + t • (v - u)) ![v - u, p]) :
    a ≤ fderiv ℝ F v p - fderiv ℝ F u p := by
  let g : ℝ → ℝ := fun t => fderiv ℝ F (u + t • (v - u)) p
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt g (iteratedFDeriv ℝ 2 F (u + t • (v - u)) ![v - u, p]) t := by
    have hf : DifferentiableAt ℝ (fderiv ℝ F) (u + t • (v - u)) :=
      ((hs t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hline : HasDerivAt (fun s : ℝ => u + s • (v - u)) (v - u) t := by
      simpa using ((hasDerivAt_id t).smul_const (v - u)).const_add u
    have hgrad : HasDerivAt (fun s : ℝ => fderiv ℝ F (u + s • (v - u)))
        (fderiv ℝ (fderiv ℝ F) (u + t • (v - u)) (v - u)) t :=
      hf.hasFDerivAt.comp_hasDerivAt t hline
    have heval := (ContinuousLinearMap.apply ℝ ℝ p).hasFDerivAt.comp_hasDerivAt t hgrad
    rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact heval
  have hdiff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  have h := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    hdiff.continuousOn (hdiff.mono interior_subset) (C := a)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hh t (interior_subset ht))
    (0 : ℝ) (by simp) 1 (by simp) (by norm_num)
  simpa [g] using h

section Minimum

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {E : X → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]

omit [Fintype X] [DecidableEq X] in
private theorem product_ball_convex (r : ℝ) :
    Convex ℝ {z : ∀ x, E x | ∀ x, ‖z x‖ ≤ r} := by
  intro u hu v hv a b ha hb hab x
  change ‖a • u x + b • v x‖ ≤ r
  calc
    _ ≤ ‖a • u x‖ + ‖b • v x‖ := norm_add_le _ _
    _ = a * ‖u x‖ + b * ‖v x‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left (hu x) ha)
      (mul_le_mul_of_nonneg_left (hv x) hb)
    _ = r := by rw [← add_mul, hab, one_mul]

omit [DecidableEq X] in
/-- A constrained minimum has nonnegative derivative toward any feasible displacement. -/
theorem minimum_direction_nonneg {F : (∀ x, E x) → ℝ}
    {u v : ∀ x, E x} {r : ℝ} (hu : ∀ x, ‖u x‖ ≤ r) (hv : ∀ x, ‖v x‖ ≤ r)
    (hmin : ∀ z : ∀ x, E x, (∀ x, ‖z x‖ ≤ r) → F u ≤ F z)
    (hf : DifferentiableAt ℝ F u) (w : X → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ fderiv ℝ F u (fun x => w x • (v x - u x)) := by
  let B : Set (∀ x, E x) := {z | ∀ x, ‖z x‖ ≤ r}
  let d : ∀ x, E x := fun x => w x • (v x - u x)
  have hfeas : u + d ∈ B := by
    intro x
    change ‖u x + w x • (v x - u x)‖ ≤ r
    rw [show u x + w x • (v x - u x) = (1 - w x) • u x + w x • v x by
      rw [sub_smul, one_smul, smul_sub]; abel]
    calc
      _ ≤ ‖(1 - w x) • u x‖ + ‖w x • v x‖ := norm_add_le _ _
      _ = (1 - w x) * ‖u x‖ + w x * ‖v x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hw x).2), abs_of_nonneg (hw x).1]
      _ ≤ (1 - w x) * r + w x * r := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hu x) (sub_nonneg.mpr (hw x).2))
          (mul_le_mul_of_nonneg_left (hv x) (hw x).1)
      _ = r := by ring
  have hlocal : IsLocalMinOn F B u := (show IsMinOn F B u from hmin).isLocalMinOn
  have hB : Convex ℝ B := product_ball_convex r
  have hmem : u ∈ B := hu
  have hseg : segment ℝ u (u + d) ⊆ B := hB.segment_subset hmem hfeas
  exact hlocal.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset hseg)

/-- Weighted squared displacement from a minimum is controlled by the residual
gradient of a feasible comparison point. -/
theorem weighted_minimum_bound {F : (∀ x, E x) → ℝ} {u v : ∀ x, E x} {r a : ℝ}
    (ha : 0 < a) (hu : ∀ x, ‖u x‖ ≤ r) (hv : ∀ x, ‖v x‖ ≤ r)
    (hmin : ∀ z : ∀ x, E x, (∀ x, ‖z x‖ ≤ r) → F u ≤ F z)
    (hs : ∀ z : ∀ x, E x, (∀ x, ‖z x‖ ≤ r) → ContDiffAt ℝ 2 F z)
    (w : X → ℝ) (hw : ∀ x, w x ∈ Set.Icc (0 : ℝ) 1)
    (hh : ∀ z : ∀ x, E x, (∀ x, ‖z x‖ ≤ r) → ∀ d : ∀ x, E x,
      a * ∑ x, (w x * ‖d x‖) ^ 2 ≤
        iteratedFDeriv ℝ 2 F z ![d, fun x => w x ^ 2 • d x])
    (R : X → ℝ) (hR : ∀ x (p : E x),
      |fderiv ℝ F v (Pi.single x p)| ≤ R x * ‖p‖) :
    a ^ 2 * ∑ x, (w x * ‖v x - u x‖) ^ 2 ≤ ∑ x, (w x * R x) ^ 2 := by
  let d := v - u
  let p : ∀ x, E x := fun x => w x ^ 2 • d x
  let S := ∑ x, (w x * ‖d x‖) ^ 2
  let T := ∑ x, (w x * R x) ^ 2
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∀ x, ‖(u + t • d) x‖ ≤ r := by
    have he : u + t • d = (1 - t) • u + t • v := by
      dsimp [d]
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [he]
    exact product_ball_convex (E := E) r (x := u) (y := v) hu hv
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hgrad : a * S ≤ fderiv ℝ F v p - fderiv ℝ F u p :=
    line_gradient_lower (fun t ht => hs _ (hline t ht)) (fun t ht => hh _ (hline t ht) d)
  have hpos : 0 ≤ fderiv ℝ F u p :=
    minimum_direction_nonneg hu hv hmin ((hs u hu).differentiableAt (by norm_num))
      (fun x => w x ^ 2) (fun x => ⟨sq_nonneg _, by
        nlinarith [(hw x).1, (hw x).2, mul_nonneg (hw x).1 (sub_nonneg.mpr (hw x).2)]⟩)
  have hupper : fderiv ℝ F v p ≤ ∑ x, w x * ‖d x‖ * (w x * R x) := by
    conv_lhs => rw [← sum_single p]
    rw [map_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [p, Pi.single_smul, map_smul, smul_eq_mul]
    calc
      _ ≤ w x ^ 2 * |fderiv ℝ F v (Pi.single x (d x))| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ w x ^ 2 * (R x * ‖d x‖) :=
        mul_le_mul_of_nonneg_left (hR _ _) (sq_nonneg _)
      _ = _ := by ring
  have hbound : a * S ≤ ∑ x, w x * ‖d x‖ * (w x * R x) := by linarith
  have hsq : 2 * a * (∑ x, w x * ‖d x‖ * (w x * R x)) ≤ a ^ 2 * S + T := by
    dsimp only [S, T]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by
      nlinarith [sq_nonneg (a * (w x * ‖d x‖) - w x * R x)]
  have hm := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2 * a by positivity)
  change a ^ 2 * S ≤ T
  nlinarith

end Minimum

end SigmaModel.CompactMinimumComparison
