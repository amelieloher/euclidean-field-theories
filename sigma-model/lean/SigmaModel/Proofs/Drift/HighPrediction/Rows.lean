module

public import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Folded prediction estimates for `DriftHighPrediction`

L2338 and L2364–L2372. The periodized estimates retain exponential
localization about the anchor block and a factor of displacement over side.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftHighPrediction

noncomputable section

private theorem injective_majorant {U V : Type} (e : U → V) (he : Function.Injective e)
    {f : V → ℝ} {g : U → ℝ} {B : ℝ} (hf : Summable f) (hf₀ : ∀ v, 0 ≤ f v)
    (hB : 0 ≤ B) (hle : ∀ u, g u ≤ f (e u) * B) (hg₀ : ∀ u, 0 ≤ g u) :
    Summable g ∧ (∑' u, g u) ≤ (∑' v, f v) * B := by
  have hs : Summable (f ∘ e) := hf.comp_injective he
  have h1 : Summable (fun u => f (e u) * B) := hs.mul_right B
  have hg := h1.of_nonneg_of_le hg₀ hle
  have h2 : (∑' u, (f ∘ e) u) ≤ ∑' v, f v :=
    Summable.tsum_le_tsum_of_inj e he (fun v _ => hf₀ v) (fun _ => le_rfl) hs hf
  refine ⟨hg, (hg.tsum_le_tsum hle h1).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right h2 hB

private theorem summable_fiber_exp {Y : Type} [AddCommGroup Y] (Q : Periods Y)
    {r : ℝ} (hr : 0 < r) (z : Lattice) (y : Y) :
    Summable (fun u : {u // Q.proj u = y} => Real.exp (-r * euclNorm (z - u.val))) ∧
      (∑' u : {u // Q.proj u = y}, Real.exp (-r * euclNorm (z - u.val))) ≤
        latticeExpSum (r / 2) * Real.exp (-(r / 2) * Q.dist (Q.proj z) y) := by
  let U := {u // Q.proj u = y}
  let e (u : U) := z - u.val
  have he : Function.Injective e := fun u v h => Subtype.ext (sub_right_inj.mp h)
  let f (u : Lattice) := Real.exp (-(r / 2) * euclNorm u)
  have hf := lattice_exp_summable (half_pos hr)
  let b := Real.exp (-(r / 2) * Q.dist (Q.proj z) y)
  have hle (u : U) : Real.exp (-r * euclNorm (z - u.val)) ≤ f (e u) * b := by
    have hd := ObsTorus.dist_sub_le Q z u.val
    rw [u.property] at hd
    dsimp only [b, f, e]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hd (half_pos hr).le]
  exact injective_majorant e he hf (fun _ => Real.exp_nonneg _) (Real.exp_nonneg _) hle
    (fun _ => Real.exp_nonneg _)

private theorem sum_fold_le {Y : Type} [AddCommGroup Y] (Q : Periods Y)
    {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (z : Lattice) (y : Y)
    (p : {u // Q.proj u = y} → ℝ)
    (hp : ∀ u, |p u| ≤ a * Real.exp (-r * euclNorm (z - u.val))) :
    Summable p ∧
      |∑' u, p u| ≤ a * latticeExpSum (r / 2) * Real.exp (-(r / 2) * Q.dist (Q.proj z) y) := by
  obtain ⟨hs, hb⟩ := summable_fiber_exp Q hr z y
  have hp' : Summable (fun u => ‖p u‖) :=
    (hs.mul_left a).of_nonneg_of_le (fun _ => norm_nonneg _) (by simpa [Real.norm_eq_abs] using hp)
  refine ⟨hp'.of_norm, ?_⟩
  rw [← Real.norm_eq_abs, mul_assoc a]
  refine (norm_tsum_le_tsum_norm hp').trans ((hp'.tsum_le_tsum
    (by simpa [Real.norm_eq_abs] using hp) (hs.mul_left a)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb ha

/-- One bound serves all periods, including the identity periods. -/
theorem folded_rows {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) (P : Periods X) (Q : Periods Y) (hP : P.IsCoarse g Q)
    {p : Lattice → Lattice → ℝ} (ht : ∀ x Y Z, p (x + g.mat *ᵥ Z) (Y + Z) = p x Y)
    {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hv : ∀ x Y, |p x Y| ≤ M * Real.exp (-r * euclNorm (g.index x - Y)))
    (hd : ∀ x Y a, |p (x + unitStep a) Y - p x Y| ≤
      M / g.side * Real.exp (-r * euclNorm (g.index x - Y))) :
    let b := 2 * M * latticeExpSum (r / 2) * Real.exp (4 * r)
    let f := foldKernel P.lift Q.proj p
    let block := P.blockOf g Q
    (∀ x Y, |f x Y| ≤ b * Real.exp (-(r / 2) * Q.dist (block x) Y)) ∧
      ∀ x y Y, |f y Y - f x Y| ≤
        b / g.side * P.dist x y *
          Real.exp (-(r / 2) * Q.dist (block x) Y + 8 * r * P.dist x y / g.side) := by
  let S := latticeExpSum (r / 2)
  have hS := latticeExpSum_pos (half_pos hr)
  have hside : (0 : ℝ) < g.side := Nat.cast_pos.mpr hg.side_pos
  have H (x : Lattice) (y : Y) :=
    sum_fold_le Q hr hM.le (g.index x) y (fun z => p x z.val) (fun z => hv x z.val)
  constructor
  · intro x y
    unfold foldKernel
    refine (H (P.lift x) y).2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    have he := Real.one_le_exp (show 0 ≤ 4 * r by positivity)
    exact le_trans (by linarith only [mul_nonneg hM.le hS.le])
      (le_mul_of_one_le_right (by positivity) he)
  · intro x y Y
    let u := P.lift x
    obtain ⟨z, hz, he⟩ := ObsTorus.exists_shortest P x y
    let v := u + z
    have hx : P.proj u = x := P.proj_lift x
    have hy : P.proj v = y := by dsimp only [v]; rw [map_add, hx, hz]; abel
    have hd' : euclNorm (v - u) = P.dist x y := by
      rw [show v - u = z by dsimp only [v]; abel, he]
    have hfoldx := fold_prediction_at_lift P Q hP ht u Y
    have hfoldy := fold_prediction_at_lift P Q hP ht v Y
    rw [hx] at hfoldx
    rw [hy] at hfoldy
    rw [hfoldx, hfoldy, ← (H v Y).1.tsum_sub (H u Y).1]
    let D := P.dist x y
    let a := 2 * M / g.side * D * Real.exp (4 * r + 8 * r * D / g.side)
    have ha : 0 ≤ a := by dsimp [a, D]; positivity [dist_nonneg P x y]
    have hh (Z : {Z // Q.proj Z = Y}) :
        |p v Z.val - p u Z.val| ≤ a * Real.exp (-r * euclNorm (g.index u - Z.val)) := by
      refine (plane_prediction_difference hg hr.le hM.le hd u v Z.val).trans_eq ?_
      rw [hd', show -r * euclNorm (g.index u - Z.val) + 4 * r + 8 * r * D / g.side =
        (4 * r + 8 * r * D / g.side) + -r * euclNorm (g.index u - Z.val) by ring,
        Real.exp_add]
      dsimp only [a, D]
      ring
    refine (sum_fold_le Q hr ha (g.index u) Y _ hh).2.trans_eq ?_
    simp only [u, a, Periods.blockOf, D, Real.exp_add]
    ring

end

end SigmaModel.DriftHighPrediction
