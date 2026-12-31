module

public import SigmaModel.Defs.Density
public import SigmaModel.Proofs.Obs.Fold.LaplaceForm
public import SigmaModel.Proofs.Obs.Fold.Periodisation
import Mathlib.Tactic.Abel

/-! The folded starting form is the torus forward-difference Gram matrix (L778-L782). -/

public section

namespace SigmaModel.ObsFold

open scoped Matrix

private theorem sum_delta_shift {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (f : G → ℝ) (x s : G) :
    (∑ o : G, (if x = o + s then 1 else 0) * f o) = f (x - s) := by
  classical
  rw [Finset.sum_eq_single (x - s)]
  · simp
  · intro o _ ho
    have hn : x ≠ o + s := fun h => ho (by rw [h, add_sub_cancel_right])
    simp [hn]
  · simp

private theorem diff_gram {w : ℕ} [NeZero w] (x y : Site w w) :
    ((diffMatrix w)ᵀ * diffMatrix w) x y =
      (if y = x then 4 else 0) -
      (if y = x + step w w 0 then 1 else 0) - (if y = x - step w w 0 then 1 else 0) -
      (if y = x + step w w 1 then 1 else 0) - (if y = x - step w w 1 then 1 else 0) := by
  classical
  let δ (u : Site w w) : ℝ := if y = u then 1 else 0
  have h (s : Site w w) :
      (∑ o : Site w w, ((if x = o + s then 1 else 0) - (if x = o then 1 else 0)) *
        (δ (o + s) - δ o)) = δ x + δ x - δ (x - s) - δ (x + s) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [sum_delta_shift]
    have hz := sum_delta_shift (fun o => δ (o + s) - δ o) x (0 : Site w w)
    simp only [add_zero, sub_zero] at hz
    rw [hz, sub_add_cancel]
    abel
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  simp only [Matrix.transpose_apply, diffMatrix, Bond.tip]
  change (∑ μ, ∑ o : Site w w, ((if x = o + step w w μ then 1 else 0) -
    (if x = o then 1 else 0)) * (δ (o + step w w μ) - δ o)) = _
  simp only [h, Fin.sum_univ_two]
  have hδ : δ x + δ x + δ x + δ x = if y = x then 4 else 0 := by
    dsimp only [δ]
    split_ifs <;> norm_num
  rw [← hδ]
  change δ x + δ x - δ (x - step w w 0) - δ (x + step w w 0) +
      (δ x + δ x - δ (x - step w w 1) - δ (x + step w w 1)) =
    δ x + δ x + δ x + δ x - δ (x + step w w 0) - δ (x - step w w 0) -
      δ (x + step w w 1) - δ (x - step w w 1)
  abel

theorem fold_laplace (w : ℕ) [NeZero w] :
    foldKernel (Periods.square w w).lift (Periods.square w w).proj (convKer laplaceForm) =
      (diffMatrix w)ᵀ * diffMatrix w := by
  classical
  let T := Periods.square w w
  funext x y
  rw [diff_gram]
  let W := {z : Lattice // T.proj z = y}
  let δ (a : Lattice) (r : ℝ) (z : W) : ℝ := if z.val = T.lift x + a then r else 0
  have hs (a : Lattice) (r : ℝ) : Summable (δ a r) := by
    have hb : Summable (fun z : Lattice => if z = T.lift x + a then r else 0) :=
      summable_of_ne_finset_zero (s := {T.lift x + a}) fun z hz =>
        ite_eq_right (by simpa using hz)
    exact hb.subtype _
  have hp (a : Lattice) (r : ℝ) :
      (∑' z : W, δ a r z) = if y = x + T.proj a then r else 0 := by
    have h := fold_point T T.lift (· + a) r x y
    simpa only [foldKernel, map_add, T.proj_lift, δ] using h
  change (∑' z : W, laplaceForm (z.val - T.lift x)) = _
  have he (z : W) (a : Lattice) : z.val - T.lift x = a ↔ z.val = T.lift x + a := by
    rw [sub_eq_iff_eq_add, add_comm a]
  simp only [laplace_coeff, he]
  change (∑' z : W, (δ 0 4 z - δ ![1, 0] 1 z - δ ![-1, 0] 1 z -
    δ ![0, 1] 1 z - δ ![0, -1] 1 z)) = _
  rw [(((hs 0 4).sub (hs ![1, 0] 1)).sub (hs ![-1, 0] 1) |>.sub (hs ![0, 1] 1)).tsum_sub
    (hs ![0, -1] 1), ((hs 0 4).sub (hs ![1, 0] 1) |>.sub (hs ![-1, 0] 1)).tsum_sub
      (hs ![0, 1] 1), ((hs 0 4).sub (hs ![1, 0] 1)).tsum_sub (hs ![-1, 0] 1),
    (hs 0 4).tsum_sub (hs ![1, 0] 1)]
  simp only [hp, map_zero, add_zero]
  have h₀ : T.proj ![1, 0] = step w w 0 := by simp [T, Periods.square, step]
  have h₁ : T.proj ![0, 1] = step w w 1 := by simp [T, Periods.square, step]
  have hn₀ : T.proj ![-1, 0] = -step w w 0 := by simp [T, Periods.square, step]
  have hn₁ : T.proj ![0, -1] = -step w w 1 := by simp [T, Periods.square, step]
  simp only [h₀, h₁, hn₀, hn₁, ← sub_eq_add_neg]

end SigmaModel.ObsFold
