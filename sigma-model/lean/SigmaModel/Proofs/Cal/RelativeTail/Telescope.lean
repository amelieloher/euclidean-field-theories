module

public import SigmaModel.Statements.Cal.ScalarSteps

/-!
# The exact telescope of relative errors, P2:L5070–5075

With `D i = calProduct s z i`, the relative error at level `i` is the undoing of the initial
cutoff, weighted by `D 0 / D i`, plus the mean defects of the steps below `i`, weighted by
`D k / D i`.
-/

public section

namespace SigmaModel.CalScalarRelativeTail

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal

variable {s : Schedule} {hs : s.Valid}

private theorem filter_lt_succ (k : Fin s.J) :
    (Finset.univ.filter fun m : Fin s.J => m.val < k.succ.val) =
      insert k (Finset.univ.filter fun m : Fin s.J => m.val < k.castSucc.val) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
    Fin.val_castSucc, Fin.ext_iff]
  omega

theorem calProduct_zero (z : Fin s.J → ℝ) : calProduct s z 0 = s.β ^ spinNu s.n 1 := by
  simp [calProduct]

theorem calProduct_succ (z : Fin s.J → ℝ) (k : Fin s.J) :
    calProduct s z k.succ = calProduct s z k.castSucc * z k := by
  unfold calProduct
  rw [filter_lt_succ, Finset.prod_insert (by simp), mul_comm (z k), mul_assoc]

private theorem sum_telescope {V : Type*} [AddCommGroup V] [Module ℝ V] (z : Fin s.J → ℝ)
    (a : Fin (s.J+1) → V) (i : Fin (s.J+1)) :
    calProduct s z 0 • a 0 - calProduct s z i • a i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin s.J => k.val < i.val),
        calProduct s z k.castSucc • (a k.castSucc - z k • a k.succ) := by
  induction i using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [filter_lt_succ, Finset.sum_insert (by simp), ← ih, calProduct_succ]
    module

/-- Averages commute with differences. -/
theorem average_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i j : Fin (s.J+1))
    (f g : s.LevelSite true i → V) (y : s.LevelSite true j) :
    average s hs true i j (fun x => f x - g x) y =
      average s hs true i j f y - average s hs true i j g y := by
  simp only [average, Finset.sum_sub_distrib, smul_sub]

/-- The exact decomposition of the relative error at level `i`, observed at level `j`. -/
theorem relative_telescope (z : Fin s.J → ℝ) (i j : Fin (s.J+1))
    (hi : calProduct s z i ≠ 0) (v : Run s true) (y : s.LevelSite true j) :
    (calProduct s z i)⁻¹ • v.X hs j y -
        average s hs true i j (fun x => (v.v i x : Amb s.n)) y =
      (calProduct s z 0 / calProduct s z i) •
          average s hs true 0 j (fun x => (v.q x : Amb s.n) - (v.v 0 x : Amb s.n)) y +
        ∑ k ∈ Finset.univ.filter (fun k : Fin s.J => k.val < i.val),
          (calProduct s z k.castSucc / calProduct s z i) • meanDefect hs z k j v y := by
  have h := sum_telescope z
    (fun m : Fin (s.J+1) => average s hs true m j (fun x => (v.v m x : Amb s.n)) y) i
  have hsum : ∑ k ∈ Finset.univ.filter (fun k : Fin s.J => k.val < i.val),
        (calProduct s z k.castSucc / calProduct s z i) • meanDefect hs z k j v y =
      (calProduct s z i)⁻¹ • ∑ k ∈ Finset.univ.filter (fun k : Fin s.J => k.val < i.val),
        calProduct s z k.castSucc • meanDefect hs z k j v y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, div_eq_inv_mul]
  unfold meanDefect at hsum ⊢
  have hX : v.X hs j y = calProduct s z 0 •
      average s hs true 0 j (fun x => (v.q x : Amb s.n)) y := by
    rw [calProduct_zero]
    rfl
  rw [hsum, ← h, average_sub, hX]
  match_scalars <;> field_simp
  ring

end SigmaModel.CalScalarRelativeTail
