module

public import SigmaModel.Proofs.Obs.Grid.Geometry
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Discrete differences of summable lattice coefficients, needed for the path estimates
at L980–L982 and L6736–L6738. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- Iterated lattice differences compose in the order of the lists. -/
theorem latticeDiff_append (ds es : List (Fin 2)) (f : Lattice → ℝ) :
    latticeDiff (ds ++ es) f = latticeDiff es (latticeDiff ds f) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.cons_append, latticeDiff]
    exact ih _

/-- Finite differences preserve summability. -/
theorem latticeDiff_summable (ds : List (Fin 2)) {f : Lattice → ℝ}
    (hf : Summable f) : Summable (latticeDiff ds f) := by
  induction ds generalizing f with
  | nil => exact hf
  | cons μ ds ih =>
    apply ih
    exact (hf.comp_injective (i := fun x : Lattice => x + unitStep μ)
      (fun _ _ h => add_right_cancel h)).sub hf

/-- The sum of forward differences along a positive coordinate ray telescopes to the base. -/
theorem forwardDiff_tsum {f : Lattice → ℝ} (hf : Summable f) (x : Lattice)
    (μ : Fin 2) :
    (∑' n : ℕ, latticeDiff [μ] f (x + Pi.single μ (n : ℤ))) = -f x := by
  let e (n : ℕ) : Lattice := x + Pi.single μ (n : ℤ)
  have hi : Function.Injective e := by
    intro m n hm
    have he := congrFun hm μ
    simp only [e, Pi.add_apply, Pi.single_eq_same, add_right_inj] at he
    exact_mod_cast he
  have hs : Summable (fun n => f (e n)) := hf.comp_injective hi
  have hss : Summable (fun n => f (e (n + 1))) := (summable_nat_add_iff 1).mpr hs
  have he (n : ℕ) : e n + unitStep μ = e (n + 1) := by
    simp only [e, unitStep, Nat.cast_add, Nat.cast_one, Pi.single_add, add_assoc]
  change (∑' n : ℕ, (f (e n + unitStep μ) - f (e n))) = _
  simp_rw [he]
  rw [hss.tsum_sub hs, hs.tsum_eq_zero_add]
  simp [e]

/-- A summable function on the plane is bounded pointwise by the absolute sum of
its mixed coordinate difference. -/
theorem abs_le_mixed_difference_sum {f : Lattice → ℝ} (hf : Summable f) (x : Lattice) :
    |f x| ≤ ∑' z : Lattice, |latticeDiff [0, 1] f z| := by
  rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, latticeDiff_append]
  let d := latticeDiff [1] (latticeDiff [0] f)
  let e (p : ℕ × ℕ) : Lattice := x + Pi.single 0 (p.1 : ℤ) + Pi.single 1 (p.2 : ℤ)
  have hi : Function.Injective e := by
    rintro ⟨m,n⟩ ⟨k,l⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [e] at h0 h1
    exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)
  have hf0 : Summable (latticeDiff [0] f) := latticeDiff_summable [0] hf
  have hd : Summable d := latticeDiff_summable [1] hf0
  have hs : Summable (fun p => d (e p)) := hd.comp_injective hi
  have he : (∑' p : ℕ × ℕ, d (e p)) = f x := by
    rw [hs.tsum_prod]
    have hh (n : ℕ) : (∑' m : ℕ, d (e (n,m))) =
        -latticeDiff [0] f (x + Pi.single 0 (n : ℤ)) := by
      have h := forwardDiff_tsum hf0 (x + Pi.single 0 (n : ℤ)) 1
      simpa only [d, e] using h
    simp_rw [hh]
    rw [tsum_neg, forwardDiff_tsum hf x 0, neg_neg]
  rw [← he]
  calc
    _ ≤ ∑' p : ℕ × ℕ, |d (e p)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' z : Lattice, |d z| := by
      exact (hd.norm.comp_injective hi).tsum_le_tsum_of_inj e hi
        (fun _ _ => abs_nonneg _) (fun _ => le_rfl) hd.norm

/-- The absolute difference bounds of a regular grid imply pointwise bounds with
two additional inverse powers of the side. -/
theorem grid_weight_difference_pointwise {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (ds : List (Fin 2)) (x : Lattice) :
    |latticeDiff ds g.weight x| ≤ A (ds.length + 2) / (g.side : ℝ) ^ (ds.length + 2) := by
  have hw : Summable g.weight := summable_of_ne_finset_zero (s := g.block) (fun k hk => by
    have hi : g.index k ≠ 0 := fun h => hk ((ObsGrid.mem_block_iff_index hg.lawful k).mpr h)
    simp [StepGrid.weight, StepGrid.rawWeight, hi])
  have h := abs_le_mixed_difference_sum (latticeDiff_summable ds hw) x
  rw [← latticeDiff_append] at h
  refine h.trans (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) fun S => ?_)
  have he : (ds ++ [0, 1]).length = ds.length + 2 := by simp
  have hh := hg.diff_le (ds ++ [0, 1]) S
  rw [he] at hh
  exact hh

end SigmaModel.ObsEdgeMap
