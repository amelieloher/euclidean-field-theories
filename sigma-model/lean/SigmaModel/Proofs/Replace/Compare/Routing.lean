module

public import SigmaModel.Defs.Replace.Energy
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Bg.Lattice.Paths.ShellSum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translation and routing inequalities (P2:L1310–1315). -/

public section

open SigmaModel.Bg SigmaModel.Bg.PathGeometry

namespace SigmaModel.Replace.Compare

noncomputable section

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
private theorem increment_norm_eq (v : Site R R → Amb 3) (x y : Site R R)
    (j : Fin (coordinatePath (centeredSite (y-x))).length) :
    ‖pathIncrement v x y j‖ = ‖diff v (pathBond x y j)‖ := by
  unfold pathIncrement
  split <;> simp [diff, Bond.tip, norm_sub_rev]

/-- Translation along a fixed displacement costs at most its graph length in counting Lp. -/
theorem sum_shift_rpow_le (v : Site R R → Amb 3) (d : Site R R) {j : ℝ}
    (hj : 1 ≤ j) :
    (∑ x, ‖v (x+d)-v x‖^j) ≤
      (siteDist 0 d : ℝ)^j * ∑ e : Bond R, ‖diff v e‖^j := by
  let n := (coordinatePath (centeredSite d)).length
  let b (x : Site R R) (i : Fin n) :=
    pathBond x (x+d) (Fin.cast (by simp [n]) i)
  have hb (i : Fin n) : Function.Injective (fun x => b x i) := by
    intro x y h
    have hh := (TorusPathCounting.proof R R).1 d i (b x i).1
    obtain ⟨w, hw, hu⟩ := hh
    exact (hu x rfl).trans (hu y (congrArg Prod.fst h.symm)).symm
  have hpath (x : Site R R) :
      ‖v (x+d)-v x‖ ≤ ∑ i : Fin n, ‖diff v (b x i)‖ := by
    have h := (TorusPaths.proof R R x (x+d)).2.2.2.2.2.2.2.2.2 (Amb 3) v
    have hh := h.2.1
    simp_rw [increment_norm_eq] at hh
    let f : Fin n ≃ Fin (coordinatePath (centeredSite ((x+d)-x))).length :=
      finCongr (by simp [n])
    rw [← f.sum_comp] at hh
    exact hh
  have hs (i : Fin n) :
      (∑ x, ‖diff v (b x i)‖^j) ≤ ∑ e : Bond R, ‖diff v e‖^j := by
    exact Finset.sum_le_sum_of_injOn (fun x => b x i) (hb i).injOn
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
  have hn : n = siteDist 0 d := by
    simpa [n] using path_length (0 : Site R R) d
  by_cases hn0 : n = 0
  · have hd : d = 0 := by
      have hh : siteDist 0 d = 0 := hn.symm.trans hn0
      exact ((dist_zero_iff _ _).mp hh).symm
    simp [hd, Real.zero_rpow (by linarith : j ≠ 0)]
    positivity
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  calc
    _ ≤ ∑ x, (∑ i : Fin n, ‖diff v (b x i)‖)^j :=
      Finset.sum_le_sum fun x _ => Real.rpow_le_rpow (norm_nonneg _) (hpath x) (by linarith)
    _ ≤ ∑ x, (n : ℝ)^(j-1) * ∑ i : Fin n, ‖diff v (b x i)‖^j := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
          (s := Finset.univ) (f := fun i : Fin n => ‖diff v (b x i)‖) hj
          (fun _ _ => norm_nonneg _))
    _ = (n : ℝ)^(j-1) * ∑ i : Fin n, ∑ x, ‖diff v (b x i)‖^j := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (n : ℝ)^(j-1) * (∑ i : Fin n, ∑ e : Bond R, ‖diff v e‖^j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hs i) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ← Real.rpow_add_one hnpos.ne', sub_add_cancel, hn]

/-- The exponential second moment of graph distance is uniform in the torus side. -/
theorem exp_second_moment {rate : ℝ} (hrate : 0 < rate) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℕ, ∀ [NeZero R], ∀ x : Site R R,
      ∑ y, (siteDist x y : ℝ)^2 * Real.exp (-rate * siteDist x y) ≤ D := by
  let φ (n : ℕ) := (n : ℝ)^2 * Real.exp (-rate * n)
  have hφ (n : ℕ) : 0 ≤ φ n := by dsimp [φ]; positivity
  have hs : Summable (fun n : ℕ => ((n : ℝ)+1) * φ n) := by
    have hs2 := Real.summable_pow_mul_exp_neg_nat_mul 2 hrate
    have hs3 := Real.summable_pow_mul_exp_neg_nat_mul 3 hrate
    convert hs3.add hs2 using 1
    ext n
    dsimp [φ]
    ring
  let D := 1 + 4 * ∑' n : ℕ, ((n : ℝ)+1) * φ n
  have hn : 0 ≤ ∑' n : ℕ, ((n : ℝ)+1) * φ n :=
    tsum_nonneg fun n => mul_nonneg (by positivity) (hφ n)
  refine ⟨D, by dsimp [D]; linarith, ?_⟩
  intro S inst x
  have h := (TorusShellSum.proof S S x φ hφ hs).2
  rw [tsum_fintype] at h
  exact h.trans (by dsimp [D]; linarith)

end
end SigmaModel.Replace.Compare
