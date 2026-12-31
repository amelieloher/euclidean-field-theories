module

public import SigmaModel.Statements.Compact.Kernels
import SigmaModel.Proofs.Obs.Classes.SquareTorus
import SigmaModel.Proofs.Tools.TorusDist.Sums
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Loc.Score.GoodGeometry
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Uniform graph sums and square geometry used in CompactQuarticJets
(P2:L1023–1027). -/

public section

namespace SigmaModel.CompactQuartic

open Compact
open Bg.PathGeometry

noncomputable section

variable {R n : ℕ} [NeZero R]

omit [NeZero R] in
theorem diameter_le {m : ℕ} (I : Fin m → Site R R) {d : ℕ}
    (h : ∀ j k, siteDist (I j) (I k) ≤ d) : diameter I ≤ d := by
  unfold diameter
  cases m with
  | zero => simp
  | succ m => exact ciSup_le fun j => ciSup_le fun k => h j k

omit [NeZero R] in
theorem dist_le_diameter {m : ℕ} (I : Fin m → Site R R) (j k : Fin m) :
    siteDist (I j) (I k) ≤ diameter I := by
  unfold diameter
  exact (le_ciSup (Finite.bddAbove_range (fun k => siteDist (I j) (I k))) k).trans
    (le_ciSup (Finite.bddAbove_range (fun j => ⨆ k, siteDist (I j) (I k))) j)

omit [NeZero R] in
theorem diameter_pair {m : ℕ} (I : Fin m → Site R R) (x y : Site R R)
    (h : ∀ i, I i = x ∨ I i = y) : diameter I ≤ siteDist x y := by
  apply diameter_le
  intro j k
  rcases h j with hj | hj <;> rcases h k with hk | hk <;> simp only [hj, hk]
  · rw [(Bg.PathGeometry.dist_zero_iff x x).mpr rfl]
    exact Nat.zero_le _
  · exact Nat.le_refl _
  · rw [Bg.PathGeometry.dist_comm y x]
  · rw [(Bg.PathGeometry.dist_zero_iff y y).mpr rfl]
    exact Nat.zero_le _

theorem exp_mass {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ) [NeZero R] (o : Site R R),
      ∑ y, Real.exp (-a * siteDist o y) ≤ M := by
  refine ⟨DriftHighPrediction.latticeExpSum (a / 2),
    DriftHighPrediction.latticeExpSum_pos (by positivity), ?_⟩
  intro R _ o
  have h := (Tools.sum_exp_graphDist_tail ha (SquareTorus.squarePeriods R) o 0).2
  simpa only [tsum_fintype, Nat.cast_nonneg, ite_true, mul_zero, neg_zero, Real.exp_zero,
    mul_one, SquareTorus.graphDist_eq] using h

theorem pair_sum_bound (f : Site R R → Site R R → ℝ) (o : Site R R)
    {a B M : ℝ} (hB : 0 ≤ B) (hM : ∑ y, Real.exp (-a * siteDist o y) ≤ M)
    (h : ∀ x y, |f x y| ≤ B * Real.exp (-a * siteDist x y))
    (hz : ∀ x y, x ≠ o → y ≠ o → f x y = 0) :
    |∑ x, ∑ y, f x y| ≤ 2 * B * M := by
  calc
    _ ≤ ∑ x, ∑ y, |f x y| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, ∑ y, ((if x = o then B * Real.exp (-a * siteDist x y) else 0) +
        (if y = o then B * Real.exp (-a * siteDist x y) else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases hx : x = o <;> by_cases hy : y = o
      · simpa only [ite_eq_left hx, ite_eq_left hy] using
          (h x y).trans (le_add_of_nonneg_right
            (mul_nonneg hB (Real.exp_nonneg (-a * siteDist x y))))
      · simpa [hx, hy] using h x y
      · simpa [hx, hy] using h x y
      · simp [hx, hy, hz x y hx hy]
    _ = 2 * B * ∑ y, Real.exp (-a * siteDist o y) := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_comm (f := fun x y => if x = o then
        B * Real.exp (-a * siteDist x y) else 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
      have hdist (x : Site R R) : siteDist x o = siteDist o x := Bg.PathGeometry.dist_comm _ _
      simp_rw [hdist]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (by positivity)

omit [NeZero R] in
theorem chord_distance (q : Config (Site R R) n) {u : ℝ}
    (h : ∀ e : Bond R, chord q e ≤ u) (x y : Site R R) :
    ‖(q y : Amb n) - q x‖ ≤ siteDist x y * u := by
  simpa only [SquareTorus.graphDist_eq] using LocScore.chord_of_shortBonds
    (SquareTorus.squarePeriods R) q (o := x) (x := x) (y := y)
    (r := siteDist x x + siteDist x y) (fun e _ => by
      simpa [Periods.diff, SquareTorus.tip_eq, chord, norm_sub_rev] using h e)
    (by simp [SquareTorus.graphDist_eq])

omit [NeZero R] in
theorem diameter_cons_ge {m : ℕ} (I : Fin m → Site R R) (x : Site R R) :
    diameter I ≤ diameter (Fin.cons x I) :=
  diameter_le I fun j k => by
    simpa only [Fin.cons_succ] using dist_le_diameter (Fin.cons x I) j.succ k.succ

omit [NeZero R] in
theorem diameter_cons_dist {m : ℕ} (I : Fin m → Site R R) (x o : Site R R)
    (ho : ∃ j, I j = o) : siteDist o x ≤ diameter (Fin.cons x I) := by
  obtain ⟨j, rfl⟩ := ho
  simpa only [Fin.cons_succ, Fin.cons_zero] using
    dist_le_diameter (Fin.cons x I) j.succ 0

theorem weighted_exp_mass {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ (R : ℕ) [NeZero R] (o : Site R R),
      ∑ y, (siteDist o y : ℝ) * Real.exp (-a * siteDist o y) ≤ M := by
  obtain ⟨B, hB, hmass⟩ := exp_mass (show 0 < a / 2 by positivity)
  refine ⟨2 / a * B, by positivity, ?_⟩
  intro R _ o
  calc
    _ ≤ ∑ y, (2 / a) * Real.exp (-(a / 2) * siteDist o y) := by
      apply Finset.sum_le_sum
      intro y _
      let d := (siteDist o y : ℝ)
      have h := Real.pow_div_factorial_le_exp (a / 2 * d) (by positivity) 1
      norm_num at h
      have he : d * Real.exp (-(a / 2) * d) ≤ 2 / a := by
        rw [show -(a / 2) * d = -(a / 2 * d) by ring, Real.exp_neg,
          mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith
      change d * Real.exp (-a * d) ≤ _
      calc
        _ = (d * Real.exp (-(a / 2) * d)) * Real.exp (-(a / 2) * d) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hmass R o) (by positivity)

theorem siteDist_le_side (x y : Site R R) : siteDist x y ≤ R := by
  unfold siteDist
  have h₁ := ZMod.natAbs_valMinAbs_le (x.1 - y.1)
  have h₂ := ZMod.natAbs_valMinAbs_le (x.2 - y.2)
  omega

omit [NeZero R] in
theorem ball_contains_dist (x y : Site R R) (s : ℕ) (hy : siteDist x y ≤ s) :
    y ∈ ball x s := by
  have h₁ : (x.1 - y.1).valMinAbs.natAbs ≤ s := (Nat.le_add_right _ _).trans hy
  have h₂ : (x.2 - y.2).valMinAbs.natAbs ≤ s := (Nat.le_add_left _ _).trans hy
  let k := ((s : ℤ) - (x.1 - y.1).valMinAbs).toNat
  let l := ((s : ℤ) - (x.2 - y.2).valMinAbs).toNat
  have hk : (k : ℤ) = (s : ℤ) - (x.1 - y.1).valMinAbs := Int.toNat_of_nonneg (by omega)
  have hl : (l : ℤ) = (s : ℤ) - (x.2 - y.2).valMinAbs := Int.toNat_of_nonneg (by omega)
  unfold ball square
  refine Finset.mem_image.mpr ⟨(k,l), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · have hkc := congrArg (fun a : ℤ => (a : ZMod R)) hk
    have hlc := congrArg (fun a : ℤ => (a : ZMod R)) hl
    push_cast at hkc hlc
    apply Prod.ext
    · change x.1 - (s : ZMod R) + k = y.1
      rw [hkc]
      abel
    · change x.2 - (s : ZMod R) + l = y.2
      rw [hlc]
      abel

omit [NeZero R] in
theorem ball_dist_le (x y : Site R R) (s : ℕ) (hy : y ∈ ball x s) :
    siteDist x y ≤ 2 * s := by
  unfold ball square at hy
  obtain ⟨⟨k,l⟩, hkl, rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_product, Finset.mem_range] at hkl
  have h := dist_le_of_reduce x
    (x - ((s : ZMod R), (s : ZMod R)) + ((k : ZMod R), (l : ZMod R)))
    ![(k : ℤ) - s, (l : ℤ) - s] (by
      apply Prod.ext <;> simp [Bg.reduceSite] <;> abel)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  change k < 2 * s + 1 ∧ l < 2 * s + 1 at hkl
  exact h.trans (by omega)

theorem chord_lt_of_dist_le_one {τ : ℝ} (q : Config (Site R R) n)
    (hq : q ∈ chart τ) (x y : Site R R) (hd : siteDist x y ≤ 1) :
    ‖(q y : Amb n) - q x‖ < τ := by
  obtain ⟨e, _, he⟩ := Finset.exists_max_image (Finset.univ : Finset (Bond R))
    (chord q) Finset.univ_nonempty
  have h := chord_distance q (fun e' => he e' (Finset.mem_univ _)) x y
  refine h.trans_lt ?_
  have ha : (siteDist x y : ℝ) ≤ 1 := by exact_mod_cast hd
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt (hq e)

omit [NeZero R] in
theorem local_chord_of_dist_le_one {u : ℝ} (q : Config (Site R R) n)
    (o x y : Site R R) (s : ℕ) (hd : siteDist x y ≤ 1)
    (hx : siteDist o x ≤ 2 * s)
    (h : ∀ e : Bond R, bondDistance o e ≤ 2 * s + 1 → chord q e ≤ u)
    (hu : 0 ≤ u) :
    ‖(q y : Amb n) - q x‖ ≤ u := by
  have hh := LocScore.chord_of_shortBonds (SquareTorus.squarePeriods R) q
    (o := o) (x := x) (y := y) (r := 2 * s + 1) (u := u) (fun e he => by
      have he' : bondDistance o e ≤ 2 * s + 1 := by
        exact (min_le_left _ _).trans (by simpa [SquareTorus.graphDist_eq] using he)
      simpa [Periods.diff, SquareTorus.tip_eq, chord, norm_sub_rev] using h e he')
    (by simp only [SquareTorus.graphDist_eq]; omega)
  rw [SquareTorus.graphDist_eq] at hh
  exact hh.trans (mul_le_of_le_one_left hu (by exact_mod_cast hd))

end

end SigmaModel.CompactQuartic
