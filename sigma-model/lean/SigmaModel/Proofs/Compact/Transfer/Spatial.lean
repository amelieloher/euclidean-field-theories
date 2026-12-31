module

public import SigmaModel.Defs.Compact.Energy
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import SigmaModel.Proofs.Cluster.Chains.Distance
public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Obs.Classes.SquareTorus

/-! Weighted path estimates for P2:L1120–1129 and L1471–1475. -/

public section

namespace SigmaModel.CompactTransfer

open Compact Bg Bg.PathGeometry

theorem ball_iff {R : ℕ} [NeZero R] (x y : Site R R) (r : ℕ) :
    y ∈ ball x r ↔ siteMaxDist x y ≤ r := by
  constructor
  · intro hy
    unfold ball square at hy
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_product, Finset.mem_range] at hij
    unfold siteMaxDist
    apply max_le_iff.mpr
    constructor
    · apply (ScreenChains.natAbs_le_of_cast _ ((r : ℤ) - i) ?_).trans
      · omega
      · push_cast
        change (r : ZMod R) - i = x.1 - (x.1 - r + i)
        abel
    · apply (ScreenChains.natAbs_le_of_cast _ ((r : ℤ) - j) ?_).trans
      · omega
      · push_cast
        change (r : ZMod R) - j = x.2 - (x.2 - r + j)
        abel
  · intro hy
    unfold siteMaxDist at hy
    rw [max_le_iff] at hy
    let i := ((r : ℤ) - (x.1 - y.1).valMinAbs).toNat
    let j := ((r : ℤ) - (x.2 - y.2).valMinAbs).toNat
    have hi : (i : ℤ) = (r : ℤ) - (x.1 - y.1).valMinAbs := by dsimp [i]; omega
    have hj : (j : ℤ) = (r : ℤ) - (x.2 - y.2).valMinAbs := by dsimp [j]; omega
    unfold ball square
    refine Finset.mem_image.mpr ⟨(i,j), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · have hi' := congrArg (fun a : ℤ => (a : ZMod R)) hi
      have hj' := congrArg (fun a : ℤ => (a : ZMod R)) hj
      push_cast at hi' hj'
      apply Prod.ext
      · change x.1 - ↑r + ↑i = y.1
        rw [hi']; abel
      · change x.2 - ↑r + ↑j = y.2
        rw [hj']; abel

theorem maxDist_le_dist {R : ℕ} (x y : Site R R) :
    siteMaxDist x y ≤ siteDist x y := by
  unfold siteMaxDist siteDist
  omega

theorem dist_le_twice_max {R : ℕ} (x y : Site R R) :
    siteDist x y ≤ 2 * siteMaxDist x y := by
  unfold siteMaxDist siteDist
  omega

theorem pathBond_distance {R : ℕ} (x y : Site R R)
    (j : Fin (coordinatePath (centeredSite (y - x))).length) :
    bondDistance x (pathBond x y j) ≤ siteDist x y := by
  have h := bond_vertices x y j
  dsimp only at h
  have hj := dist_vertex x y (Nat.le_of_lt j.isLt)
  have hk := path_length x y
  unfold bondDistance Bond.tip
  split at h
  · rw [h.1, hj]
    omega
  · rw [h.2, hj]
    omega

theorem pathChord_bound {R n : ℕ} [NeZero R] (V : Config (Site R R) n)
    (x y : Site R R) {u : ℝ}
    (h : ∀ e : Bond R, bondDistance x e ≤ siteDist x y → chord V e ≤ u) :
    ‖(V y : Amb n) - V x‖ ≤ (siteDist x y : ℝ) * u := by
  have hh := ((TorusPaths.proof R R x y).2.2.2.2.2.2.2.2.2 (Amb n)
    (fun z => (V z : Amb n))).2.1
  refine hh.trans ?_
  calc
    _ ≤ ∑ _j : Fin (coordinatePath (centeredSite (y - x))).length, u := by
      apply Finset.sum_le_sum
      intro j _
      have h' := h _ (pathBond_distance x y j)
      simp only [pathIncrement]
      split <;> simpa only [norm_neg, chord, Bond.tip, norm_sub_rev] using h'
    _ = _ := by simp [path_length]

theorem site_exp_mass {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ y, Real.exp (-c * siteDist x y) ≤ B := by
  refine ⟨DriftHighPrediction.latticeExpSum (c / 2),
    DriftHighPrediction.latticeExpSum_pos (by positivity), ?_⟩
  intro R _ x
  have h := (Tools.sum_exp_graphDist_tail hc (SquareTorus.squarePeriods R) x 0).2
  simpa only [tsum_fintype, SquareTorus.graphDist_eq, Nat.cast_nonneg, ite_true,
    mul_zero, Real.exp_zero, mul_one] using h

theorem bond_exp_mass {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ e : Bond R, Real.exp (-c * bondDistance x e) ≤ B := by
  obtain ⟨B,hB,h⟩ := site_exp_mass hc
  refine ⟨2 * Real.exp c * B, by positivity, fun R _ x => ?_⟩
  calc
    _ ≤ ∑ e : Bond R, Real.exp c * Real.exp (-c * siteDist x e.1) := by
      apply Finset.sum_le_sum
      intro e _
      rw [← Real.exp_add, Real.exp_le_exp]
      have ht := dist_triangle x e.tip e.1
      rw [dist_comm e.tip e.1] at ht
      have hs := dist_step_le e
      change siteDist e.1 e.tip ≤ 1 at hs
      have hd : siteDist x e.1 ≤ bondDistance x e + 1 := by
        unfold bondDistance
        omega
      have hd' : (siteDist x e.1 : ℝ) ≤ bondDistance x e + 1 := by exact_mod_cast hd
      nlinarith
    _ = 2 * Real.exp c * ∑ y : Site R R, Real.exp (-c * siteDist x y) := by
      rw [Fintype.sum_prod_type]
      simp [Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (h R x) (by positivity)

theorem path_row_bound {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (R n : ℕ) [NeZero R] (V : Config (Site R R) n)
      (x : Site R R),
      ∑ y, Real.exp (-c * siteDist x y) * ‖(V y : Amb n) - V x‖ ≤
        A * ∑ e : Bond R, Real.exp (-(c / 2) * bondDistance x e) * chord V e := by
  obtain ⟨B,hB,hMass⟩ := site_exp_mass (show 0 < c / 4 by positivity)
  refine ⟨(4 / c) * B, by positivity, ?_⟩
  intro R n _ V x
  let J (y : Site R R) (e : Bond R) :=
    if bondDistance x e ≤ siteDist x y then chord V e else 0
  have hJ (y : Site R R) (e : Bond R) : 0 ≤ J y e := by
    unfold J
    split <;> simp [chord, norm_nonneg]
  have hpath (y : Site R R) :
      ‖(V y : Amb n) - V x‖ ≤ siteDist x y * ∑ e, J y e := by
    apply pathChord_bound
    intro e he
    simpa [J, he] using Finset.single_le_sum (fun f _ => hJ y f) (Finset.mem_univ e)
  calc
    _ ≤ ∑ y, Real.exp (-c * siteDist x y) * (siteDist x y * ∑ e, J y e) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpath y) (by positivity)
    _ = ∑ e : Bond R, ∑ y : Site R R,
        (Real.exp (-c * siteDist x y) * siteDist x y) * J y e := by
      simp only [← mul_assoc, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ e : Bond R, ∑ y : Site R R, ((4 / c) *
        Real.exp (-(c / 4) * siteDist x y)) *
        (Real.exp (-(c / 2) * bondDistance x e) * chord V e) := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro y _
      unfold J
      split
      · rename_i he
        let d : ℝ := siteDist x y
        let l : ℝ := bondDistance x e
        have hdl : l ≤ d := by dsimp [l, d]; exact_mod_cast he
        have hd : d ≤ (4 / c) * Real.exp (c / 4 * d) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          linarith [Real.add_one_le_exp (c / 4 * d)]
        have hE : Real.exp (-(c / 2) * d) ≤ Real.exp (-(c / 2) * l) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc
          _ ≤ (Real.exp (-c * d) * ((4 / c) * Real.exp (c / 4 * d))) * chord V e :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
              (norm_nonneg _)
          _ = ((4 / c) * Real.exp (-(c / 4) * d)) *
              (Real.exp (-(c / 2) * d) * chord V e) := by
            rw [show -c * d = -(c / 4) * d + -(c / 2) * d - c / 4 * d by ring,
              sub_eq_add_neg, Real.exp_add, Real.exp_add]
            rw [Real.exp_neg]
            field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hE (norm_nonneg _)) (by positivity)
      · simp only [mul_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (norm_nonneg _))
    _ = ∑ e : Bond R, ((4 / c) * ∑ y : Site R R,
        Real.exp (-(c / 4) * siteDist x y)) *
        (Real.exp (-(c / 2) * bondDistance x e) * chord V e) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hMass R x) (show 0 ≤ 4 / c by positivity))
      exact Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (norm_nonneg _)

end SigmaModel.CompactTransfer



