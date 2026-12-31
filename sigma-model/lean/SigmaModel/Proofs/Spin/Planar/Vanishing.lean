module

public import SigmaModel.Proofs.Spin.Planar.Algebra
import SigmaModel.Proofs.Obs.Fold.LaplaceForm

/-!
# Vanishing at infinity in the planar decomposition

An absolutely summable kernel preserves fields vanishing at infinity. The
nearest-neighbour Laplacian has trivial kernel on these fields (L3789–L3794).
-/

public section

namespace SigmaModel.SpinPlanar

open Filter ObsFold
open scoped Topology

theorem fieldAction_cofinite {X Y : Type} {K : X → Y → ℝ} {v : Y → ℂ}
    (hk : AbsBound K) (hv : Tendsto v cofinite (𝓝 0)) :
    Tendsto (fieldAction K v) cofinite (𝓝 0) := by
  classical
  obtain ⟨N, hN, hrow⟩ := AbsBound.row_data hk
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2 * (N + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hfin : {y | ¬ ‖v y‖ < δ}.Finite :=
    eventually_cofinite.mp (by simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hv) δ hδ)
  let S := hfin.toFinset
  have hsmall (y : Y) (hy : y ∉ S) : ‖v y‖ ≤ δ := by
    have h : y ∉ {y | ¬ ‖v y‖ < δ} := by simpa [S] using hy
    exact (not_not.mp h).le
  have hfinite : Tendsto (fun x => ∑ y ∈ S, (K x y : ℂ) * v y) cofinite (𝓝 0) := by
    have hterm (y : Y) : Tendsto (fun x => (K x y : ℂ) * v y) cofinite (𝓝 0) := by
      have h : Tendsto (fun x => K x y) cofinite (𝓝 0) :=
        (hk.col y).of_norm.tendsto_cofinite_zero
      simpa only [Function.comp_apply, Complex.ofReal_zero, zero_mul] using
        ((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h).mul_const (v y)
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum S (fun y _ => hterm y)
  filter_upwards [(Metric.tendsto_nhds.mp hfinite) (ε / 2) (by positivity)] with x hx
  simp only [dist_zero_right] at hx ⊢
  let tail (y : Y) : ℂ := if y ∈ S then 0 else (K x y : ℂ) * v y
  have ht (y : Y) : ‖tail y‖ ≤ ‖K x y‖ * δ := by
    by_cases hy : y ∈ S
    · simpa [tail, hy] using mul_nonneg (norm_nonneg (K x y)) hδ.le
    · simpa only [tail, ite_eq_right hy, norm_mul, Complex.norm_real] using
        mul_le_mul_of_nonneg_left (hsmall y hy) (norm_nonneg (K x y))
  have hsum := ((hk.row x).mul_right δ).of_nonneg_of_le (fun _ => norm_nonneg _) ht
  have hpart : fieldAction K v x = (∑ y ∈ S, (K x y : ℂ) * v y) + ∑' y, tail y := by
    let a (y : Y) : ℂ := if y ∈ S then (K x y : ℂ) * v y else 0
    have ha : ∀ y ∉ S, a y = 0 := fun y hy => ite_eq_right hy
    have he (y : Y) : (K x y : ℂ) * v y = a y + tail y := by by_cases hy : y ∈ S <;>
      simp [a, tail, hy]
    calc
      fieldAction K v x = (∑' y, (a y + tail y)) := tsum_congr he
      _ = (∑' y, a y) + ∑' y, tail y :=
        (summable_of_ne_finset_zero ha).tsum_add hsum.of_norm
      _ = _ := by
        rw [tsum_eq_sum ha]
        simp [a]
  have htail : ‖∑' y, tail y‖ ≤ N * δ := (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum ht ((hk.row x).mul_right δ)).trans (by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hrow x).2 hδ.le))
  have hδN : N * δ < ε / 2 := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [hε]
  rw [hpart]
  exact (norm_add_le _ _).trans_lt (by linarith only [hx, htail, hδN])

private theorem laplace_apply (v : Lattice → ℂ) (x : Lattice) :
    fieldAction (convKer laplaceForm) v x = 4 * v x - v (x + ![1, 0]) -
      v (x + ![-1, 0]) - v (x + ![0, 1]) - v (x + ![0, -1]) := by
  classical
  rw [fieldAction, ← (Equiv.addLeft x).tsum_eq]
  change (∑' z, (laplaceForm (x + z - x) : ℂ) * v (x + z)) = _
  simp only [add_sub_cancel_left, ObsFold.laplace_coeff, Complex.ofReal_sub,
    apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_ofNat, sub_mul]
  have he (z y : Lattice) (a : ℂ) :
      (if z = y then a else 0) * v (x + z) = if z = y then a * v (x + y) else 0 := by
    split_ifs with h
    · rw [h]
    · exact zero_mul _
  simp only [he, one_mul]
  have hs (y : Lattice) (a : ℂ) : Summable (fun z : Lattice => if z = y then a else 0) :=
    summable_of_ne_finset_zero (s := {y}) (by
      intro z hz
      exact ite_eq_right (by simpa using hz))
  rw [(((hs _ _).sub (hs _ _)).sub (hs _ _)).sub (hs _ _) |>.tsum_sub (hs _ _),
    (((hs _ _).sub (hs _ _)).sub (hs _ _)).tsum_sub (hs _ _),
    ((hs _ _).sub (hs _ _)).tsum_sub (hs _ _), (hs _ _).tsum_sub (hs _ _)]
  simp only [tsum_ite_eq, add_zero]

theorem laplace_vanishing_unique {v w : Lattice → ℂ}
    (hv : Tendsto v cofinite (𝓝 0)) (hw : Tendsto w cofinite (𝓝 0))
    (he : fieldAction (convKer laplaceForm) v = fieldAction (convKer laplaceForm) w) : v = w := by
  classical
  let d (x : Lattice) := v x - w x
  have hd : Tendsto d cofinite (𝓝 0) := by simpa only [sub_self] using hv.sub hw
  have hh (x : Lattice) : 4 * d x =
      d (x + ![1, 0]) + d (x + ![-1, 0]) + d (x + ![0, 1]) + d (x + ![0, -1]) := by
    have hx := congrFun he x
    rw [laplace_apply, laplace_apply] at hx
    simp only [d]
    linear_combination hx
  by_contra hne
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ‖d z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  let S : Set Lattice := {x | ¬ ‖d x‖ < ‖d z‖}
  have hs : S.Finite := eventually_cofinite.mp <| by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hd) ‖d z‖ hpos
  have hzS : z ∈ S := by simp [S]
  obtain ⟨x, hx, hmax⟩ := hs.toFinset.exists_max_image (fun x => ‖d x‖)
    ⟨z, hs.mem_toFinset.mpr hzS⟩
  have hmax' (y : Lattice) (hy : y ∈ S) : ‖d y‖ ≤ ‖d x‖ :=
    hmax y (hs.mem_toFinset.mpr hy)
  have hbound (y : Lattice) : ‖d y‖ ≤ ‖d x‖ := by
    by_cases hy : y ∈ S
    · exact hmax' y hy
    · exact (not_not.mp hy).le.trans (hmax' z hzS)
  have hprop (y : Lattice) (hy : ‖d y‖ = ‖d x‖) : ‖d (y + ![1, 0])‖ = ‖d x‖ := by
    apply le_antisymm (hbound _)
    have ha : 4 * ‖d y‖ ≤ ‖d (y + ![1, 0])‖ + ‖d (y + ![-1, 0])‖ +
        ‖d (y + ![0, 1])‖ + ‖d (y + ![0, -1])‖ := calc
      _ = ‖4 * d y‖ := by rw [norm_mul]; norm_num
      _ ≤ _ := by
        rw [hh]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    linarith only [hy, ha, hbound (y + ![-1, 0]), hbound (y + ![0, 1]), hbound (y + ![0, -1])]
  let a (n : ℕ) : Lattice := x + n • (![1, 0] : Lattice)
  have ham (n : ℕ) : ‖d (a n)‖ = ‖d x‖ := by
    induction n with
    | zero => simp only [a, zero_nsmul, add_zero]
    | succ n ih => simpa only [a, succ_nsmul, ← add_assoc] using hprop (a n) ih
  have hai : Function.Injective a := by
    intro n m h
    have hv := congrFun h 0
    simp [a] at hv
    omega
  have hmem (n : ℕ) : a n ∈ S := by
    change ¬ ‖d (a n)‖ < ‖d z‖
    rw [ham]
    exact not_lt_of_ge (hmax' z hzS)
  exact (Set.infinite_range_of_injective hai) (hs.subset (Set.range_subset_iff.mpr hmem))

end SigmaModel.SpinPlanar
