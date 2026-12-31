module

public import SigmaModel.Statements.Tilt.GrowthAssembly
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
public import SigmaModel.Proofs.Compact.Minimum.Geometry

/-!
# The weights of the local cost, for TiltGrowthMeans, P2:L5465–5478

The weight `(1 + dist)^-5` on a torus is summable uniformly in the side, it is preserved under
convolution and under the passage from a fine grid to its blocks, and it dominates exponential
weights. All constants are independent of the side, and the block constant is independent of the
block length.
-/

public section

noncomputable section

namespace SigmaModel.TiltGrowthMeans

open Compact Finset

variable {R n : ℕ}

/-- The weight of the local cost. -/
@[expose] def wt (x z : Site R R) : ℝ := ((1 + (siteDist x z : ℝ))^5)⁻¹

theorem wt_pos (x z : Site R R) : 0 < wt x z := by unfold wt; positivity

theorem wt_nonneg (x z : Site R R) : 0 ≤ wt x z := (wt_pos x z).le

theorem wt_comm (x z : Site R R) : wt x z = wt z x := by
  unfold wt
  rw [Bg.PathGeometry.dist_comm]

theorem edgeCost_eq [NeZero R] (v : Config (Site R R) n) (y : Site R R) :
    Tilt.edgeCost v y = ∑ z, wt y z * Grad.edgeVariation (Bg.ambientConfig v) z ^ 2 := by
  unfold Tilt.edgeCost wt
  refine sum_congr rfl fun z _ => ?_
  rw [Real.rpow_neg (by positivity),
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rfl

/-- The uniform mass of the weight. -/
@[expose] def S0 : ℝ := (∑' k, Tilt.GrowthAsm.w1 k)^2

theorem S0_nonneg : 0 ≤ S0 := sq_nonneg _

theorem sum_wt_le [NeZero R] (x : Site R R) : ∑ z, wt x z ≤ S0 := by
  calc ∑ z, wt x z ≤ ∑ z, Tilt.GrowthAsm.lat (x - z) := by
        refine sum_le_sum fun z _ => le_trans ?_ (Tilt.GrowthAsm.pow_le_lat (x - z) _ rfl)
        unfold wt
        refine inv_anti₀ (by positivity) ?_
        refine pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)
    _ = ∑ z : Site R R, Tilt.GrowthAsm.lat z := Tilt.GrowthAsm.sum_shift x _
    _ ≤ S0 := Tilt.GrowthAsm.sum_lat R

private theorem wt_far (x y z : Site R R) (h : siteDist y z ≤ siteDist x y) :
    wt x y ≤ 32 * wt x z := by
  have h1 : (siteDist x z : ℝ) ≤ siteDist x y + siteDist y z := by
    exact_mod_cast Bg.PathGeometry.dist_triangle x y z
  have h2 : (siteDist y z : ℝ) ≤ siteDist x y := by exact_mod_cast h
  have h3 : (1 + (siteDist x z : ℝ)) ≤ 2 * (1 + (siteDist x y : ℝ)) := by
    linarith [(Nat.cast_nonneg (siteDist x y) : (0 : ℝ) ≤ _)]
  have h4 := pow_le_pow_left₀ (by positivity) h3 5
  unfold wt
  rw [mul_pow] at h4
  have h5 : (0 : ℝ) < (1 + (siteDist x z : ℝ))^5 := by positivity
  have h6 : (0 : ℝ) < (1 + (siteDist x y : ℝ))^5 := by positivity
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ h6 h5]
  norm_num at h4 ⊢
  linarith

/-- Convolution of two weights. -/
theorem sum_wt_wt_le [NeZero R] (y z : Site R R) :
    ∑ u, wt y u * wt u z ≤ 64 * S0 * wt y z := by
  have h (u : Site R R) : wt y u * wt u z ≤ 32 * wt y z * (wt y u + wt z u) := by
    have htri := Bg.PathGeometry.dist_triangle y u z
    have c1 : siteDist z u = siteDist u z := Bg.PathGeometry.dist_comm _ _
    have c3 : siteDist u y = siteDist y u := Bg.PathGeometry.dist_comm _ _
    have c2 : wt u z = wt z u := wt_comm _ _
    rcases le_total (siteDist u z) (siteDist y u) with h1 | h1
    · -- the far half is `y u`
      have h2 : wt y u ≤ 32 * wt y z := wt_far y u z h1
      calc wt y u * wt u z ≤ (32 * wt y z) * wt z u := by
            rw [c2]
            exact mul_le_mul_of_nonneg_right h2 (wt_nonneg _ _)
        _ ≤ 32 * wt y z * (wt y u + wt z u) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (wt_nonneg _ _))
              (mul_nonneg (by norm_num) (wt_nonneg _ _))
    · have h2 : wt z u ≤ 32 * wt z y := by
        refine wt_far z u y ?_
        rw [c3, c1]
        exact h1
      calc wt y u * wt u z ≤ wt y u * (32 * wt y z) := by
            rw [c2, wt_comm y z]
            exact mul_le_mul_of_nonneg_left h2 (wt_nonneg _ _)
        _ = 32 * wt y z * wt y u := by ring
        _ ≤ 32 * wt y z * (wt y u + wt z u) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (wt_nonneg _ _))
              (mul_nonneg (by norm_num) (wt_nonneg _ _))
  refine (sum_le_sum fun u _ => h u).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have h1 := sum_wt_le y
  have h2 := sum_wt_le z
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (wt_nonneg y z))
  linarith

theorem wt_neighbour (x w w' : Site R R) (h : siteDist w w' = 1) : wt x w ≤ 32 * wt x w' := by
  have h1 : (siteDist x w' : ℝ) ≤ siteDist x w + 1 := by
    have := Bg.PathGeometry.dist_triangle x w w'
    rw [h] at this
    exact_mod_cast this
  have h3 : (1 + (siteDist x w' : ℝ)) ≤ 2 * (1 + (siteDist x w : ℝ)) := by
    linarith [(Nat.cast_nonneg (siteDist x w) : (0 : ℝ) ≤ _)]
  have h4 := pow_le_pow_left₀ (by positivity) h3 5
  unfold wt
  rw [mul_pow] at h4
  have h5 : (0 : ℝ) < (1 + (siteDist x w' : ℝ))^5 := by positivity
  have h6 : (0 : ℝ) < (1 + (siteDist x w : ℝ))^5 := by positivity
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ h6 h5]
  norm_num at h4 ⊢
  linarith

/-- The constant of the passage to blocks; it does not depend on the block length. -/
@[expose] def C4 : ℝ := 18 + S0 * 12^5

theorem C4_pos : 0 < C4 := by
  have := S0_nonneg
  unfold C4; positivity

/-- The weights of the sites of one block, P2:L5474–5475. -/
theorem sum_block_wt_le (g : Grid) (hg : g.Legal) (x : g.X) (Y : g.Y) :
    ∑ u ∈ g.block Y, wt x u ≤ C4 * wt (g.index x) Y := by
  set r := siteDist (g.index x) Y with hr
  have hS := S0_nonneg
  have hw : wt (g.index x) Y = ((1 + (r : ℝ))^5)⁻¹ := rfl
  have hden : (0 : ℝ) < (1 + (r : ℝ))^5 := by positivity
  rw [hw]
  rcases lt_or_ge r 12 with h12 | h12
  · have h1 : ∑ u ∈ g.block Y, wt x u ≤ S0 :=
      (sum_le_univ_sum_of_nonneg fun u => wt_nonneg x u).trans (sum_wt_le x)
    refine h1.trans ?_
    have h2 : (1 + (r : ℝ))^5 ≤ 12^5 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 5
      have : r + 1 ≤ 12 := h12
      rw [add_comm]
      exact_mod_cast this
    rw [← div_eq_mul_inv, le_div_iff₀ hden]
    refine (mul_le_mul_of_nonneg_left h2 hS).trans ?_
    unfold C4
    linarith
  · have hL2 : 2 ≤ g.L := hg.2.1
    have hL : (2 : ℝ) ≤ g.L := by exact_mod_cast hL2
    have hrr : (12 : ℝ) ≤ r := by exact_mod_cast h12
    have hcard : ((g.block Y).card : ℝ) ≤ ((g.L : ℝ) + 1)^2 := by
      exact_mod_cast CompactMinimumTools.block_card_le g
        (CompactMinimumComparison.partition_index g hg) Y
    have hpt : ∀ u ∈ g.block Y, wt x u ≤ (((g.L : ℝ) * r / 2)^5)⁻¹ := by
      intro u hu
      have hu' : g.index u = Y := (mem_filter.mp hu).2
      have h1 := CompactMinimumComparison.coarse_dist_le_fine g hg x u
      rw [hu', ← hr] at h1
      have h2 : (g.L : ℝ) * r ≤ siteDist x u + 4 * ((g.L : ℝ) + 1) := by exact_mod_cast h1
      have h3 : (g.L : ℝ) * r / 2 ≤ 1 + (siteDist x u : ℝ) := by
        have h4 : (g.L : ℝ) * 12 ≤ (g.L : ℝ) * r :=
          mul_le_mul_of_nonneg_left hrr (Nat.cast_nonneg _)
        linarith
      unfold wt
      refine inv_anti₀ (by positivity) ?_
      exact pow_le_pow_left₀ (by positivity) h3 5
    refine (sum_le_sum hpt).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
    have hL0 : (0 : ℝ) < g.L := by linarith
    have hr0 : (0 : ℝ) < r := by linarith
    have h1 : ((g.L : ℝ) + 1)^2 ≤ 9/4 * (g.L : ℝ)^2 := by nlinarith
    have h2 : (1 + (r : ℝ))^5 ≤ 2 * (r : ℝ)^5 := by
      have h3 : 1 + (r : ℝ) ≤ 13/12 * r := by linarith
      have h4 := pow_le_pow_left₀ (by positivity) h3 5
      rw [mul_pow] at h4
      refine h4.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    have h5 : (8 : ℝ) ≤ (g.L : ℝ)^3 := by
      have := pow_le_pow_left₀ (by norm_num) hL 3
      norm_num at this
      exact this
    have h6 : ((g.L : ℝ) + 1)^2 * (((g.L : ℝ) * r / 2)^5)⁻¹ ≤ 9 * ((r : ℝ)^5)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have h7 : 9 * ((g.L : ℝ) * r / 2)^5 = 9/32 * (g.L : ℝ)^3 * (g.L : ℝ)^2 * (r : ℝ)^5 := by
        ring
      rw [h7]
      refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith
    refine h6.trans ?_
    have h8 : 9 * ((r : ℝ)^5)⁻¹ ≤ 18 * ((1 + (r : ℝ))^5)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hden]
      linarith
    refine h8.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    unfold C4
    exact le_add_of_nonneg_right (by positivity)

/-- A block function summed with the weights of the fine sites. -/
theorem sum_wt_index_le (g : Grid) (hg : g.Legal) (x : g.X) (f : g.Y → ℝ) (hf : ∀ Y, 0 ≤ f Y) :
    ∑ u, wt x u * f (g.index u) ≤ C4 * ∑ Y, wt (g.index x) Y * f Y := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := g.index)
    (fun _ _ => mem_univ _), mul_sum]
  refine sum_le_sum fun Y _ => ?_
  have h : ∑ u ∈ univ.filter (fun u => g.index u = Y), wt x u * f (g.index u) =
      (∑ u ∈ g.block Y, wt x u) * f Y := by
    rw [sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [(mem_filter.mp hu).2]
  rw [h, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sum_block_wt_le g hg x Y) (hf Y)

/-- The local cost of the blocks summed over the fine sites is controlled by the coarse local
cost, P2:L5474–5478. -/
theorem sum_wt_edgeCost_le (g : Grid) (hg : g.Legal) (x : g.X) (V : Config g.Y n) :
    ∑ u, wt x u * Tilt.edgeCost V (g.index u) ≤
      C4 * (64 * S0) * Tilt.edgeCost V (g.index x) := by
  have hnn (y : g.Y) : 0 ≤ Tilt.edgeCost V y := Tilt.GrowthAsm.edgeCost_nonneg V y
  refine (sum_wt_index_le g hg x _ hnn).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C4_pos.le
  simp only [edgeCost_eq]
  calc ∑ Y, wt (g.index x) Y *
        ∑ Z, wt Y Z * Grad.edgeVariation (Bg.ambientConfig V) Z ^ 2
      = ∑ Z, (∑ Y, wt (g.index x) Y * wt Y Z) *
          Grad.edgeVariation (Bg.ambientConfig V) Z ^ 2 := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        simp only [mul_assoc]
    _ ≤ ∑ Z, (64 * S0 * wt (g.index x) Z) * Grad.edgeVariation (Bg.ambientConfig V) Z ^ 2 :=
        sum_le_sum fun Z _ => mul_le_mul_of_nonneg_right (sum_wt_wt_le _ _) (sq_nonneg _)
    _ = 64 * S0 * ∑ Z, wt (g.index x) Z * Grad.edgeVariation (Bg.ambientConfig V) Z ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun Z _ => by ring

/-- An exponential weight is dominated by the power weight. -/
theorem exists_exp_le_wt {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℕ) (x z : Site R R),
      Real.exp (-α * siteDist x z) ≤ K * wt x z := by
  set M : ℝ := max 1 (5/α) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  refine ⟨M^5, by positivity, fun R x z => ?_⟩
  set t : ℝ := (siteDist x z : ℝ) with ht
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have h1 : 1 + t ≤ M * (1 + α * t / 5) := by
    have h2 : 5/α ≤ M := le_max_right _ _
    have h3 : 5 ≤ M * α := (div_le_iff₀ hα).mp h2
    have h4 : 5 * t ≤ M * α * t := mul_le_mul_of_nonneg_right h3 ht0
    linarith
  have h5 : 1 + α * t / 5 ≤ Real.exp (α * t / 5) := by
    linarith [Real.add_one_le_exp (α * t / 5)]
  have h6 := pow_le_pow_left₀ (by positivity) (h1.trans (mul_le_mul_of_nonneg_left h5 hM0.le)) 5
  rw [mul_pow, ← Real.exp_nat_mul] at h6
  have h7 : ((5 : ℕ) : ℝ) * (α * t / 5) = α * t := by push_cast; ring
  rw [h7] at h6
  unfold wt
  rw [← ht, ← div_eq_mul_inv, le_div_iff₀ (by positivity), neg_mul, Real.exp_neg]
  rw [inv_mul_le_iff₀ (Real.exp_pos _), mul_comm (Real.exp _)]
  exact h6

/-- The square of an edge average is at most the local cost, P2:L5493–5496. -/
theorem exists_edgeAverage_sq_le {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R n : ℕ) [NeZero R] (V : Config (Site R R) n) (y : Site R R),
      Grad.edgeAverage α (Bg.ambientConfig V) y ^ 2 ≤ K * Tilt.edgeCost V y := by
  obtain ⟨S, hS1, hS⟩ := CompactLocalCentres.exp_siteDist_sum hα
  obtain ⟨K, hK, h⟩ := exists_exp_le_wt hα
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  refine ⟨S * K, mul_pos hS0 hK, fun R n _ V y => ?_⟩
  set ρ := fun z => Grad.edgeVariation (Bg.ambientConfig V) z with hρ
  have h1 : (∑ z, Real.exp (-α * siteDist y z) * ρ z)^2 ≤
      (∑ z, Real.exp (-α * siteDist y z)) * ∑ z, Real.exp (-α * siteDist y z) * ρ z^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun z _ => Real.exp_nonneg _)
      (fun z _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) fun z _ => le_of_eq ?_
    ring
  have h2 : ∑ z, Real.exp (-α * siteDist y z) * ρ z^2 ≤ K * Tilt.edgeCost V y := by
    rw [edgeCost_eq, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h R y z) (sq_nonneg _)
  rw [mul_assoc]
  exact h1.trans (mul_le_mul (hS R y) h2
    (sum_nonneg fun z _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) hS0.le)

end SigmaModel.TiltGrowthMeans
