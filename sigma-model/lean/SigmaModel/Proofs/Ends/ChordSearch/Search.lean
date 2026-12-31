module

public import SigmaModel.Statements.Ends.Search
import SigmaModel.Proofs.Compact.PassExtension.Geometry

/-!
# `CompactMaxChordSearch` (P2:L1671)

From a bond of chord `u ≥ δ` one passes to a bond of chord exceeding `2u` inside the square of
radius `50 u^(-5/4)` until there is none. The chord at least doubles at each step, so the radii
are bounded by a geometric series of ratio `2^(-5/4) ≤ 1/2`, and the total travel is at most
`100 δ^(-5/4)`. Travel is measured in the periodic maximum distance, so wrapped squares and
small periods need no separate treatment.
-/

public section

open SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

namespace CompactMaxChordSearch

/-- Doubling a chord at least halves its search radius. -/
theorem rpow_radius_le_half {u v : ℝ} (hu : 0 < u) (huv : 2 * u ≤ v) :
    v ^ (-5/4 : ℝ) ≤ u ^ (-5/4 : ℝ) / 2 := by
  have h2 : (2 : ℝ) ^ (-5/4 : ℝ) ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two
      (show (-5/4 : ℝ) ≤ -1 by norm_num)).trans_eq ?_
    rw [Real.rpow_neg_one, one_div]
  calc v ^ (-5/4 : ℝ) ≤ (2 * u) ^ (-5/4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) huv (by norm_num)
    _ = 2 ^ (-5/4 : ℝ) * u ^ (-5/4 : ℝ) := Real.mul_rpow zero_le_two hu.le
    _ ≤ 1 / 2 * u ^ (-5/4 : ℝ) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hu.le _)
    _ = u ^ (-5/4 : ℝ) / 2 := by ring

/-- The doubled-chord search from a bond of positive chord, with its travel. -/
theorem search {R : ℕ} [NeZero R] (q : Config (Site R R) 3) (f : Bond R) (y : Site R R)
    (hf : f.1 = y ∨ f.tip = y) (hpos : 0 < chord q f) :
    ∃ (z : Site R R) (g : Bond R),
      (siteMaxDist y z : ℝ) ≤ 100 * chord q f ^ (-5/4 : ℝ) ∧
      (g.1 = z ∨ g.tip = z) ∧ chord q f ≤ chord q g ∧
      ∀ h ∈ insideBonds (ball z (radius (50 * chord q g ^ (-5/4 : ℝ)))),
        chord q h ≤ 2 * chord q g := by
  induction hn : (Finset.univ.filter fun g => chord q f < chord q g).card
    using Nat.strong_induction_on generalizing f y with
  | _ n ih =>
    have hr : 0 ≤ chord q f ^ (-5/4 : ℝ) := Real.rpow_nonneg hpos.le _
    by_cases hdone : ∀ h ∈ insideBonds (ball y (radius (50 * chord q f ^ (-5/4 : ℝ)))),
        chord q h ≤ 2 * chord q f
    · refine ⟨y, f, ?_, hf, le_rfl, hdone⟩
      rw [ScreenChains.maxDist_self, Nat.cast_zero]
      positivity
    push Not at hdone
    obtain ⟨g, hg, hbig⟩ := hdone
    have hfg : chord q f < chord q g := by linarith
    have hless : (Finset.univ.filter fun h => chord q g < chord q h).card < n := by
      rw [← hn]
      refine Finset.card_lt_card ⟨fun h hh => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        exact hfg.trans hh
      · have h := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hfg⟩)
        exact lt_irrefl _ (Finset.mem_filter.mp h).2
    obtain ⟨z, k, htravel, hk, hgk, hgood⟩ :=
      ih _ hless g g.1 (Or.inl rfl) (hpos.trans hfg) rfl
    refine ⟨z, k, ?_, hk, hfg.le.trans hgk, hgood⟩
    have hstep : (siteMaxDist y g.1 : ℝ) ≤ 50 * chord q f ^ (-5/4 : ℝ) := by
      have hmem : g.1 ∈ ball y (radius (50 * chord q f ^ (-5/4 : ℝ))) :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hg).1).1
      rw [CompactPass.mem_ball_iff] at hmem
      exact (Nat.cast_le.mpr hmem).trans (Nat.floor_le (by positivity))
    have htri : (siteMaxDist y z : ℝ) ≤ siteMaxDist y g.1 + siteMaxDist g.1 z := by
      exact_mod_cast ScreenChains.maxDist_triangle y g.1 z
    have hhalf := rpow_radius_le_half hpos hbig.le
    linarith

end CompactMaxChordSearch

/-- P2:L1671. The doubled-chord search, with `C = 100`. -/
theorem CompactMaxChordSearch.proof : CompactMaxChordSearch.Stmt := by
  refine ⟨100, by norm_num, fun δ hδ _ R _ _ q e x hex hchord => ?_⟩
  obtain ⟨y, f, htravel, hf, hef, hgood⟩ :=
    CompactMaxChordSearch.search q e x hex (hδ.trans_le hchord)
  refine ⟨y, ?_, f, hf, hef, hgood⟩
  rw [CompactPass.mem_ball_iff]
  have hmono : chord q e ^ (-5/4 : ℝ) ≤ δ ^ (-5/4 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hδ hchord (by norm_num)
  have h : (siteMaxDist x y : ℝ) ≤ ⌈100 * δ ^ (-5/4 : ℝ)⌉₊ :=
    htravel.trans ((mul_le_mul_of_nonneg_left hmono (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

end SigmaModel
