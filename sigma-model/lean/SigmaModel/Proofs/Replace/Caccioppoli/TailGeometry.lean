module

public import SigmaModel.Proofs.Replace.Caccioppoli.Patch

/-! Exterior geometry for the commutator tail (P2:L1330). -/

public section

namespace SigmaModel.ReplaceCaccioppoli

open Compact Replace Bg.PathGeometry

noncomputable section

variable {R : ℕ} [NeZero R]

namespace Patch

variable (Q : Patch R)

@[expose] def interior : Finset (Site R R) :=
  Finset.univ.filter fun y => (siteMaxDist Q.P.x y : ℝ)+1 ≤ Q.l

@[expose] def support : Finset (Site R R) :=
  Finset.univ.filter fun x => Q.η x ≠ 0

theorem interior_dist {y : Site R R} (hy : y ∈ Q.interior) :
    (siteMaxDist Q.P.x y : ℝ)+1 ≤ Q.l := (Finset.mem_filter.mp hy).2

theorem exterior_dist {y : Site R R} (hy : y ∉ Q.interior) :
    Q.l < (siteMaxDist Q.P.x y : ℝ)+1 := by
  simpa [interior, not_le] using hy

theorem support_dist {x : Site R R} (hx : x ∈ Q.support) :
    (siteMaxDist Q.P.x x : ℝ) < Q.l/4 := Q.η_dist (Finset.mem_filter.mp hx).2

theorem support_card : (Q.support.card : ℝ) ≤ Q.l^2 := by
  have hs : Q.support ⊆ ball Q.P.x (radius (Q.l/4)) :=
    fun x hx => (ball_mem_real (div_nonneg Q.lpos.le (by norm_num))).2 (Q.support_dist hx).le
  have hc := (Finset.card_le_card hs).trans (ball_card_bound Q.P.x (radius (Q.l/4)))
  have hc' : (Q.support.card : ℝ) ≤ (2*(radius (Q.l/4) : ℝ)+1)^2 := by
    exact_mod_cast hc
  have hrad : (radius (Q.l/4) : ℝ) ≤ Q.l/4 := Nat.floor_le (div_nonneg Q.lpos.le (by norm_num))
  refine hc'.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  linarith [Q.hl]

theorem support_subset_interior : Q.support ⊆ Q.interior := by
  intro x hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  linarith [Q.support_dist hx, Q.hl]

theorem η_exterior {y : Site R R} (hy : y ∉ Q.interior) : Q.η y = 0 := by
  by_contra h
  exact hy (Q.support_subset_interior (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem exterior_gap {x y : Site R R} (hx : x ∈ Q.support) (hy : y ∉ Q.interior) :
    Q.l/2 ≤ (siteDist x y : ℝ) := by
  have h := ScreenChains.maxDist_triangle Q.P.x x y
  have hd := CompactTransfer.maxDist_le_dist x y
  have h' : (siteMaxDist Q.P.x y : ℝ) ≤ siteMaxDist Q.P.x x + siteDist x y := by
    exact_mod_cast h.trans (Nat.add_le_add_left hd _)
  linarith [Q.support_dist hx, Q.exterior_dist hy, Q.hl]

theorem exterior_eq {y : Site R R} (hy : y ∉ Q.interior) (i : Fin 2) :
    ‖Q.ξ i y‖ = chord Q.P.q (y,i) := by
  have hy' := Q.exterior_dist hy
  have h₁ : y ∉ ball Q.P.x (radius (Q.l/2)) := by
    rw [ball_mem_real (div_nonneg Q.lpos.le (by norm_num))]
    linarith [Q.hl]
  have ht := ScreenChains.maxDist_triangle Q.P.x (y+step R R i) y
  rw [ScreenChains.maxDist_comm (y+step R R i) y] at ht
  have hstep := (CompactTransfer.maxDist_le_dist y _).trans (dist_step_le (y,i))
  have ht' : (siteMaxDist Q.P.x y : ℝ) ≤ siteMaxDist Q.P.x (y+step R R i)+1 := by
    exact_mod_cast ht.trans (Nat.add_le_add_left hstep _)
  have h₂ : y+step R R i ∉ ball Q.P.x (radius (Q.l/2)) := by
    rw [ball_mem_real (div_nonneg Q.lpos.le (by norm_num))]
    linarith [Q.hl]
  rw [ξ, forward, Q.outside _ h₁, Q.outside _ h₂]
  simp only [SigmaModel.ambient, chord, Bond.tip]
  exact norm_sub_rev _ _

theorem exterior_chord_bound {x y : Site R R} (hx : x ∈ Q.support)
    (hy : y ∉ Q.interior) (i : Fin 2) :
    ‖Q.ξ i y‖ ≤ 2*Q.P.u*(1+(siteDist x y : ℝ)) := by
  rw [Q.exterior_eq hy i]
  by_cases hdist : (siteDist x y : ℝ) ≤ 1/Q.P.u
  · have h := ScreenChains.maxDist_triangle Q.P.x x y
    have h' : (siteMaxDist Q.P.x y : ℝ) ≤ siteMaxDist Q.P.x x + siteDist x y := by
      exact_mod_cast h.trans (Nat.add_le_add_left (CompactTransfer.maxDist_le_dist x y) _)
    have hstep := maxDist_step Q.P.x y i
    have hstep' : (siteMaxDist Q.P.x (y+step R R i) : ℝ) ≤ siteMaxDist Q.P.x y+1 := by
      exact_mod_cast hstep
    have huinv : 1 ≤ 1/Q.P.u := (le_div_iff₀ Q.upos).mpr (by simpa using Q.hu)
    have hrpow : 1/Q.P.u ≤ Q.P.u^(-5/4:ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge Q.upos Q.hu (by norm_num)
    have hl : 0 ≤ 50 * Q.P.u^(-5/4:ℝ) := by
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg Q.upos.le _)
    have hbond : (y,i) ∈ insideBonds
        (ball Q.P.x (radius (50*Q.P.u^(-5/4:ℝ)))) := by
      classical
      unfold insideBonds
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · apply (ball_mem_real hl).2
        linarith [Q.support_dist hx, Q.hlu]
      · change y+step R R i ∈ _
        apply (ball_mem_real hl).2
        linarith [Q.support_dist hx, Q.hlu]
    refine (Q.hlocal.2.2.2.2 _ hbond).trans ?_
    have hd : 0 ≤ (siteDist x y : ℝ) := by positivity
    nlinarith [mul_nonneg Q.upos.le hd]
  · have hlarge : 1 ≤ (siteDist x y : ℝ)*Q.P.u :=
      ((div_le_iff₀ Q.upos).mp (le_of_not_ge hdist))
    have hnorm (z : Site R R) : ‖(Q.P.q z : Amb 3)‖ = 1 := by
      simp
    calc
      chord Q.P.q (y,i) ≤ 2 := by
        unfold chord
        have h := norm_sub_le (Q.P.q y : Amb 3) (Q.P.q (Bond.tip (y,i)) : Amb 3)
        rw [hnorm, hnorm] at h
        linarith
      _ ≤ _ := by nlinarith [Q.upos]

end Patch
end
end SigmaModel.ReplaceCaccioppoli
