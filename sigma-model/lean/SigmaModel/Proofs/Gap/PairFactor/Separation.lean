module

public import SigmaModel.Defs.Gap.Rectangles
import SigmaModel.Proofs.Gap.Annulus.Geometry
import SigmaModel.Proofs.Ends.ChordSearch.TorusExpSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The layers between two rings are separated from the rest, at cost one

Part of `GapPairFactor`, P2:L6012–6015. The layers `s+κ ≤ d < t` are at distance more than `κ`
from every site outside the layers `s ≤ d < t+κ`. So their interaction with any set of such sites
is at most `C (number of layer sites) e^{-cκ/2}` times a lattice sum uniform in the period.
-/

public section

namespace SigmaModel.GapPairFactor

open Gap GapAnnulus

variable {w : ℕ} (D : Rectangle w)

/-- Sites of the layers `s+κ ≤ d < t` are farther than `κ` from sites off `s ≤ d < t+κ`. -/
theorem lt_siteDist_of_mem_between {s t κ : ℕ} (hs : 1 ≤ s) (ht : s + κ ≤ t) {x y : Site w w}
    (hx : x ∈ D.ring (s + κ) (t - s - κ)) (hyI : y ∉ D.ring (s + κ) (t - s - κ))
    (hys : y ∉ D.ring s κ) (hyt : y ∉ D.ring t κ) : κ < siteDist x y := by
  have e : s + κ + (t - s - κ) - 1 = t - 1 := by omega
  simp only [Rectangle.ring, Finset.mem_sdiff, e, not_and_not_right] at hx hyI hys hyt
  by_contra hd
  rw [not_lt] at hd
  by_cases hin : y ∈ (D.expand (s - 1)).sites
  · have h := mem_expand_add D hin hd
    rw [show s - 1 + κ = s + κ - 1 by omega] at h
    exact hx.2 h
  have h₁ : y ∉ (D.expand (s + κ - 1)).sites := fun h => hin (hys h)
  have h₂ : y ∉ (D.expand (t - 1)).sites := fun h => h₁ (hyI h)
  have h₃ : y ∉ (D.expand (t + κ - 1)).sites := fun h => h₂ (hyt h)
  have h₄ := mem_expand_add D hx.1 (siteDist_symm x y ▸ hd)
  rw [show t - 1 + κ = t + κ - 1 by omega] at h₄
  exact h₃ h₄

/-- A cyclic rectangle has at most `width * height` sites. -/
theorem card_sites_le (E : Rectangle w) : E.sites.card ≤ E.width * E.height := by
  refine Finset.card_image_le.trans_eq ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- The interaction of two sets at distance more than `κ`. -/
theorem interaction_le_of_separated [NeZero w] {C c : ℝ} (hC : 0 ≤ C) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hac : 2 * a ≤ c) (S T : Finset (Site w w)) (κ : ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ T, κ < siteDist x y) :
    interaction C c S T ≤ C * ((S.card : ℝ) * (Real.exp (-a * κ) * (4 / a) ^ 2)) := by
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
  have hterm : ∀ y ∈ T, Real.exp (-c * siteDist x y) ≤
      Real.exp (-a * κ) * Real.exp (-a * siteDist x y) := by
    intro y hy
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ : (κ : ℝ) ≤ siteDist x y := by exact_mod_cast (h x hx y hy).le
    have h₂ := mul_le_mul_of_nonneg_left h₁ ha.le
    have h₃ := mul_le_mul_of_nonneg_right hac
      (Nat.cast_nonneg (α := ℝ) (siteDist x y))
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun _ _ _ => (Real.exp_pos _).le)).trans
      (CompactBondWeightSum.sum_exp_siteDist_le ha ha₁ x)

end SigmaModel.GapPairFactor
