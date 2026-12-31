module

public import KPZ.Proofs.Sec09a.Room.NeighbourRedraw
import KPZ.Proofs.Sec09a.Room.Costs
public import KPZ.Proofs.Sec09a.Room.Geometry
import KPZ.Proofs.Sec09a.Room.Fields
import KPZ.Proofs.Sec09a.Room.SquareTests
import KPZ.Proofs.Common.TorusNorm

/-!
# Pointwise neighbour replacement

Compare a score at sampled positions with the translated profile using
the two profile deviations and the deterministic shear bound
(Step 2 of the proof of Lemma 9.15).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem norm_sub_le_of_square {c x y : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ closedSquare c r) (hy : y ∈ closedSquare c r) :
    ‖y - x‖ ≤ 2 * r := by
  apply KPZ.norm_le_two_mul hr
  intro i
  have hh : y i - x i = (y i - c i) - (x i - c i) := by ring
  change |y i - x i| ≤ r
  rw [hh]
  exact (abs_sub_le (y i - c i) 0 (x i - c i)).trans (by
    simp only [sub_zero, zero_sub, abs_neg]
    linarith only [hx i, hy i])

/-- The terminal square translated from the sampled position on the other
side has displacement at most the sampled middle displacement plus two
fine-side errors and the chosen offset. -/
public theorem dyadic_shift_le (i : ℤ) (x y e : Plane) :
    ‖(dyadicCenter i (squareIndex i x) + e) - dyadicCenter i (squareIndex i y)‖ ≤
      ‖x - y‖ + 2 * (2 : ℝ) ^ i + ‖e‖ := by
  let c := dyadicCenter i (squareIndex i x)
  let c' := dyadicCenter i (squareIndex i y)
  have he : c + e - c' = ((c - x) + (x - y)) + ((y - c') + e) := by abel
  have h₁ : ‖c - x‖ ≤ (2 : ℝ) ^ i := dist_dyadicCenter_le i x
  have h₂ : ‖y - c'‖ ≤ (2 : ℝ) ^ i := by
    rw [norm_sub_rev]
    exact dist_dyadicCenter_le i y
  have h₃ := norm_add_le (c - x) (x - y)
  have h₄ := norm_add_le (y - c') e
  have h₅ := norm_add_le ((c - x) + (x - y)) ((y - c') + e)
  change ‖c + e - c'‖ ≤ _
  rw [he]
  linarith only [h₁, h₂, h₃, h₄, h₅]

/-- On one side, bound the loss from replacing the sampled end by the
profile on the translated square. -/
public theorem neighbour_replacement {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsWhiteNoise ⊤ ξ P)
    (cut : NeighbourCut) (ho : cut.outerStart + 2 ≤ cut.outerEnd)
    (hn : cut.start + 2 ≤ cut.stop) {R r ℓ : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hℓ : 1 ≤ ℓ)
    {x₀ y₀ c₁ c₂ c₃ : Plane} (hx₀ : x₀ ∈ closedSquare c₁ R) (hy₀ : y₀ ∈ closedSquare c₂ r)
    (D : ℝ) (he : ‖c₃ - c₂‖ ≤ D + 3 * R / ℓ) (ω : Ω) :
    let test (j : ℕ) := (squareTests hR hr j).1
    let A := ‖y₀ - x₀‖
    let t := cut.stop - cut.start
    orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 x₀ ω +
      orientedFree η d v ξ cut.reverse cut.start cut.stop x₀ y₀ ω -
        neighbourProfile η d v ξ cut test c₁ c₃ ω ω ≤
      neighbourDeviation P η d v ξ cut test c₁ c₂ ω +
      neighbourDeviation P η d v ξ cut test c₁ c₃ ω +
      (2 * ℓ * D ^ 2 + A ^ 2 / ℓ + 34 * R ^ 2 / ℓ) / t := by
  intro test A t
  let S₂ := neighbourProfile η d v ξ cut test c₁ c₂ ω
  let S₃ := neighbourProfile η d v ξ cut test c₁ c₃ ω
  let F (z : Plane × Plane) :=
    orientedFree η d v ξ cut.reverse cut.outerStart cut.outerEnd 0 z.1 ω +
      orientedFree η d v ξ cut.reverse cut.start cut.stop z.1 z.2 ω
  have hF : Continuous F := continuous_neighbour_pair hξ hd hv cut ho hn ω ω
  have h₀ : F (x₀, y₀) ≤ S₂ ω := le_iSup_squareTests hR hr hx₀ hy₀ hF
  let M := A + 4 * R
  let e := c₃ - c₂
  have hM : ∀ x ∈ closedSquare c₁ R, ∀ y ∈ closedSquare c₂ r, ‖y - x‖ ≤ M := by
    intro x hx y hy
    have h₁ := norm_sub_le_of_square hr hy₀ hy
    have h₂ := norm_sub_le_of_square hR hx hx₀
    have h₃ := norm_add_le (y - y₀) (y₀ - x₀)
    have h₄ := norm_add_le ((y - y₀) + (y₀ - x₀)) (x₀ - x)
    rw [show (y - y₀) + (y₀ - x₀) + (x₀ - x) = y - x by abel] at h₄
    dsimp only [M, A]
    linarith only [h₁, h₂, h₃, h₄, hrR]
  have hm := neighbour_median_shear (P := P) (η := η) hξ hd hv cut ho hn hR hr c₁ c₂ e ω hM
  have hc : c₂ + e = c₃ := by dsimp only [e]; abel
  dsimp only at hm
  rw [hc] at hm
  have ht : 0 < t := by dsimp only [t]; linarith
  have hb := room_shear_cost_bound ht hℓ (norm_nonneg e) (show 0 ≤ M by
    dsimp only [M, A]; positivity) he (le_rfl : M ≤ A + 4 * R)
  have hd₂ := le_abs_self (S₂ ω - lowerMedian P S₂)
  have hd₃ := neg_abs_le (S₃ ω - lowerMedian P S₃)
  have hmed : lowerMedian P S₂ - lowerMedian P S₃ ≤ _ := (le_abs_self _).trans hm
  change F (x₀, y₀) - S₃ ω ≤ |S₂ ω - lowerMedian P S₂| +
    |S₃ ω - lowerMedian P S₃| + _
  linarith only [h₀, hd₂, hd₃, hmed, hb]

end KPZ.Room
