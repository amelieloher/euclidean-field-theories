module

public import SigmaModel.Proofs.Stiff.RegularSize.PredictionDifference

/-!
# Prediction rows on linearly growing fields, P2:L4944–4953
The constants are uniform in the fine side, the block side, and the range space.
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Bg.PathGeometry

private theorem bound_row_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℕ} [NeZero R] {a B C t : ℝ}
    (hB : 0 ≤ B) (ht : 0 ≤ t) (o y : Site R R)
    (hsum : ∑ Y, (1 + (siteDist o Y : ℝ)) * Real.exp (-a * siteDist o Y) ≤ C)
    (p : Site R R → ℝ) (h : Site R R → E)
    (hp : ∀ Y, |p Y| ≤ B * Real.exp (-a * siteDist o Y))
    (hh : ∀ Y, ‖h Y‖ ≤ t * (1 + (siteDist y Y : ℝ))) :
    ‖∑ Y, p Y • h Y‖ ≤ B * t * C * (1 + (siteDist y o : ℝ)) := by
  have hd (Y : Site R R) :
      1 + (siteDist y Y : ℝ) ≤ (1 + (siteDist y o : ℝ)) * (1 + (siteDist o Y : ℝ)) := by
    have htri : (siteDist y Y : ℝ) ≤ siteDist y o + siteDist o Y := by
      exact_mod_cast dist_triangle y o Y
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (siteDist y o))
      (Nat.cast_nonneg (α := ℝ) (siteDist o Y))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Y, (B * t * (1 + (siteDist y o : ℝ))) *
        ((1 + (siteDist o Y : ℝ)) * Real.exp (-a * siteDist o Y)) := by
      refine Finset.sum_le_sum fun Y _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (B * Real.exp (-a * siteDist o Y)) *
            (t * ((1 + (siteDist y o : ℝ)) * (1 + (siteDist o Y : ℝ)))) :=
          mul_le_mul (hp Y) ((hh Y).trans (mul_le_mul_of_nonneg_left (hd Y) ht))
            (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      convert mul_le_mul_of_nonneg_left hsum
        (show 0 ≤ B * t * (1 + (siteDist y o : ℝ)) by positivity) using 1
      ring

/-- An exponentially localized prediction preserves linear growth from the parent of a fine
anchor. Its difference from the value at that anchor gains one inverse block side. -/
theorem prediction_linear_growth {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (g : Grid), g.Legal → ∀ φ K, g.PredictionBound φ K a B →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x : g.X) (h : g.Y → E) (t : ℝ), 0 ≤ t →
    (∀ Y, ‖h Y‖ ≤ t * (1 + (siteDist (g.index x) Y : ℝ))) →
    let H := fun z => ∑ Y, g.P φ K z Y • h Y
    (∀ z, ‖H z‖ ≤ C * t * (1 + (siteDist (g.index x) (g.index z) : ℝ))) ∧
    ∀ z, ‖H z - H x‖ ≤ C * t * ((siteDist x z : ℝ) / g.L) := by
  obtain ⟨M, hM, hm⟩ := CompactForce.radial_moment a ha 1
  let C := B * M * (5 + Real.exp (3*a))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro g hg φ K hp E _ _ x h t ht hh H
  have hL : 0 < (g.L : ℝ) := by exact_mod_cast (show 0 < g.L from by have := hg.2.1; omega)
  have mass (o : g.Y) :
      ∑ Y, (1 + (siteDist o Y : ℝ)) * Real.exp (-a * siteDist o Y) ≤ M := by
    simpa only [pow_one] using hm g.coarse o
  have grow (z : g.X) :
      ‖H z‖ ≤ B * t * M * (1 + (siteDist (g.index x) (g.index z) : ℝ)) := by
    refine bound_row_sum hB.le ht _ _ (mass _) _ h (fun Y => ?_) hh
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ (g.L : ℝ) *
      |g.P φ K (z + step g.fine g.fine 0) Y - g.P φ K z Y|)).trans (hp z Y 0)
  constructor
  · intro z
    refine (grow z).trans ?_
    have hC : B * M ≤ C := by
      dsimp [C]
      exact le_mul_of_one_le_right (by positivity) (by linarith [Real.exp_pos (3*a)])
    calc
      _ = B * M * (t * (1 + (siteDist (g.index x) (g.index z) : ℝ))) := by ring
      _ ≤ _ := by rw [mul_assoc C]; exact mul_le_mul_of_nonneg_right hC (by positivity)
  · intro z
    let d := (siteDist x z : ℝ) / g.L
    have hd : 0 ≤ d := by dsimp [d]; positivity
    change ‖H z - H x‖ ≤ C * t * d
    by_cases hs : d ≤ 1
    · have he : H z - H x = ∑ Y, (g.P φ K z Y - g.P φ K x Y) • h Y := by
        simp only [H, sub_smul, Finset.sum_sub_distrib]
      rw [he]
      have hdiff (Y : g.Y) : |g.P φ K z Y - g.P φ K x Y| ≤
          (B * d * Real.exp (3*a)) * Real.exp (-a * siteDist (g.index x) Y) := by
        calc
          _ ≤ (B * d) *
              Real.exp (2*a + a*d - a*siteDist (g.index x) Y) := by
            convert RegularSizeEstimate.prediction_difference hg ha.le hB.le hp x z Y using 1
            dsimp [d]
            ring_nf
          _ ≤ (B * d) * Real.exp (3*a - a*siteDist (g.index x) Y) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
          _ = _ := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
      have Hbound := bound_row_sum (by positivity : 0 ≤ B * d * Real.exp (3*a)) ht
        (g.index x) (g.index x) (mass _) _ h hdiff hh
      rw [(dist_zero_iff _ _).2 rfl, Nat.cast_zero, add_zero, mul_one] at Hbound
      refine Hbound.trans ?_
      have hn : 0 ≤ B * M * t * d := by positivity
      dsimp [C]
      nlinarith
    · have hd1 : 1 ≤ d := le_of_not_ge hs
      have hi : (siteDist (g.index x) (g.index z) : ℝ) ≤ d + 2 := by
        have hi' := Pred.Distance.finite_index_dist g hg x z
        have hb : (siteDist (g.index x) (g.index z) : ℝ) - 2 ≤ d :=
          (le_div_iff₀ hL).2 (by linarith)
        linarith
      have hx := grow x
      rw [(dist_zero_iff _ _).2 rfl, Nat.cast_zero, add_zero, mul_one] at hx
      have hsum := add_le_add (grow z) hx
      refine (norm_sub_le _ _).trans (hsum.trans ?_)
      have hcalc : 1 + (siteDist (g.index x) (g.index z) : ℝ) + 1 ≤ 5 * d := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcalc (show 0 ≤ B * t * M by positivity)
      have hex : 0 ≤ B * M * Real.exp (3*a) * t * d := by positivity
      dsimp [C]
      nlinarith

end SigmaModel.CalCancelContraction
