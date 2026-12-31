module

public import SigmaModel.Proofs.Loc.SiteSums.PolyMagnitude

/-! Absolute sums of the polynomial counterterm coefficients (L7017–L7019, L7071). -/

public section

namespace SigmaModel

open LocSiteSums

/-- The polynomial coefficient budget controls the absolute sum of each
order's evaluation, uniformly over the spin configuration. -/
theorem CoefBound.polyTerm_abs_sum_le {n : ℕ} {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {C : ℝ}
    (h : CoefBound a σ C) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (sym : Finset (Bool × Bool × Bool)) (Y : Site 0 0) (V : Config (Site 0 0) n) :
    (Summable fun r => |a p.1 p.2 r * polyTermOn sym r Y V|) ∧
      (∑' r, |a p.1 p.2 r * polyTermOn sym r Y V|) ≤ 2 * C := by
  obtain ⟨hσ, hs⟩ := h p hp
  let W (r : Fin p.2 → Site 0 0 × Site 0 0) :=
    (∏ i, polyWeight (σ p.1 p.2) (r i).1 * polyWeight (σ p.1 p.2) (r i).2) +
      if p.2 = 1 then (∑ i, |dispInner (r i).1 (r i).2|) *
        polyWeight (σ p.1 p.2) (1, 0) ^ 2 else 0
  have hb (S : Finset (Fin p.2 → Site 0 0 × Site 0 0)) :
      ∑ r ∈ S, |a p.1 p.2 r * polyTermOn sym r Y V| ≤ 2 * C := by
    calc
      _ ≤ ∑ r ∈ S, 2 * (|a p.1 p.2 r| * W r) := by
        apply Finset.sum_le_sum
        intro r _
        have hd : displacementFactor r ≤ displacementFactor r ^ 3 := by
          have h1 := displacement_one_le r
          simpa only [pow_one] using (pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide))
        have hq := hd.trans (displacement_cubed_le r hσ.le)
        rw [abs_mul]
        calc
          _ ≤ |a p.1 p.2 r| * (2 * displacementFactor r) :=
            mul_le_mul_of_nonneg_left (polyTermOn_bound sym r Y V) (abs_nonneg _)
          _ ≤ |a p.1 p.2 r| * (2 * W r) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact hq.trans (le_add_of_nonneg_right (by split_ifs <;> positivity))
          _ = _ := by ring
      _ ≤ 2 * C := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hs S) (by norm_num)
  exact ⟨summable_of_sum_le (fun _ => abs_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) hb⟩

/-- The difference of a weighted polynomial order is controlled by the
coefficient difference and by the difference of its strength prefactors. -/
theorem CoefBound.poly_order_difference {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {a b : PolyCoef} {σ : ℕ → ℕ → ℝ} {C t : ℝ}
    (ha : CoefBound a σ C) (hb : CoefBound b σ C) (hd : CoefBound (a - b) σ t)
    (p : ℕ × ℕ) (hp : p ∈ polyOrders) (z w : 𝕜)
    (sym : Finset (Bool × Bool × Bool)) (Y : Site 0 0) (V : Config (Site 0 0) n) :
    let f := fun r => z * ((a p.1 p.2 r * polyTermOn sym r Y V : ℝ) : 𝕜)
    let g := fun r => w * ((b p.1 p.2 r * polyTermOn sym r Y V : ℝ) : 𝕜)
    (Summable fun r => ‖f r‖) ∧ (Summable fun r => ‖g r‖) ∧
      (∑' r, ‖f r - g r‖) ≤ ‖z - w‖ * (2 * C) + ‖w‖ * (2 * t) := by
  intro f g
  let A := fun r => |a p.1 p.2 r * polyTermOn sym r Y V|
  let B := fun r => |b p.1 p.2 r * polyTermOn sym r Y V|
  let D := fun r => |(a - b) p.1 p.2 r * polyTermOn sym r Y V|
  obtain ⟨hA, hAb⟩ := ha.polyTerm_abs_sum_le p hp sym Y V
  obtain ⟨hB, _⟩ := hb.polyTerm_abs_sum_le p hp sym Y V
  obtain ⟨hD, hDb⟩ := hd.polyTerm_abs_sum_le p hp sym Y V
  have hf : Summable fun r => ‖f r‖ := by
    simpa only [f, norm_mul, RCLike.norm_ofReal] using hA.mul_left ‖z‖
  have hg : Summable fun r => ‖g r‖ := by
    simpa only [g, norm_mul, RCLike.norm_ofReal] using hB.mul_left ‖w‖
  have hdom (r : Fin p.2 → Site 0 0 × Site 0 0) :
      ‖f r - g r‖ ≤ ‖z - w‖ * A r + ‖w‖ * D r := by
    have he : f r - g r = (z - w) * ((a p.1 p.2 r * polyTermOn sym r Y V : ℝ) : 𝕜) +
        w * (((a - b) p.1 p.2 r * polyTermOn sym r Y V : ℝ) : 𝕜) := by
      simp only [f, g, Pi.sub_apply, RCLike.ofReal_mul, RCLike.ofReal_sub]
      ring
    rw [he]
    simpa only [norm_mul, RCLike.norm_ofReal, A, D] using
      norm_add_le ((z - w) * ((a p.1 p.2 r * polyTermOn sym r Y V : ℝ) : 𝕜))
        (w * (((a - b) p.1 p.2 r * polyTermOn sym r Y V : ℝ) : 𝕜))
  have hsA : Summable (fun r => ‖z - w‖ * A r) := hA.mul_left _
  have hsD : Summable (fun r => ‖w‖ * D r) := hD.mul_left _
  have hs := (hsA.add hsD).of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  refine ⟨hf, hg, (hs.tsum_le_tsum hdom (hsA.add hsD)).trans ?_⟩
  rw [hsA.tsum_add hsD, hA.tsum_mul_left, hD.tsum_mul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left hAb (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hDb (norm_nonneg _))

end SigmaModel
