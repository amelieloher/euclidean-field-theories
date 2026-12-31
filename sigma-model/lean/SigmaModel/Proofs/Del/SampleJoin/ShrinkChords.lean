module

public import SigmaModel.Proofs.Del.SampleJoin.ShrinkSample
public import SigmaModel.Proofs.Del.SampleJoin.SamplingWindow

/-!
# Chords of a shrinking profile in DelSampleJoin

The new bonds are bounded by the unit-scale derivative bound times the
reciprocal scale. These bounds supply the chart margins of P2:L4515–4519.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact

variable {R : ℕ} [NeZero R]

theorem LocalProfileSample.chord_le {ψ : ℝ → ℝ} {D h B : ℝ}
    (hD : 1 ≤ D) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hR : 100000 * (2 * D + 7) / h < R)
    {p : Site R R} {A : E2 ≃ₗᵢ[ℝ] E2} {O : Amb 3 ≃ₗᵢ[ℝ] Amb 3} {z : E2}
    {q q' : Spins R 3} (hu : LocalProfileSample ψ D h p A O z q q')
    (hreg : JoinContRegular (bufferRadius (2 * D + 2)) (unitProfile ψ D A O z))
    (hB : ∀ x ∈ joinContRegion (bufferRadius (2 * D + 2)),
      ‖fderiv ℝ (unitProfile ψ D A O z) x‖ ≤ B) (e : Bond R) :
    chord q' e ≤ max (chord q e) (B * h) := by
  let a := 2 * D + 2
  let n := Nat.ceil (a / h)
  let W := Nat.ceil (100 * (a + 10) / h)
  by_cases hb : e.1 ∈ ball p n ∨ e.tip ∈ ball p n
  · have hceil := (Nat.ceil_lt_add_one (div_nonneg (show 0 ≤ a by dsimp [a]; linarith)
      hh.le)).le
    have hlarge : (n : ℝ) + 1 ≤ 100 * (a + 10) / h := by
      apply (le_div_iff₀ hh).mpr
      have hn := mul_le_mul_of_nonneg_right hceil hh.le
      rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hn
      rw [add_mul, one_mul]
      dsimp [a] at hn ⊢
      linarith
    have hsub : n + 1 ≤ W := by
      exact_mod_cast hlarge.trans (Nat.le_ceil _)
    have hex : e.1 ∈ ball p (n + 1) ∧ e.tip ∈ ball p (n + 1) := by
      simp only [JoinCutoff.mem_ball_iff] at hb ⊢
      have hstep := JoinCutoff.radius_step p e.1 e.2
      change joinRadius p e.tip ≤ joinRadius p e.1 + 1 ∧
        joinRadius p e.1 ≤ joinRadius p e.tip + 1 at hstep
      omega
    have hside : 2 * (n + 2) < R := by
      have hn := mul_le_mul_of_nonneg_right hceil hh.le
      rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hn
      have hbig := (div_lt_iff₀ hh).mp hR
      have hreal : (2 : ℝ) * ((n : ℝ) + 2) < R := by
        apply (mul_lt_mul_iff_left₀ hh).mp
        dsimp [a] at hn
        nlinarith only [hn, hbig, hh₁, hD]
      exact_mod_cast hreal
    have hleft := ball_subset_of_le hsub hex.1
    have hright := ball_subset_of_le hsub hex.2
    have hrad : 1 ≤ 2 * D + 2 := by linarith
    have hc x (hx : x ∈ joinContRegion (bufferRadius (2 * D + 2))) :
        DifferentiableAt ℝ (unitProfile ψ D A O z) x :=
      ((hreg.1 x hx).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
    have hconv := convex_ball (0 : E2) (bufferRadius (2 * D + 2) + 2)
    have he := hconv.norm_image_sub_le_of_norm_fderiv_le hc hB
        (readout_node_in_buffer hh hh₁ hrad hright) (readout_node_in_buffer hh hh₁ hrad hleft)
    have hstep : ‖nodePoint h p e.1 - nodePoint h p e.tip‖ = h := by
      rw [norm_sub_rev]
      change ‖nodePoint h p (e.1 + step R R e.2) - nodePoint h p e.1‖ = h
      rw [nodePoint_step hex.1 (by simpa only [Nat.add_assoc] using hside) e.2,
        norm_smul, Real.norm_of_nonneg hh.le]
      simp
    rw [hstep] at he
    rw [chord, (hu.read _ hleft).2, (hu.read _ hright).2]
    exact he.trans (le_max_right _ _)
  · push Not at hb
    rw [chord, ← hu.off _ hb.1, ← hu.off _ hb.2]
    exact le_max_left _ _

end SigmaModel.DelSampleJoin
