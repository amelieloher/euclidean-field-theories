module

public import Phi44.Defs.S9.TunedFlow
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Depth and setup choices for the response band

The depth is taken large after the band index and the
clipping probability have been fixed.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.TwoGrad

/-- Admissible set-ups have the positive exponent and odd
block size used in the three length comparisons. -/
public theorem tuned_setup_parameters :
    TunedSetup.Eventually fun D => 0 < D.kap ∧ 3 ≤ D.b ∧ Odd D.b ∧ 2 ≤ D.Q := by
  unfold TunedSetup.Eventually
  filter_upwards [(self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with κ hκ
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with b hb
  intro hpos hodd
  refine Eventually.of_forall fun θ Q hQ hRat => ?_
  have hQ₂ : 2 ≤ Q := by obtain ⟨r, hr⟩ := hRat.2.2.1; omega
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨hκ,hb,hodd,hQ₂⟩

/-- Every intermediate observation has a nondegenerate
torus, and the spin torus has side at least three. -/
public theorem tuned_sides {D : TunedSetup} (hb : 3 ≤ D.b) (hQ : 2 ≤ D.Q) {M : ℕ}
    (hM : 1 ≤ M) :
    3 ≤ D.side M ∧ ∀ j, 1 < D.levSide M j := by
  have hb₁ : 1 ≤ D.b := by omega
  have hB (j : ℕ) : 1 ≤ D.b ^ (M-j) := one_le_pow₀ hb₁
  refine ⟨?_,fun j => ?_⟩
  · have hm : D.b ≤ D.b ^ M := by
      simpa only [pow_one] using (pow_right_mono₀ hb₁ hM)
    exact hb.trans (hm.trans (by
      change D.b ^ M ≤ D.Q * D.b ^ (M-0)
      rw [Nat.sub_zero]
      exact Nat.le_mul_of_pos_left _ D.Q_pos))
  · exact lt_of_lt_of_le (by decide : 1 < 2)
      (hQ.trans (Nat.le_mul_of_pos_right _ (zero_lt_one.trans_le (hB j))))

/-- At fixed band index, the finite-volume term, the generator
depth error, and the rare-event size condition can be
enforced at the same eventual depth. -/
public theorem eventual_depth_window (D : TunedSetup) (hb : (1 : ℝ) < D.b)
    (m : ℕ) (B H L : ℝ) (hB : 0 ≤ B) (_hH : 0 ≤ H) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, m+1 ≤ M ∧
      (D.ell (m+1)) ^ 2 * (B / (D.ell M)^2) ≤ δ ∧
      H / D.ell M ≤ δ ∧ L ≤ D.ell M := by
  let V := (D.ell (m+1)) ^ 2 * B / δ
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have ht : Tendsto D.ell atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hb
  have hV' := ht.eventually_ge_atTop (Real.sqrt V)
  have hH' := ht.eventually_ge_atTop (H / δ)
  have hL := ht.eventually_ge_atTop L
  filter_upwards [eventually_ge_atTop (m+1), hV', hH', hL] with M hm hV' hH' hL
  have he : 0 < D.ell M := pow_pos (zero_lt_one.trans hb) _
  refine ⟨hm,?_,(div_le_iff₀ he).mpr (((div_le_iff₀ hδ).mp hH').trans_eq (mul_comm _ _)),hL⟩
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg V) hV' 2
  rw [Real.sq_sqrt hV] at hh
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (pow_pos he 2)).mpr (((div_le_iff₀ hδ).mp hh).trans_eq (mul_comm _ _))

end Phi44.Proofs.TwoGrad
