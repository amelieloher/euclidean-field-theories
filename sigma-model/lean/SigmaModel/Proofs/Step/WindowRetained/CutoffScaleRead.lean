module

public import SigmaModel.Proofs.Step.WindowRetained.TermScale
public import SigmaModel.Proofs.Tools.StepScale.Scales

/-! The two smooth cutoff gaps have polynomial inverse size,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

theorem cutoff_scale_read {n : ℕ} (X₀ : StepData) {s : ℕ} {J T : ℝ}
    (hX : X₀.IsLarge s J) (hK : 1 ≤ X₀.Kc) (hcap : 3*X₀.Kc*X₀.u ≤ 1/8)
    (hT : 16*X₀.b ≤ T) :
    CutoffPathScale (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) T (X₀.u^2/4) := by
  have hu := hX.ratioU.1
  have hKu : X₀.u ≤ X₀.Kc*X₀.u := le_mul_of_one_le_left hu.le hK
  have hsmall : X₀.u ≤ 1/8 := by linarith
  have hInv : X₀.u⁻¹ ^ 2 ≤ 4 * X₀.b := by
    have h := (Tools.strength_window_sq hX).1
    have hp : 1 ≤ X₀.p ^ 2 := one_le_pow₀ hX.one_le_p
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [h, hp]
  have ht : (X₀.u^2/4)⁻¹ ≤ T := by
    rw [inv_div,div_eq_mul_inv,← inv_pow]
    linarith
  have hgraph : X₀.u^2/4 ≤ X₀.u^2-(X₀.u/2)^2 := by nlinarith
  have hatt : X₀.u^2/4 ≤ (3*X₀.Kc*X₀.u)^2-(2*X₀.Kc*X₀.u)^2 := by
    have h := pow_le_pow_left₀ hu.le hKu 2
    nlinarith only [h,sq_nonneg X₀.u]
  exact ⟨by positivity,by nlinarith [sq_nonneg X₀.u],ht,hgraph,hatt,
    mul_pos (zero_lt_one.trans_le hK) hu,hcap⟩

end SigmaModel.WindowRetained
