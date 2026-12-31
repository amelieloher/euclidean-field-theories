module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalar rate comparisons in the final estimates

The lag bounds pay for the inverse taper width and for the
inverse sixth power in the clipping threshold.
-/

namespace Phi44.Proofs.TwoGrad

/-- Absorb the inverse squared taper parameter using the
scale ratio of the two test levels. -/
public theorem tapered_cutoff_rate {t u H G : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hH : 0 ≤ H) (hG : 0 ≤ G) (ht : t ≤ u^32) :
    t*(2*H + 5*(G/u^2)) ≤ (2*H+5*G)*u := by
  have hp (q : ℕ) (hq : 1 ≤ q) : u^q ≤ u :=
    (pow_le_pow_of_le_one hu.le hu₁ hq).trans_eq (pow_one _)
  calc
    _ ≤ u^32 * (2*H + 5*(G/u^2)) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 2*H*u^32 + 5*G*u^30 := by field_simp [hu.ne']
    _ ≤ 2*H*u + 5*G*u := add_le_add (mul_le_mul_of_nonneg_left (hp 32 (by decide)) (by positivity))
      (mul_le_mul_of_nonneg_left (hp 30 (by decide)) (by positivity))
    _ = _ := by ring

/-- The squared average errors from the two random estimates
are of order (u²) after multiplying by the coarse volume. -/
public theorem centered_average_rate {n u A W D t : ℝ} (hn : 0 < n) (hu : 0 < u) (hu₁ : u ≤ 1)
    (_hA : 0 ≤ A) (hW : 0 ≤ W) (_hD : 0 ≤ D) (ht₀ : 0 ≤ t) (ht : t ≤ u^32) :
    let a := A * u⁻¹ ^ 6 / n ^ 2
    n ^ 4 * (2*a^2*(D*u^14) + 2*(W * a^2*t^2)) ≤
      2 * (A^2*D + W*A^2)*u^2 := by
  intro a
  have ht' : t^2 ≤ u^14 := by
    refine (pow_le_pow_left₀ ht₀ ht 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hu.le hu₁ (by decide)
  calc
    _ ≤ n^4 * (2*a^2*(D*u^14) + 2*(W*a^2*u^14)) := by gcongr
    _ = _ := by dsimp only [a]; field_simp [hu.ne',hn.ne']

/-- Substitute the uniform test, taper and centered-product
bounds into the right-hand side of (e.average2) squared. -/
public theorem averaged_taper_rate {u r δ m Θ W V P T B R K : ℝ}
    (_hu : 0 ≤ u) (_hV : 0 ≤ V) (hΘ : 0 ≤ Θ) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hδ : δ^2 ≤ u^2) (hr : r^2 ≤ u^2) (hm : m^2 ≤ 1) (hΘV : Θ ≤ V)
    (hWB : W ≤ B) (hPT : P ≤ T*u^2) (hRK : R ≤ K*u^2) :
    8*m^2*(δ^2*Θ+(Real.pi^2/4)*r^2*W) + 4*m^2*P + 2*R ≤
      (8*(V+(Real.pi^2/4)*B)+4*T+2*K)*u^2 := by
  have hp : 0 ≤ Real.pi^2/4 := by positivity
  have h₁ := mul_le_mul hδ hΘV hΘ (sq_nonneg u)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hr hWB hW (sq_nonneg u)) hp
  have h₃ : δ^2*Θ+(Real.pi^2/4)*r^2*W ≤ (V+(Real.pi^2/4)*B)*u^2 := by
    calc
      _ = δ^2*Θ+(Real.pi^2/4)*(r^2*W) := by ring
      _ ≤ u^2*V+(Real.pi^2/4)*(u^2*B) := add_le_add h₁ h₂
      _ = _ := by ring
  have h₀ : 0 ≤ δ^2*Θ+(Real.pi^2/4)*r^2*W := by positivity
  have hA := mul_le_mul (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 8) hm)
    h₃ h₀ (by norm_num : (0 : ℝ) ≤ 8)
  have hB := mul_le_mul (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 4) hm)
    hPT hP (by norm_num : (0 : ℝ) ≤ 4)
  calc
    _ ≤ 8*((V+(Real.pi^2/4)*B)*u^2) + 4*(T*u^2) + 2*(K*u^2) :=
      add_le_add (add_le_add hA hB)
        (mul_le_mul_of_nonneg_left hRK (by norm_num))
    _ = _ := by ring

end Phi44.Proofs.TwoGrad
