module

public import Phi44.Defs.S8b.Waves

/-!
# Momentum transport and wavelength factors in Proposition 8.22

The folded momentum is that of paper line 2484. The wavelength bound
below is the estimate used at line 2686.
-/

namespace Phi44.Proofs

/-- Folding twice along a chain of torus sides equals folding directly. -/
public theorem exports_foldMomentum_foldMomentum {L N P : ℕ}
    (hPN : P ∣ N) (hNL : N ∣ L) (p : TorusSite L) :
    (foldMomentum (foldMomentum p : TorusSite N) : TorusSite P) = foldMomentum p := by
  funext k
  exact DFunLike.congr_fun (ZMod.castHom_comp hPN hNL) (p k)

/-- The wavelength increases by a factor of (b) each level after the first crossing. -/
public theorem exports_momentumLevel_lower {b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr : 0 < r)
    {j : ℕ} (hj : momentumLevel b r ≤ j) :
    (b : ℝ) ^ (j - momentumLevel b r) / b ≤ (b : ℝ) ^ j * r := by
  have hc := (momentumLevel_spec hb hr).1
  have hb₀ : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  calc
    _ = (b : ℝ) ^ (j - momentumLevel b r) * (b : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (b : ℝ) ^ (j - momentumLevel b r) * ((b : ℝ) ^ momentumLevel b r * r) :=
      mul_le_mul_of_nonneg_left hc (pow_nonneg hb₀ _)
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

/-- At every earlier level the rescaled momentum is at most its present value. -/
public theorem exports_wavelength_mono {b : ℕ} (hb : 1 ≤ b) {r : ℝ} (hr : 0 ≤ r)
    {j m : ℕ} (hjm : j ≤ m) : (b : ℝ) ^ j * r ≤ (b : ℝ) ^ m * r :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hb) hjm) hr

end Phi44.Proofs
