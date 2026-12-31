module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.MeanMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cancellation of the site counts in the error bounds

The event bound is per coarse site and the centered profile
bound per spin site. The volumes cancel the corresponding
normalizations before the depth is sent to infinity.
-/

namespace Phi44.Proofs.TwoGrad

/-- The factor (L/ℓⱼ)⁴ is the number of sites of the test
torus, and exactly cancels the localized moment factor. -/
public theorem coarse_volume_cancel (C : ObservationChain) (j : ℕ) (hj : j ≤ C.M) :
    (Fintype.card (TorusSite (C.side j)) : ℝ) *
      (((C.b : ℝ) ^ j) / (C.side 0 : ℝ)) ^ 4 = 1 := by
  have he : (C.side 0 : ℝ) = (C.b : ℝ)^j * (C.side j : ℝ) := by
    exact_mod_cast spinSide_eq C j hj
  have hb : (0 : ℝ) < C.b := by exact_mod_cast C.b_pos
  have hn : (0 : ℝ) < C.side j := by exact_mod_cast C.side_pos j
  have hc : (Fintype.card (TorusSite (C.side j)) : ℝ) = (C.side j : ℝ) ^ 4 := by
    simp [TorusSite,Fintype.card_pi,ZMod.card]
  rw [hc,he]
  field_simp

/-- The norm of the restricted row after summing over the
coarse sites. -/
public theorem rare_row_volume_sqrt {n r u K ρ γ : ℝ} (hV : n * r ^ 4 = 1)
    (hu : 0 < u) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) :
    Real.sqrt (n * (K * u⁻¹^2 * ρ^6 * γ ^ (1 / 5 : ℝ) * r^4)) =
      Real.sqrt K * ρ^3 * (u⁻¹ * γ ^ (1 / 10 : ℝ)) := by
  have he : n * (K * u⁻¹^2 * ρ^6 * γ ^ (1 / 5 : ℝ) * r^4) =
      K * u⁻¹^2 * ρ^6 * γ ^ (1 / 5 : ℝ) := by
    calc
      _ = (n*r^4) * (K * u⁻¹^2 * ρ^6 * γ ^ (1 / 5 : ℝ)) := by ring
      _ = _ := by rw [hV,one_mul]
  have hγ' : γ ^ (1 / 5 : ℝ) = (γ ^ (1 / 10 : ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ]
    norm_num
  have hρ' : ρ ^ 6 = (ρ ^ 3)^2 := by rw [← pow_mul]
  rw [he,hγ',hρ', Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul hK, Real.sqrt_sq (inv_nonneg.mpr hu.le), Real.sqrt_sq (pow_nonneg hρ _),
    Real.sqrt_sq (Real.rpow_nonneg hγ _)]
  ring

/-- For the centered corrector term, the spin volume divided
by the fourth power of the profile width is the coarse volume. -/
public theorem spin_volume_profile (C : ObservationChain) (j : ℕ) (hj : j ≤ C.M) :
    (Fintype.card (TorusSite (C.side 0)) : ℝ) * ((((C.b : ℝ)^j)^2)⁻¹)^2 =
      (C.side j : ℝ)^4 := by
  have he : (C.side 0 : ℝ) = (C.b : ℝ)^j * (C.side j : ℝ) := by
    exact_mod_cast spinSide_eq C j hj
  have h₀ : (0 : ℝ) < C.b := by exact_mod_cast C.b_pos
  have hc : (Fintype.card (TorusSite (C.side 0)) : ℝ) = (C.side 0 : ℝ)^4 := by
    simp [TorusSite,Fintype.card_pi,ZMod.card]
  rw [hc,he]
  field_simp [pow_ne_zero (n := j) h₀.ne']

end Phi44.Proofs.TwoGrad
