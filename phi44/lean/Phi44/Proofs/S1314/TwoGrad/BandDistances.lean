module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Length ratios in the rare-event bound

Both lengths of the response increment are within a fixed
multiplicative distance from the testing length.
-/

namespace Phi44.Proofs.TwoGrad

/-- The factor ρ in line 5266 can be chosen uniformly over
the entire response band. -/
public theorem band_radius_ratios {b R : ℝ} (hb : 1 ≤ b) {m k : ℕ} (hm : 2*k ≤ m)
    (hR : R ∈ Set.Icc (b ^ m) (b ^ (m+1))) :
    let s := b ^ (m-k)
    let r := b ^ (m-2*k)
    let ρ := 2 * b ^ (k+1)
    1 ≤ r ∧ r ≤ s ∧ s ≤ R ∧
      s / R + R / s ≤ ρ ∧ s / r + r / s ≤ ρ := by
  intro s r ρ
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hs : 0 < s := pow_pos hb₀ _
  have hr : 0 < r := pow_pos hb₀ _
  have hR₀ : 0 < R := (pow_pos hb₀ _).trans_le hR.1
  have hrs : r ≤ s := (pow_right_mono₀ hb) (by omega)
  have hsR : s ≤ R := ((pow_right_mono₀ hb) (Nat.sub_le m k)).trans hR.1
  have hBk : 1 ≤ b ^ (k+1) := one_le_pow₀ hb
  have hsr : s / r = b ^ k := by
    have e : m-k = (m-2*k)+k := by omega
    dsimp only [s,r]
    rw [e,pow_add,mul_comm,mul_div_cancel_right₀ _ hr.ne']
  have hBR : R / s ≤ b ^ (k+1) := by
    rw [div_le_iff₀ hs, ← pow_add]
    simpa only [s, show k+1+(m-k) = m+1 by omega] using hR.2
  refine ⟨one_le_pow₀ hb,hrs,hsR,?_,?_⟩
  · have hh := (div_le_one hR₀).mpr hsR
    dsimp only [ρ]
    linarith only [hh,hBk,hBR]
  · have hh := (div_le_one hs).mpr hrs
    have hh' : b ^ k ≤ b ^ (k+1) := pow_right_mono₀ hb (Nat.le_succ k)
    rw [hsr]
    dsimp only [ρ]
    linarith only [hh,hBk,hh']

end Phi44.Proofs.TwoGrad
