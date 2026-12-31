module

public import Phi44.Proofs.P1.Couple.TorusScale
public import Phi44.Proofs.P1.Couple.TorusBudget

/-! The depth-uniform bound for the sum of the link errors on a wave,
paper lines 3338–3346. -/

namespace Phi44.Proofs

/-- At fixed block side, the wave carry estimates and the link budget give
the cutoff logarithmic bound at every momentum, including zero. -/
public theorem coupling_wave_cutoff_budget {b M : ℕ} (hb : 3 ≤ b) {r ω t A K : ℝ}
    (hr : 0 ≤ r) (hω : r ^ 2 / 4 ≤ ω) (hω' : ω ≤ r ^ 2) (hωmax : ω ≤ 16)
    (ht : 1 ≤ t) (hA : 0 < A) (hK : 0 < K)
    (γ a : ℕ → ℝ) (hγ : ∀ i ≤ M, 0 ≤ γ i ∧ γ i ≤ K / (t + i))
    (ha : ∀ i ≤ M, 0 ≤ a i)
    (hlo : ∀ i ≤ M, (i = 0 ∨ (b : ℝ) ^ i * r ≤ 2) → a i ≤ A * b ^ i)
    (hhi : ∀ i ≤ M, 0 < ω → a i ≤ A / ((b : ℝ) ^ i * ω))
    {err : ℝ} (herr : err ≤ A * K / t + ∑ i ∈ Finset.range (M + 1), γ i * a i) :
    let ρ := (Real.sqrt (ω + ((b : ℝ) ^ M)⁻¹ ^ 2))⁻¹
    let R : ℝ := 2 * b + 5
    let C := 8 * (A * (2 * b) ^ 2) * K * R * (1 + Real.log (2 + R) + Real.log b)
    err ≤ C * ρ / (t + Real.log (2 + ρ)) := by
  intro ρ R C
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < b := by linarith
  have h2b : (1 : ℝ) ≤ (2 * (b : ℝ)) ^ 2 := by nlinarith
  let m := if r = 0 then M else min (momentumLevel b r) M
  let B : ℝ := A * (2 * (b : ℝ)) ^ 2
  have hmM : m ≤ M := by dsimp only [m]; split <;> omega
  obtain ⟨hρ, hℓ, hρupper, hlast, hsmall⟩ :=
    coupling_cutoff_length (M := M) hb hr hω hω' hωmax
  change 0 < ρ at hρ
  have hR : 0 < R := by dsimp only [R]; positivity
  have hAR : A ≤ B := le_mul_of_one_le_right hA.le h2b
  have hB : 0 < B := hA.trans_le hAR
  have hR₁ : (5 : ℝ) ≤ R := le_add_of_nonneg_left (by positivity)
  have hR₂ : 2 * (b : ℝ) ≤ R := le_add_of_nonneg_right (by norm_num)
  refine coupling_torus_link_budget hb' ht hK hB hR hρ m M hmM ?_ ?_ γ a hγ ha ?_ ?_ ?_
  · exact hℓ.trans (mul_le_mul_of_nonneg_right hR₁ hρ.le)
  · exact hρupper.trans (mul_le_mul_of_nonneg_right hR₂ (pow_nonneg hb₀.le _))
  · intro i hi
    have hh : i = 0 ∨ (b : ℝ) ^ i * r ≤ 2 := by
      by_cases hz : i = 0
      · exact Or.inl hz
      · exact Or.inr ((hsmall i (Nat.pos_of_ne_zero hz) hi).trans (by norm_num))
    exact (hlo i (hi.trans hmM) hh).trans (mul_le_mul_of_nonneg_right hAR (pow_nonneg hb₀.le _))
  · intro i hmi hi
    obtain ⟨hωpos, hωinv⟩ := hlast (hmi.trans_le hi)
    calc
      _ ≤ A / ((b : ℝ) ^ i * ω) := hhi i hi hωpos
      _ = A * ω⁻¹ / (b : ℝ) ^ i := by ring
      _ ≤ A * (2 * (b : ℝ) * (b : ℝ) ^ m) ^ 2 / (b : ℝ) ^ i :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hωinv hA.le) (pow_nonneg hb₀.le _)
      _ = _ := by dsimp only [B]; ring
  · refine herr.trans (add_le_add ?_ le_rfl)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAR hK.le) (by linarith)

end Phi44.Proofs
