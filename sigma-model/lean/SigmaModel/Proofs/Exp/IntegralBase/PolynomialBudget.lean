module

public import SigmaModel.Proofs.Exp.IntegralBase.Geometry

/-! Uniform powers of the total load in SelectionIntegralBase, L1664–L1675. -/

public section

namespace SigmaModel.IntegralBase

theorem polynomial_budget (P D K₁ K₂ : ℝ) (hP : 1 ≤ P) (hD : 1 ≤ D)
    (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (m₁ m₂ : ℕ)
    (t h M B I F S : ℝ) (ht : 1 ≤ t) (hh : 0 ≤ h) (hht : h ≤ t)
    (hM : 0 ≤ M) (hMt : M ≤ t) (_hB : 0 ≤ B) (hBt : B ≤ P * M^2*h)
    (hI : 0 ≤ I) (hIt : I ≤ B * K₁) (hF : 0 ≤ F) (hFt : F ≤ B * K₁)
    (hS : 0 ≤ S) (hSt : S ≤ h)
    (b : ℝ) (hb : 1 ≤ b) (hbt : b ≤ t) :
    let Q := 9 + S*(D+4)*9*(F+1)
    let A := (1+P*M*h)^8
    let K := 9*K₂^2*(1+P*K₁)^(m₁+m₂)*
      (9+(D+4)*9*(1+P*K₁))^8*(1+P)^64
    9*K₂^2*(b+I)^m₁*(1+I)^m₂*Q^8*A^8 ≤
      K * t^(160+3*(m₁+m₂)) := by
  intro Q A K
  have ht0 : 0 ≤ t := by linarith
  have ht3 : t ≤ t^3 := le_self_pow₀ ht (by norm_num)
  have ht2 : 1 ≤ t^2 := one_le_pow₀ ht
  have hB' : B ≤ P*t^3 := by
    refine hBt.trans ?_
    calc
      _ ≤ P*t^2*t := by gcongr
      _ = _ := by ring
  have hI' : I ≤ P*K₁*t^3 := by
    calc
      _ ≤ P*t^3*K₁ := hIt.trans (by gcongr)
      _ = _ := by ring
  have hF' : F ≤ P*K₁*t^3 := by
    calc
      _ ≤ P*t^3*K₁ := hFt.trans (by gcongr)
      _ = _ := by ring
  have hplus : b+I ≤ (1+P*K₁)*t^3 := by
    calc
      _ ≤ t^3 + P*K₁*t^3 := add_le_add (hbt.trans ht3) hI'
      _ = _ := by ring
  have hplus' : 1+I ≤ (1+P*K₁)*t^3 := by linarith
  have hf1 : F+1 ≤ (1+P*K₁)*t^3 := by linarith
  have hQ : Q ≤ (9+(D+4)*9*(1+P*K₁))*t^4 := by
    dsimp [Q]
    calc
      _ ≤ 9*t^4 + t*(D+4)*9*((1+P*K₁)*t^3) := by
        gcongr
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (one_le_pow₀ ht (n := 4)) (show (0 : ℝ) ≤ 9 by norm_num)
        · exact hSt.trans hht
      _ = _ := by ring
  have hA : A ≤ (1+P)^8*t^16 := by
    dsimp [A]
    have hA' : 1+P*M*h ≤ (1+P)*t^2 := by
      calc
        _ ≤ t^2+P*t*t := by gcongr
        _ = _ := by ring
    calc
      _ ≤ ((1+P)*t^2)^8 := by gcongr
      _ = _ := by rw [mul_pow,← pow_mul]
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ 9*K₂^2*((1+P*K₁)*t^3)^m₁*((1+P*K₁)*t^3)^m₂*
        ((9+(D+4)*9*(1+P*K₁))*t^4)^8*((1+P)^8*t^16)^8 := by
      gcongr
    _ = _ := by
      dsimp [K]
      simp only [mul_pow,← pow_mul]
      rw [show 160+3*(m₁+m₂) = 3*m₁+3*m₂+32+128 by omega]
      simp only [pow_add]
      norm_num only [Nat.reduceMul]
      ac_rfl

end SigmaModel.IntegralBase


