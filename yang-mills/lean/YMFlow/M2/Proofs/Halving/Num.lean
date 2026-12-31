module

public import YMFlow.M2.Proofs.Halving.Level

/-!
# x.halving: the numbers (10:334-341)

The coefficient of `‖D³𝓡_{m'}‖_*`: `|Y| α λ² (log β')⁸ ≤ K_c L^{24}/ℓ ≤ K_c L^{-76}`, and with the
`≤ (324 L^{16})²` pairs it is `≤ 1/2` for `L ≥ L*`. The remaining terms, as reals.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

/-- `K_c = 324·16 (1 + c_B⁴)⁴ c_B⁸ C³`. -/
@[expose] def Kc (cB C : ℝ) : ℝ := 324 * 16 * (1 + cB ^ 4) ^ 4 * cB ^ 8 * C ^ 3

theorem Kc_nonneg {cB C : ℝ} (hC : 0 ≤ C) : 0 ≤ Kc cB C := by unfold Kc; positivity

/-- The coefficient of `‖D³𝓡_{m'}‖_*` for one pair. -/
theorem coef_real {L L' ℓ C cB card : ℝ} (hL : 1 ≤ L) (hℓ : L ^ 100 ≤ ℓ) (hℓ1 : 1 ≤ ℓ) (hC : 0 < C)
    (hcB : 1 ≤ cB) (hL' : 0 ≤ L') (hLL : L' ≤ cB * L)
    (hcard : card ≤ 324 * (ℓ * L ^ 4 + L' ^ 4) ^ 4) :
    card * (C * ℓ⁻¹ * ((4 * (C * (ℓ⁻¹) ^ 2)) ^ 2 * (L' ^ 4) ^ 2)) ≤ Kc cB C / L ^ 76 := by
  set y := ℓ⁻¹ with hy
  have hℓ0 : 0 < ℓ := by linarith
  have hy0 : 0 < y := inv_pos.2 hℓ0
  have hℓy : ℓ * y = 1 := mul_inv_cancel₀ hℓ0.ne'
  have hL0 : 0 < L := by linarith
  have h4 : L' ^ 4 ≤ cB ^ 4 * L ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hL' hLL 4
  have h1 : ℓ * L ^ 4 + L' ^ 4 ≤ (1 + cB ^ 4) * ℓ * L ^ 4 := by
    have : cB ^ 4 * L ^ 4 ≤ cB ^ 4 * ℓ * L ^ 4 := by
      have : 0 ≤ cB ^ 4 * L ^ 4 := by positivity
      nlinarith
    nlinarith
  have h2 : card ≤ 324 * ((1 + cB ^ 4) * ℓ * L ^ 4) ^ 4 :=
    hcard.trans (by gcongr)
  have h3 : (L' ^ 4) ^ 2 ≤ (cB * L) ^ 8 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ hL' hLL 8
  have hy1 : y ≤ (L ^ 100)⁻¹ := inv_anti₀ (by positivity) hℓ
  calc card * (C * y * ((4 * (C * y ^ 2)) ^ 2 * (L' ^ 4) ^ 2))
      ≤ 324 * ((1 + cB ^ 4) * ℓ * L ^ 4) ^ 4 * (C * y * ((4 * (C * y ^ 2)) ^ 2 * (cB * L) ^ 8)) := by
        gcongr
    _ = Kc cB C * L ^ 24 * (ℓ * y) ^ 4 * y := by unfold Kc; ring
    _ = Kc cB C * L ^ 24 * y := by rw [hℓy]; ring
    _ ≤ Kc cB C * L ^ 24 * (L ^ 100)⁻¹ := by
        have := Kc_nonneg (cB := cB) hC.le
        gcongr
    _ = Kc cB C / L ^ 76 := by
        field_simp

/-- The pairs: `(324 L^{16})² K_c L^{-76} ≤ 1/2` for `L ≥ max(1, 2·324² K_c)`. -/
theorem pairs_half {L Kc' Np : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ Kc') (hL2 : 2 * 324 ^ 2 * Kc' ≤ L)
    (hNp : Np ≤ (324 * L ^ 16) ^ 2) : Np * (Kc' / L ^ 76) ≤ 1 / 2 := by
  have hL0 : 0 < L := by linarith
  have h44 : L ≤ L ^ 44 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 44 := pow_le_pow_right₀ hL (by norm_num)
  calc Np * (Kc' / L ^ 76) ≤ (324 * L ^ 16) ^ 2 * (Kc' / L ^ 76) := by gcongr
    _ = 324 ^ 2 * Kc' / L ^ 44 := by field_simp
    _ ≤ 324 ^ 2 * Kc' / L := by
        gcongr
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ hL0]; linarith

/-- **The remaining terms** of one pair, as reals: `≤ P₁ B + P₂ E B'` (`B = β^{x₀}`,
`E = e^{-cL⁴/2}`, `B' = β^{C_B}`). -/
theorem rest_real {col tail G gg α lip kr fr ag card L8 Res pb Tel : ℝ}
    {colU tailU GU cardU L8U C KB CF Cg CR CG CT B E BB : ℝ}
    (h0G : 0 ≤ G) (h0gg : 0 ≤ gg) (h0α : 0 ≤ α)
    (h0lip : 0 ≤ lip) (h0kr : 0 ≤ kr) (h0fr : 0 ≤ fr) (h0ag : 0 ≤ ag) (h0card : 0 ≤ card)
    (h0L8 : 0 ≤ L8) (h0Res : 0 ≤ Res) (h0pb : 0 ≤ pb)
    (h0colU : 0 ≤ colU) (h0tailU : 0 ≤ tailU) (h0GU : 0 ≤ GU) (h0cardU : 0 ≤ cardU) (h0L8U : 0 ≤ L8U)
    (h0C : 0 ≤ C) (h0E : 0 ≤ E)
    (hcol : col ≤ colU) (htail : tail ≤ tailU * E) (hG : G ≤ GU) (hgg : gg ≤ GU + 2 * C)
    (hα : α ≤ C) (hlip : lip ≤ 4 * C) (hkr : kr ≤ KB * BB) (hfr : fr ≤ CF * B) (hag : ag ≤ Cg * B)
    (hcard : card ≤ cardU) (hL8 : L8 ≤ L8U) (hRes : Res ≤ CR * B) (hkp : kr * pb ≤ KB * CG * B)
    (hTel : Tel ≤ CT * B) :
    ((col * ag + tail * (G * gg * kr)) + (col * (G * α * fr) + tail * (G * α * kr)) +
        card * (α * (ag + (ag + lip ^ 2 * fr)))) + card * (α * (lip ^ 2 * L8)) * Res +
        col * G * G * kr * (card * pb) + Tel ≤
      (colU * Cg + colU * GU * C * CF + cardU * C * (2 * Cg + 16 * C ^ 2 * CF) +
          cardU * C * (16 * C ^ 2) * L8U * CR + colU * GU * GU * cardU * (KB * CG) + CT) * B +
        (tailU * GU * (GU + 2 * C) * KB + tailU * GU * C * KB) * E * BB := by
  have hlip2 : lip ^ 2 ≤ 16 * C ^ 2 := by nlinarith
  have t1 : col * ag ≤ colU * (Cg * B) := by gcongr
  have t2 : tail * (G * gg * kr) ≤ (tailU * E) * (GU * (GU + 2 * C) * (KB * BB)) := by gcongr
  have t3 : col * (G * α * fr) ≤ colU * (GU * C * (CF * B)) := by gcongr
  have t4 : tail * (G * α * kr) ≤ (tailU * E) * (GU * C * (KB * BB)) := by gcongr
  have t5 : card * (α * (ag + (ag + lip ^ 2 * fr))) ≤
      cardU * (C * (Cg * B + (Cg * B + 16 * C ^ 2 * (CF * B)))) := by gcongr
  have t6 : card * (α * (lip ^ 2 * L8)) * Res ≤ cardU * (C * (16 * C ^ 2 * L8U)) * (CR * B) := by
    gcongr
  have t7 : col * G * G * kr * (card * pb) = col * G * G * card * (kr * pb) := by ring
  have t7' : col * G * G * card * (kr * pb) ≤ colU * GU * GU * cardU * (KB * CG * B) := by gcongr
  have e : (colU * Cg + colU * GU * C * CF + cardU * C * (2 * Cg + 16 * C ^ 2 * CF) +
          cardU * C * (16 * C ^ 2) * L8U * CR + colU * GU * GU * cardU * (KB * CG) + CT) * B +
        (tailU * GU * (GU + 2 * C) * KB + tailU * GU * C * KB) * E * BB =
      colU * (Cg * B) + (tailU * E) * (GU * (GU + 2 * C) * (KB * BB)) + colU * (GU * C * (CF * B)) +
        (tailU * E) * (GU * C * (KB * BB)) + cardU * (C * (Cg * B + (Cg * B + 16 * C ^ 2 * (CF * B)))) +
        cardU * (C * (16 * C ^ 2 * L8U)) * (CR * B) + colU * GU * GU * cardU * (KB * CG * B) + CT * B := by
    ring
  rw [e, t7]
  linarith

end YMFlow.M2.Proofs.Halving
