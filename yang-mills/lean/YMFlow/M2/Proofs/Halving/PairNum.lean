module

public import YMFlow.M2.Proofs.Halving.Num

/-!
# x.halving: the bound of one pair as `coef · ‖D³𝓡_{m'}‖_* + rest`

The right side of `pair_level` is `|Y| α λ² (log β')⁸ ‖D³𝓡_{m'}‖_*` plus a real remainder (`conv_pair`).
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Halving

open YMFlow YMFlow.M2

/-- The remainder of one pair, as a real. -/
@[expose] def restOf (β' c C : ℝ) (b j : ℕ) (e : Link ℤ) (ρ kr fr ag Res pb Tel : ℝ) : ℝ :=
  ((colOf c C b j * ag + tailOf c C b j ρ * (C ^ j * ggOf C b j * kr)) +
      (colOf c C b j * (C ^ j * alphaOf C b j * fr) + tailOf c C b j ρ * (C ^ j * alphaOf C b j * kr)) +
      ((bigY β' b j e ρ).card : ℝ) * (alphaOf C b j * (ag + (ag + lipOf C b j ^ 2 * fr)))) +
    ((bigY β' b j e ρ).card : ℝ) * (alphaOf C b j * (lipOf C b j ^ 2 * (Real.log β' ^ 4) ^ 2)) * Res +
    colOf c C b j * C ^ j * C ^ j * kr * (((bigY β' b j e ρ).card : ℝ) * pb) + Tel

/-- The coefficient of one pair, as a real. -/
@[expose] def coefOf (β' C : ℝ) (b j : ℕ) (e : Link ℤ) (ρ : ℝ) : ℝ :=
  ((bigY β' b j e ρ).card : ℝ) * (alphaOf C b j * (lipOf C b j ^ 2 * (Real.log β' ^ 4) ^ 2))

theorem conv_pair {β' c C : ℝ} {b j : ℕ} {e : Link ℤ} {ρ kr fr ag Res pb Tel : ℝ} (S' : ℝ≥0∞)
    (hC : 0 ≤ C) (hkr : 0 ≤ kr) (hfr : 0 ≤ fr) (hag : 0 ≤ ag) (hRes : 0 ≤ Res) (hpb : 0 ≤ pb)
    (hTel : 0 ≤ Tel) :
    detE0 β' c C b j e ρ (ENNReal.ofReal kr) (ENNReal.ofReal fr) (ENNReal.ofReal ag) +
        ∑ _f ∈ bigY β' b j e ρ, detC1 β' C b j * (S' + ENNReal.ofReal Res) +
        ENNReal.ofReal (colOf c C b j) * ENNReal.ofReal (C ^ j) * ENNReal.ofReal (C ^ j) *
          ENNReal.ofReal kr * ((bigY β' b j e ρ).card * ENNReal.ofReal pb) + ENNReal.ofReal Tel =
      ENNReal.ofReal (coefOf β' C b j e ρ) * S' +
        ENNReal.ofReal (restOf β' c C b j e ρ kr fr ag Res pb Tel) := by
  set s := bigY β' b j e ρ
  have hX : detE0 β' c C b j e ρ (ENNReal.ofReal kr) (ENNReal.ofReal fr) (ENNReal.ofReal ag) +
      (s.card : ℝ≥0∞) * detC1 β' C b j * ENNReal.ofReal Res +
      ENNReal.ofReal (colOf c C b j) * ENNReal.ofReal (C ^ j) * ENNReal.ofReal (C ^ j) *
          ENNReal.ofReal kr * (s.card * ENNReal.ofReal pb) + ENNReal.ofReal Tel =
      ENNReal.ofReal (restOf β' c C b j e ρ kr fr ag Res pb Tel) := by
    unfold detE0 detC1 restOf
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
    unfold colOf tailOf ggOf alphaOf lipOf kapOf
    simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  have hc : (s.card : ℝ≥0∞) * detC1 β' C b j = ENNReal.ofReal (coefOf β' C b j e ρ) := by
    unfold detC1 coefOf
    rw [← ENNReal.ofReal_natCast]
    unfold alphaOf lipOf
    simp (disch := positivity) only [← ENNReal.ofReal_mul]
    rfl
  rw [← hc, ← hX, Finset.sum_const, nsmul_eq_mul]
  ring

end YMFlow.M2.Proofs.Halving
