module

public import KPZ.Statements.Foundations.LinearField
import KPZ.Proofs.Foundations.LinearField.ModeExtraction
import KPZ.Proofs.Foundations.LinearField.TimeLaw
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! The Fourier coefficients of the stationary heat field and their joint law. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace KPZ.Foundations

open LinearField

public theorem stationaryHeatFourierModes : StationaryHeatFourierModes.Stmt := by
  intro η Ω _ P _ l ξ hξ hl hlt d hd N hN
  dsimp only
  simp_rw [show ∀ m x, Complex.exp (-(⟪angularFrequency l m, x⟫_ℝ : ℂ) * Complex.I)
      = character (-angularFrequency l m) x from fun m x => by
    rw [character, inner_neg_left, Complex.ofReal_neg]]
  change IsGaussianProcess (fun (b : (Fin 2 → ℤ) × ℝ × Bool) ω =>
    if b.2.2 then (heightCoefficient η d ξ N b.1 b.2.1 ω).re
    else (heightCoefficient η d ξ N b.1 b.2.1 ω).im) P ∧ _
  let hl₀ : 0 < l := lt_of_lt_of_le zero_lt_one hl
  let X := heightCoefficient η d ξ N
  let Z := modeNoise η d hl₀ hlt hN ξ
  have hX (m : Fin 2 → ℤ) (t : ℝ) : X m t =ᵐ[P] Z m t :=
    heightCoefficient_ae hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt hN t m
  have hgaussian : IsGaussianProcess (fun (b : (Fin 2 → ℤ) × ℝ × Bool) ω =>
      if b.2.2 then (X b.1 b.2.1 ω).re else (X b.1 b.2.1 ω).im) P := by
    apply (hξ.isGaussianProcess.comp_right (fun b : (Fin 2 → ℤ) × ℝ × Bool =>
      modeTest η d hl₀ hlt hN b.1 b.2.1 b.2.2)).congr
    rintro ⟨m, t, b⟩
    filter_upwards [hX m t] with ω hω
    cases b <;> simp only [Function.comp_apply, hω, ↓reduceIte, Bool.false_eq_true] <;> rfl
  refine ⟨hgaussian, ?_, ?_, ?_, ?_, height_pair_swap hξ.toIsWhiteNoise η hd.1 hd.2 hl hlt hN⟩
  · intro m t
    change (∫ ω, X m t ω ∂P) = 0 ∧
      (fun ω => X (-m) t ω) =ᵐ[P] fun ω => star (X m t ω)
    refine ⟨(integral_congr_ae (hX m t)).trans (modeNoise_mean hξ.toIsWhiteNoise η d hl₀ hlt hN m t), ?_⟩
    filter_upwards [hX m t, hX (-m) t, modeNoise_neg_ae hξ.toIsWhiteNoise η d hl₀ hlt hN t m]
      with ω hω hneg hz
    exact hneg.trans (hz.trans (congrArg star hω.symm))
  · intro t
    exact (hX 0 t).trans (modeNoise_zero_ae hξ.toIsWhiteNoise η d hl₀ hlt hN t)
  · intro m n t r
    have hprod : (fun ω => X m t ω * X n r ω) =ᵐ[P] fun ω => Z m t ω * Z n r ω :=
      (hX m t).mul (hX n r)
    have hmem (m : Fin 2 → ℤ) (t : ℝ) : MemLp (Z m t) 2 P :=
      memLp_modeNoise hξ.toIsWhiteNoise η d hl₀ hlt hN (by norm_num) (by norm_num) m t
    exact ⟨((hmem m t).integrable_mul (hmem n r)).congr hprod.symm,
      (integral_congr_ae hprod).trans (modeNoise_covariance hξ.toIsWhiteNoise η d hl₀ hlt hN m n t r)⟩
  · intro p hp j
    let q := ENNReal.ofReal p
    have hq : 1 ≤ q := by
      change 1 ≤ ENNReal.ofReal p
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hp
    have hq' : q ≠ ⊤ := ENNReal.ofReal_ne_top
    have hXnorm (m : Fin 2 → ℤ) (t : ℝ) : eLpNorm (X m t) q P = eLpNorm (Z m t) q P :=
      eLpNorm_congr_ae (hX m t)
    refine ⟨fun t m => ?_, ?_, ?_⟩
    · change MemLp (X m t) q P
      rw [memLp_iff, hXnorm]
      exact memLp_modeNoise hξ.toIsWhiteNoise η d hl₀ hlt hN hq hq' m t
    · change (∑' m, ENNReal.ofReal ((1 + ‖angularFrequency l m‖) ^ j) *
        eLpNorm (X m 0) q P) < ⊤
      simp_rw [hXnorm]
      exact (weighted_modeNoise_norm hξ.toIsWhiteNoise η hd.1 hl₀ hlt hN hq hq' j 0).2
    · intro m t
      change eLpNorm (X m t) q P = eLpNorm (X m 0) q P
      rw [hXnorm, hXnorm]
      have hmap (s : ℝ) :
          eLpNorm (id : ℂ → ℂ) q (P.map (Z m s)) = eLpNorm (Z m s) q P :=
        eLpNorm_map_measure continuous_id.aestronglyMeasurable
          (measurable_modeNoise hξ.toIsWhiteNoise η d hl₀ hlt hN m s).aemeasurable
      rw [← hmap t, ← hmap 0, modeNoise_law_eq hξ.toIsWhiteNoise η d hl₀ hlt hN m t 0]

end KPZ.Foundations
