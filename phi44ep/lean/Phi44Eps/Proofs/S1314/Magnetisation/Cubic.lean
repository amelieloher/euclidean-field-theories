module

public import Phi44Eps.Statements.S1314.Magnetisation
import Phi44Eps.Proofs.S1314.Magnetisation.Limits
import Phi44Eps.Proofs.S1314.UniformField.Law
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Coupling.Probability
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S7.Start.Uniform

/-!
# Lemma 13.1, second part: the magnetisation in the weak region

Target `uniformFieldMagnetisationCubic : Phi44Eps.UniformFieldMagnetisation.partCubic.Stmt`; paper `paper/phi44eps.tex`, e.magn.cubic, lines 4658–4689.

By `mean_bounds` the quotient `M_R/(χ_R h)` is `1 - h²V₄/(6χ_R)` up to a term between `0` and `h⁴V₆/(120χ_R)`. By e.gR `V₄ = 6 g_R R^{-ε} χ_R⁴`, and in the weak region
`V₆ ≤ C_w g_R² R^{6-3α} χ_R⁶`. With `h² = R^{-(3+α)}k²` and `2α = 3+ε` the powers of `R` cancel. The constant is `C = C_w (2Γ)⁵/120` with a bound `Γ` of `1/d₁`, since `χ̄_R = y_R/d₁ ≤ 2/d₁`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace CutMagnetisation

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The mass of `μ_{3,R}` bounds the sum of the sixth cumulants. -/
private theorem sextic_sum_le (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum 2 z) ∂runningShape ε g lam R 3 ≤ ENNReal.ofReal (W * runningCoupling ε g lam R ^ 2)) :
    R ^ (3 * alphaExp ε - 6) / cutChi ε g lam R ^ 6 * ∑' x : PinnedFamily Site (2 * 3), signedCumulant (cutLaw ε g lam R 0) x.1 ≤ W * runningCoupling ε g lam R ^ 2 := by
  have h := shapeSeries ε g lam R hp hR hχ
  have e (x : Fin (2 * 3) → Site) : shapeWeight ε g lam R x = R ^ (3 * alphaExp ε - 6) / cutChi ε g lam R ^ 6 * signedCumulant (cutLaw ε g lam R 0) x := by
    rw [shapeWeight_fin 3]
    norm_num
  have h0 (x : PinnedFamily Site (2 * 3)) : 0 ≤ shapeWeight ε g lam R x.1 := by
    rw [e]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg h.chi_pos.le _)) ((h.shape 3 (by norm_num)).1 _)
  rw [lintegral_runningShape] at hw
  have hs : (∑' x : PinnedFamily Site (2 * 3), ENNReal.ofReal (shapeWeight ε g lam R x.1)) ≤ ENNReal.ofReal (W * runningCoupling ε g lam R ^ 2) := by
    refine (ENNReal.tsum_le_tsum fun x => ?_).trans hw
    have hdist : 0 ≤ pairDistSum 2 (fun i : Fin (2 * 3) => scaledSite R (x.1 i)) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 (le_add_of_nonneg_right hdist))
  have h1 := (Coupling.sum_ofReal_le h0 (mul_nonneg hW (sq_nonneg _)) hs).2
  simpa only [e, tsum_mul_left] using h1

/-- The algebra: with `p = R^α`, `q = R^ε`, `p² = R³q` and `h² R³ p = k²` all powers of `R` cancel. -/
private theorem scaled_bounds {X G V4 V6 W h k p q M : ℝ} (hR : 0 < R) (hX : 0 < X) (hp : 0 < p) (hq : 0 < q) (hh : 0 < h) (hpq : p ^ 2 = R ^ 3 * q)
    (hk : h ^ 2 * (R ^ 3 * p) = k ^ 2) (h4 : 6 * G = q / X ^ 4 * V4) (h6 : p ^ 3 / R ^ 6 / X ^ 6 * V6 ≤ W * G ^ 2)
    (l : h * (X - h ^ 2 * V4 / 6) ≤ M) (u : M ≤ h * (X - h ^ 2 * V4 / 6 + h ^ 4 * V6 / 120)) :
    1 - (p⁻¹ * X) ^ 3 * G * k ^ 2 ≤ M / (X * h) ∧ M / (X * h) ≤ 1 - (p⁻¹ * X) ^ 3 * G * k ^ 2 + W * (p⁻¹ * X) ^ 5 / 120 * G ^ 2 * k ^ 4 := by
  have hXh : 0 < X * h := mul_pos hX hh
  have e4 : V4 = 6 * G * X ^ 4 / q := by
    rw [h4]
    field_simp
  have e1 : h ^ 2 * V4 / 6 = X * ((p⁻¹ * X) ^ 3 * G * k ^ 2) := by
    rw [e4, ← hk]
    field_simp
    linear_combination G * hpq
  have b6 : V6 ≤ W * G ^ 2 * (X ^ 6 * R ^ 6 / p ^ 3) := by
    have h7 : 0 ≤ X ^ 6 * R ^ 6 / p ^ 3 := by positivity
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h6 h7)
    field_simp
  have e2 : h ^ 4 * V6 / 120 ≤ X * (W * (p⁻¹ * X) ^ 5 / 120 * G ^ 2 * k ^ 4) := by
    calc h ^ 4 * V6 / 120 ≤ h ^ 4 * (W * G ^ 2 * (X ^ 6 * R ^ 6 / p ^ 3)) / 120 := by gcongr
      _ = _ := by
        rw [show k ^ 4 = (k ^ 2) ^ 2 by ring, ← hk]
        field_simp
  constructor
  · rw [le_div_iff₀ hXh]
    refine le_trans (le_of_eq ?_) l
    rw [e1]
    ring
  · rw [div_le_iff₀ hXh]
    refine u.trans ?_
    rw [e1]
    calc _ ≤ h * (X - X * ((p⁻¹ * X) ^ 3 * G * k ^ 2) + X * (W * (p⁻¹ * X) ^ 5 / 120 * G ^ 2 * k ^ 4)) := by gcongr
      _ = _ := by ring

end CutMagnetisation

open CutMagnetisation

/-- **Lemma 13.1**, second part (e.magn.cubic, line 4661). -/
theorem uniformFieldMagnetisationCubic : Phi44Eps.UniformFieldMagnetisation.partCubic.Stmt := by
  obtain ⟨m, hm, Γ, hΓ, hG⟩ := KernelBounds.exists_Gamma_bounds
  filter_upwards [eventually_ge_atTop 0] with Cw hCw
  refine ⟨Cw * (2 * Γ) ^ 5 / 120, (magnetisationWidth Cw one_pos one_pos).mono ?_⟩
  rintro K hK ⟨-, hδ, -, -⟩ ε hε0 hε1 g lam R k hgb hR hw hk
  have hp : IsFlowParam ε g lam := ⟨hε0, hε1, hgb⟩
  have hχ := hw.chi_lt_top
  have hs := shapeSeries ε g lam R hp hR hχ
  have hh : 0 < fieldAtLength ε R k := mul_pos (Real.rpow_pos_of_pos hR _) hk
  have hα : 2 * alphaExp ε = 3 + ε := by unfold alphaExp; ring
  have hpos := Real.rpow_pos_of_pos hR (alphaExp ε)
  -- the scaled susceptibility is bounded
  have hc0 : 0 ≤ scaledChi ε g lam R := mul_nonneg (Real.rpow_nonneg hR.le _) hs.chi_pos.le
  have hc1 : scaledChi ε g lam R ≤ 2 * Γ := by
    obtain ⟨h1, h2⟩ := hG (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith only [hε0, hε1])
    have h3 := hm.trans_le h1
    have h4 : scaledChi ε g lam R = Real.Gamma (1 - alphaExp ε / 2) * runningMass ε g lam R := by
      rw [runningMass_eq_mul_scaledChi, cutMass, Real.one_rpow, one_div, mul_inv_cancel_left₀ h3.ne']
    have h5 : runningMass ε g lam R ≤ 2 := by
      have := (abs_le.1 hw.mass).2
      have := hδ.trans (min_le_right _ _)
      linarith
    rw [h4, mul_comm 2 Γ]
    exact mul_le_mul h2 h5 (runningMass_eq_mul_scaledChi ε g lam R ▸ mul_nonneg (by
      rw [cutMass, Real.one_rpow]
      positivity) hc0) hΓ.le
  -- the powers of `R`
  have e1 : (R ^ alphaExp ε) ^ 2 = R ^ 3 * R ^ ε := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR, ← Real.rpow_natCast (R ^ alphaExp ε) 2, ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    linarith only [hα]
  have e2 : fieldAtLength ε R k ^ 2 * (R ^ 3 * R ^ alphaExp ε) = k ^ 2 := by
    have h1 : (R ^ (-((3 + alphaExp ε) / 2))) ^ 2 * (R ^ 3 * R ^ alphaExp ε) = 1 := by
      rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR, ← Real.rpow_natCast (R ^ (-((3 + alphaExp ε) / 2))) 2, ← Real.rpow_mul hR.le, ← Real.rpow_add hR,
        ← Real.rpow_zero R]
      congr 1
      push_cast
      ring
    rw [fieldAtLength]
    linear_combination k ^ 2 * h1
  have e3 : R ^ (3 * alphaExp ε - 6) = (R ^ alphaExp ε) ^ 3 / R ^ 6 := by
    rw [Real.rpow_sub hR, ← Real.rpow_natCast (R ^ alphaExp ε) 3, ← Real.rpow_mul hR.le, mul_comm (alphaExp ε), ← Real.rpow_natCast R 6]
    norm_num
  have h4 := FixedLength.shapeMass_four hp hR hχ
  have h6 := sextic_sum_le hp hR hχ hCw (hK ▸ hw.bounds.sextic)
  rw [e3] at h6
  obtain ⟨l, u⟩ := mean_bounds hp hR hχ hh
  obtain ⟨b1, b2⟩ := scaled_bounds hR hs.chi_pos hpos (Real.rpow_pos_of_pos hR ε) hh e1 e2 h4 h6 l u
  have e5 : (R ^ alphaExp ε)⁻¹ * cutChi ε g lam R = scaledChi ε g lam R := by rw [scaledChi, Real.rpow_neg hR.le]
  rw [e5] at b1 b2
  refine ⟨(uniformFieldLaw ε hε0 (hε1.trans (by norm_num)) g lam hgb _ (.inr ⟨R, hR, rfl⟩) _ hh.le).1, b1, b2.trans ?_⟩
  gcongr

end Phi44Eps.Proofs
