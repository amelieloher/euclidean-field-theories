module

public import Phi44Eps.Statements.S19.KernelStatements
import Phi44Eps.Proofs.S19.BlockBounds.Facts
import Phi44Eps.Proofs.S9.Tangent.Response
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The static bounds in a block

Paper `paper/phi44eps.tex`, line 8199 (e.upper.static). With `χ` the susceptibility of the torus and `X` that of the critical field, `|χ - X| ≤ g_ℓ² ℓ^α` and `ℓ^α ≤ C χ`, so `X ≤ (1 + Cε) χ`. The error
`g_ℓ² ℓ^{3+2α}` of e.vol.zero4 is `g_ℓ² ℓ^{-ε} (ℓ^α)⁴`, because `3 + 2α = 4α - ε`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace BlockStatic

private theorem pow_four_le {a ε : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : (1 + a * ε) ^ 4 ≤ 1 + (1 + a) ^ 4 * ε := by
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  have h3 : ε ^ 3 ≤ ε := (pow_le_pow_of_le_one h0 h1 (by norm_num : 1 ≤ 3)).trans_eq (pow_one ε)
  have h4 : ε ^ 4 ≤ ε := (pow_le_pow_of_le_one h0 h1 (by norm_num : 1 ≤ 4)).trans_eq (pow_one ε)
  have k2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * a ^ 2)
  have k3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * a ^ 3)
  have k4 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ a ^ 4)
  linear_combination k2 + k3 + k4 + h0

/-- `g_ℓ ≤ (3 + C) ε`. -/
theorem coupling_le {C ε gr : ℝ} (hC : 0 < C) (h0 : 0 < ε) (h1 : ε ≤ 1) (h : gr ≤ 2 * Real.pi ^ 2 / 9 * ε + C * ε ^ 2) : gr ≤ (3 + C) * ε := by
  have h2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h3 : C * ε ^ 2 ≤ C * ε := mul_le_mul_of_nonneg_left (by nlinarith) hC.le
  have h4 := mul_le_mul_of_nonneg_right h2 h0.le
  linarith

/-- The arithmetic of the first bound. -/
private theorem mass_arith {C ε gr d p χ X : ℝ} (hC : 0 < C) (h0 : 0 < ε) (h1 : ε ≤ 1) (hg0 : 0 < gr) (hg : gr ≤ (3 + C) * ε) (hd : 0 < d) (hdp : d * p ≤ C)
    (hl : 1 ≤ d * X) (hu : d * X ≤ 1 + C * gr) (hχ : |χ - X| ≤ gr ^ 2 * p) :
    1 - C * (3 + C) ^ 2 * ε ^ 2 ≤ d * χ ∧ d * χ ≤ 1 + (C * (3 + C) + C * (3 + C) ^ 2) * ε := by
  have h2 : gr ^ 2 ≤ (3 + C) ^ 2 * ε ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hg0.le hg 2
  have h3 : |d * χ - d * X| ≤ C * (3 + C) ^ 2 * ε ^ 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    calc d * |χ - X| ≤ d * (gr ^ 2 * p) := mul_le_mul_of_nonneg_left hχ hd.le
      _ = gr ^ 2 * (d * p) := by ring
      _ ≤ gr ^ 2 * C := mul_le_mul_of_nonneg_left hdp (sq_nonneg _)
      _ ≤ (3 + C) ^ 2 * ε ^ 2 * C := mul_le_mul_of_nonneg_right h2 hC.le
      _ = _ := by ring
  have h4 : C * (3 + C) ^ 2 * ε ^ 2 ≤ C * (3 + C) ^ 2 * ε := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have h5 : C * gr ≤ C * ((3 + C) * ε) := mul_le_mul_of_nonneg_left hg hC.le
  obtain ⟨h6, h7⟩ := abs_le.1 h3
  exact ⟨by linarith, by linarith⟩

/-- The arithmetic of the second bound; `q = ℓ^{-ε}` and `p = ℓ^α`. -/
private theorem cumulant_arith {C ε gr p q χ X : ℝ} (hC : 0 < C) (h0 : 0 < ε) (h1 : ε ≤ 1) (hg0 : 0 < gr) (hg' : gr ≤ 2 * Real.pi ^ 2 / 9 * ε + C * ε ^ 2) (hp : 0 < p) (hq : 0 < q)
    (hX : 0 < X) (hpχ : p ≤ C * χ) (hχ : |χ - X| ≤ gr ^ 2 * p) :
    6 * gr * X ^ 4 * q + gr ^ 2 * (p ^ 4 * q) ≤
      (1 + (6 * C + (1 + (3 + C) ^ 2 * C) ^ 4 + 6 * C * (1 + (3 + C) ^ 2 * C) ^ 4 + (3 + C) ^ 2 * C ^ 4) * ε) * (4 * Real.pi ^ 2 / 3) * ε * q * χ ^ 4 := by
  have hg := coupling_le hC h0 h1 hg'
  set a := (3 + C) ^ 2 * C with ha
  set b := (1 + a) ^ 4 with hb
  set κ := 4 * Real.pi ^ 2 / 3 with hκ
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hκ1 : 1 ≤ κ := by
    have := Real.pi_gt_three
    rw [hκ]; nlinarith
  have hχ0 : 0 < χ := (mul_pos_iff_of_pos_left hC).1 (hp.trans_le hpχ)
  have h2 : gr ^ 2 ≤ (3 + C) ^ 2 * ε ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hg0.le hg 2
  have h22 : ε ^ 2 ≤ ε := by nlinarith
  have h3 : X ≤ (1 + a * ε) * χ := by
    have h4 : gr ^ 2 * p ≤ (3 + C) ^ 2 * ε * (C * χ) := mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h22 (sq_nonneg _))) hpχ hp.le (by positivity)
    have h5 := (abs_le.1 hχ).1
    have h6 : (3 + C) ^ 2 * ε * (C * χ) = a * ε * χ := by rw [ha]; ring
    linarith
  have h7 : X ^ 4 ≤ (1 + b * ε) * χ ^ 4 := by
    refine (pow_le_pow_left₀ hX.le h3 4).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_four_le ha0 h0.le h1) (by positivity)
  have h8 : 6 * gr ≤ κ * ε * (1 + 6 * C * ε) := by
    have h9 : 1 * (6 * C * ε ^ 2) ≤ κ * (6 * C * ε ^ 2) := mul_le_mul_of_nonneg_right hκ1 (by positivity)
    have h10 : κ * ε * (1 + 6 * C * ε) = 6 * (2 * Real.pi ^ 2 / 9 * ε) + κ * (6 * C * ε ^ 2) := by rw [hκ]; ring
    linarith
  have h11 : 6 * gr * X ^ 4 ≤ κ * ε * (1 + 6 * C * ε) * ((1 + b * ε) * χ ^ 4) := mul_le_mul h8 h7 (by positivity) (by positivity)
  have h12 : gr ^ 2 * p ^ 4 ≤ κ * ε * ((3 + C) ^ 2 * C ^ 4 * ε) * χ ^ 4 := by
    calc gr ^ 2 * p ^ 4 ≤ (3 + C) ^ 2 * ε ^ 2 * (C * χ) ^ 4 := mul_le_mul h2 (pow_le_pow_left₀ hp.le hpχ 4) (by positivity) (by positivity)
      _ = 1 * ((3 + C) ^ 2 * ε ^ 2 * (C * χ) ^ 4) := (one_mul _).symm
      _ ≤ κ * ((3 + C) ^ 2 * ε ^ 2 * (C * χ) ^ 4) := mul_le_mul_of_nonneg_right hκ1 (by positivity)
      _ = _ := by ring
  have h13 : (1 + 6 * C * ε) * (1 + b * ε) + (3 + C) ^ 2 * C ^ 4 * ε ≤ 1 + (6 * C + b + 6 * C * b + (3 + C) ^ 2 * C ^ 4) * ε := by
    have := mul_le_mul_of_nonneg_left h22 (by positivity : 0 ≤ 6 * C * b)
    linarith
  calc 6 * gr * X ^ 4 * q + gr ^ 2 * (p ^ 4 * q) = (6 * gr * X ^ 4 + gr ^ 2 * p ^ 4) * q := by ring
    _ ≤ (κ * ε * (1 + 6 * C * ε) * ((1 + b * ε) * χ ^ 4) + κ * ε * ((3 + C) ^ 2 * C ^ 4 * ε) * χ ^ 4) * q := mul_le_mul_of_nonneg_right (add_le_add h11 h12) hq.le
    _ = ((1 + 6 * C * ε) * (1 + b * ε) + (3 + C) ^ 2 * C ^ 4 * ε) * (κ * ε * q * χ ^ 4) := by ring
    _ ≤ (1 + (6 * C + b + 6 * C * b + (3 + C) ^ 2 * C ^ 4) * ε) * (κ * ε * q * χ ^ 4) := mul_le_mul_of_nonneg_right h13 (by positivity)
    _ = _ := by ring

end BlockStatic

open BlockStatic

/-- **The static bounds** (`Phi44Eps.BlockBounds.partStatic.Stmt`). -/
theorem blockBoundsStatic : Phi44Eps.BlockBounds.partStatic.Stmt := by
  refine BlockLate.forUpperConstants_of_late fun T C c hC _ => ?_
  set a := C * (3 + C) + C * (3 + C) ^ 2 with ha
  set b := 6 * C + (1 + (3 + C) ^ 2 * C) ^ 4 + 6 * C * (1 + (3 + C) ^ 2 * C) ^ 4 + (3 + C) ^ 2 * C ^ 4 with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  refine ⟨a + b, by positivity, fun Rstar ε _ h0 hε H g lam N _ ℓ _ hℓ hG => ?_⟩
  have hF := H g lam N ℓ hℓ hG
  have h1 : ε ≤ 1 := by linarith
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hF.one_le
  have hχ : ∑ x, fieldCov (torusCutLaw N ε g lam ℓ 0) 0 x = ∑ x, twoPoint (torusCutLaw N ε g lam ℓ 0) x :=
    sum_congr rfl fun x _ => (covariance_comm _ _).trans (SourceTangent.fieldCov_zero_eq_twoPoint hG.ferroParam ℓ x)
  dsimp only
  rw [hχ]
  obtain ⟨m1, m2⟩ := mass_arith hC h0 h1 hF.coupling_pos (coupling_le hC h0 h1 hF.coupling_le) hF.mass_pos hF.mass_mul_le hF.critical_lower hF.critical_upper hF.chi_sub
  have hX : 0 < cutChi ε g (criticalMass ε g) ℓ := (mul_pos_iff_of_pos_left hF.mass_pos).1 (zero_lt_one.trans_le hF.critical_lower)
  have hp : 0 < ℓ ^ alphaExp ε := Real.rpow_pos_of_pos hℓ0 _
  have hq : 0 < ℓ ^ (-ε) := Real.rpow_pos_of_pos hℓ0 _
  have hpow : ℓ ^ (3 + 2 * alphaExp ε) = (ℓ ^ alphaExp ε) ^ 4 * ℓ ^ (-ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le, ← Real.rpow_add hℓ0]
    congr 1
    unfold alphaExp
    push_cast
    ring
  have hcum := hF.cumulant_le
  rw [hpow] at hcum
  have h2 := hcum.trans (cumulant_arith hC h0 h1 hF.coupling_pos hF.coupling_le hp hq hX hF.chi_lower hF.chi_sub)
  refine ⟨le_trans ?_ m1, m2.trans ?_, h2.trans ?_⟩
  · have h3 : C * (3 + C) ^ 2 ≤ a + b := by
      have : 0 ≤ C * (3 + C) := by positivity
      linarith
    linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ε)]
  · linarith [mul_nonneg hb0.le h0.le]
  · have h4 : 1 + b * ε ≤ 1 + (a + b) * ε := by linarith [mul_nonneg ha0.le h0.le]
    gcongr

end Phi44Eps.Proofs
