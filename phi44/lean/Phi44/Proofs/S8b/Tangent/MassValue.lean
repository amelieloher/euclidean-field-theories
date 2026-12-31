module

public import Phi44.Statements.S8a.Reference
public import Phi44.Proofs.S8b.Tangent.Green
public import Phi44.Proofs.S8b.Tangent.Site
import Phi44.Proofs.S8b.Shoot.EntryScalars
import Phi44.Proofs.S8b.Shoot.EntryReference
import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The tuned bare mass to first order, paper lines 2389–2393. -/

namespace Phi44.Proofs

open Set
open scoped Matrix

private theorem tangent_log_term {t : ℝ} (ht : 0 < t) :
    t * Real.log (2 / t) ≤ 4 * Real.sqrt t := by
  have hh := Real.log_le_rpow_div (x := 2 / t) (ε := 1 / 2) (by positivity) (by norm_num)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)] at hh
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hs₀ : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h₂ : Real.sqrt 2 ≤ 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2,
      sq_nonneg (Real.sqrt 2 - 2)]
  calc
    _ ≤ t * (Real.sqrt 2 / Real.sqrt t / (1 / 2)) := mul_le_mul_of_nonneg_left hh ht.le
    _ = 2 * Real.sqrt 2 * Real.sqrt t := by
      have h := calc
        t * (Real.sqrt 2 / Real.sqrt t / (1 / 2)) =
            (t / Real.sqrt t) * (2 * Real.sqrt 2) := by ring
        _ = Real.sqrt t * (2 * Real.sqrt 2) := by
          rw [div_eq_iff hs₀.ne' |>.2 (by rw [← sq, hs])]
        _ = 2 * Real.sqrt 2 * Real.sqrt t := by ring
      exact h
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h₂ hs₀.le]

private theorem tangent_band_mass {l t g A : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 4))
    (hband : |l - bandCentre t| ≤ A * g) :
    |l| ≤ A * g + 2 * t := by
  have hp : (1 / 2 : ℝ) ≤ 1 - t / 64 := by linarith only [ht.2]
  have hpos : 0 < 1 - t / 64 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hp
  have hc : bandCentre t ≤ 2 * t := (div_le_iff₀ hpos).2 (by
    linarith only [mul_le_mul_of_nonneg_left hp
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.1.le)])
  have hcn : 0 ≤ bandCentre t := div_nonneg ht.1.le hpos.le
  calc
    |l| = |(l - bandCentre t) + bandCentre t| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le ..).trans (add_le_add hband (by rwa [abs_of_nonneg hcn]))

private theorem tangent_mass_scalar {l g t C V G A R e : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 4)) (hA : 0 ≤ A) (hV : 0 ≤ V) (hVC : V ≤ C)
    (hR : 0 ≤ R) (he : t ≤ e) (hL : l ∈ Ioo (-1 : ℝ) 1)
    (hband : |l - bandCentre t| ≤ A * g)
    (hsite : |(1 + l / 64)⁻¹ * l - t +
      3 * g * (((1 + l / 64)⁻¹) ^ 4 * V + ((1 + l / 64)⁻¹) ^ 3 / 64)| ≤ R * g ^ 2)
    (hcov : g * |V - (G - 1 / 64)| ≤ R * (g ^ 2 + e)) :
    |l + 3 * g * G| ≤ (1 + 4 * R + 4 * A ^ 2 + 16 + 3 * (15 * C + 7) * (A + 2)) * (g ^ 2 + e) := by
  let v := (1 + l / 64)⁻¹
  have hpos : 0 < 1 + l / 64 := by linarith only [hL.1]
  have hv : 0 < v := inv_pos.mpr hpos
  have hv₂ : v ≤ 2 := (inv_le_iff_one_le_mul₀ hpos).2 (by linarith only [hL.1])
  have hl := tangent_band_mass ht hband
  have hvid : v - 1 = -(v * l / 64) := by
    dsimp [v]
    field_simp [show 64 + l ≠ 0 by linarith only [hL.1]]
    ring
  have hvc : |v - 1| ≤ |l| := by
    rw [hvid, abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64), abs_mul, abs_of_pos hv]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64)]
    rw [mul_comm |l|]
    exact mul_le_mul_of_nonneg_right (hv₂.trans (by norm_num : (2 : ℝ) ≤ 64)) (abs_nonneg _)
  have hgvc : g * |v - 1| ≤ (A + 2) * (g ^ 2 + e) := by
    have hh := mul_le_mul_of_nonneg_left (hvc.trans hl) hg.le
    have hgt := mul_le_of_le_one_left ht.1.le hg₁
    nlinarith only [hh, hgt, he, mul_nonneg hA (ht.1.le.trans he), sq_nonneg g]
  have hv₃ : |v ^ 3 - 1| ≤ 7 * |v - 1| := by
    rw [show v ^ 3 - 1 = (v ^ 2 + v + 1) * (v - 1) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ v ^ 2 + v + 1)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [hv₂, pow_le_pow_left₀ hv.le hv₂ 2]) (abs_nonneg _)
  have hv₄ : |v ^ 4 - 1| ≤ 15 * |v - 1| := by
    rw [show v ^ 4 - 1 = (v ^ 3 + v ^ 2 + v + 1) * (v - 1) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ v ^ 3 + v ^ 2 + v + 1)]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith only [hv₂, pow_le_pow_left₀ hv.le hv₂ 2, pow_le_pow_left₀ hv.le hv₂ 3]) (abs_nonneg _)
  have hsq : l ^ 2 ≤ 2 * A ^ 2 * g ^ 2 + 8 * e := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at hh
    have ht₂ : t ^ 2 ≤ e := by
      rw [sq]
      exact (mul_le_of_le_one_left ht.1.le (ht.2.trans (by norm_num))).trans he
    nlinarith only [hh, ht₂, sq_nonneg (A * g - 2 * t)]
  have hmul : |l - v * l| ≤ (4 * A ^ 2 + 16) * (g ^ 2 + e) := by
    rw [show l - v * l = (1 - v) * l by ring, abs_mul, abs_sub_comm 1 v]
    refine (mul_le_mul_of_nonneg_right hvc (abs_nonneg _)).trans ?_
    rw [← pow_two, sq_abs]
    nlinarith only [hsq, mul_nonneg (sq_nonneg A) (ht.1.le.trans he), sq_nonneg g,
      mul_nonneg (sq_nonneg A) (sq_nonneg g), ht.1.le.trans he]
  have hshift : |3 * g * ((V + 1 / 64) - (v ^ 4 * V + v ^ 3 / 64))| ≤
      3 * (15 * C + 7) * (A + 2) * (g ^ 2 + e) := by
    rw [show V + 1 / 64 - (v ^ 4 * V + v ^ 3 / 64) =
      (1 - v ^ 4) * V + (1 - v ^ 3) / 64 by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * g)]
    have hh := abs_add_le ((1 - v ^ 4) * V) ((1 - v ^ 3) / 64)
    rw [abs_mul, abs_of_nonneg hV, abs_sub_comm 1 (v ^ 4), abs_div, abs_sub_comm 1 (v ^ 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 64)] at hh
    have h₄ := mul_le_mul hv₄ hVC hV (by positivity : 0 ≤ 15 * |v - 1|)
    have h₃ := (div_le_div_of_nonneg_right hv₃ (by norm_num : (0 : ℝ) ≤ 64)).trans
      (by linarith only [abs_nonneg (v - 1)] : 7 * |v - 1| / 64 ≤ 7 * |v - 1|)
    have hb : |(1 - v ^ 4) * V + (1 - v ^ 3) / 64| ≤ (15 * C + 7) * |v - 1| :=
      hh.trans ((add_le_add h₄ h₃).trans_eq (by ring))
    calc
      _ ≤ (3 * g) * ((15 * C + 7) * |v - 1|) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (3 * (15 * C + 7)) * (g * |v - 1|) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hgvc (by have := hV.trans hVC; positivity)).trans_eq (by ring)
  have hfinite : |3 * g * (G - (V + 1 / 64))| ≤ 3 * R * (g ^ 2 + e) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * g),
      show G - (V + 1 / 64) = -(V - (G - 1 / 64)) by ring, abs_neg, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hcov (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)
  let S := v * l - t + 3 * g * (v ^ 4 * V + v ^ 3 / 64)
  have hS : |S| ≤ R * (g ^ 2 + e) := hsite.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ht.1.le.trans he)) hR)
  have hdecomp : l + 3 * g * G = ((l - v * l) + S) +
      (t + (3 * g * ((V + 1 / 64) - (v ^ 4 * V + v ^ 3 / 64)) + 3 * g * (G - (V + 1 / 64)))) := by
    dsimp [S]
    ring
  rw [hdecomp]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hmul hS))
    ((abs_add_le ..).trans (add_le_add (show |t| ≤ g ^ 2 + e by
      rw [abs_of_pos ht.1]; exact he.trans (le_add_of_nonneg_left (sq_nonneg g)))
      ((abs_add_le ..).trans (add_le_add hshift hfinite))))) |>.trans_eq (by ring)

private theorem tangent_longline_error {g t ℓ N : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (ht : 0 < t)
    (hℓ : 0 < ℓ) (hN : ℓ ≤ N) (hmass : t ≤ (ℓ ^ 2)⁻¹) (hsize : 1 ≤ t * N ^ 2) :
    g * (1 / N + t * Real.log (2 / t) + 1 / (t * N ^ 4)) ≤ 6 * (g ^ 2 + (ℓ ^ 2)⁻¹) := by
  have hn := hℓ.trans_le hN
  have hNinv : 1 / N ≤ ℓ⁻¹ := by rw [one_div]; exact inv_anti₀ hℓ hN
  have hNinv₂ : (N ^ 2)⁻¹ ≤ (ℓ ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hℓ) (pow_le_pow_left₀ hℓ.le hN 2)
  have hsqrt : Real.sqrt t ≤ ℓ⁻¹ := by
    refine (Real.sqrt_le_sqrt hmass).trans_eq ?_
    rw [← inv_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (inv_nonneg.mpr hℓ.le)]
  have hzero : 1 / (t * N ^ 4) ≤ (N ^ 2)⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right hsize (sq_nonneg N)
    rw [one_mul, mul_assoc, ← pow_add] at hh
    simpa only [one_div] using inv_anti₀ (sq_pos_of_pos hn) hh
  have hc : g * ℓ⁻¹ ≤ g ^ 2 + (ℓ ^ 2)⁻¹ := by
    rw [← inv_pow]
    nlinarith only [sq_nonneg (g - ℓ⁻¹), sq_nonneg g, sq_nonneg (ℓ⁻¹)]
  calc
    _ ≤ g * (ℓ⁻¹ + 4 * ℓ⁻¹ + (ℓ ^ 2)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hNinv
        ((tangent_log_term ht).trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num))))
        (hzero.trans hNinv₂)) hg.le
    _ ≤ _ := by
      nlinarith only [hc, mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg ℓ)) hg₁, sq_nonneg g]

/-- At the first observation a tuned order-two wall bound, the site
expansion, and the long-line comparison give the bare mass expansion. -/
public theorem tangent_mass_value (hSymbols : ReferenceSymbols.Stmt)
    (hSite : FirstObservationPosterior.site.Stmt) (hGreen : LatticeGreenFunction.Stmt)
    {A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) :
    ∃ B > 0, ∀ {b N : ℕ} [NeZero b] [NeZero N] (_ : 3 ≤ b) (_ : Odd b) (_ : Even N)
      {l g t ℓ r G θ : ℝ}, 0 < g → g ≤ 1 → t ∈ Ioc 0 (1 / 4) →
      0 < ℓ → ℓ ≤ N → t ≤ (ℓ ^ 2)⁻¹ → 1 ≤ t * (N : ℝ) ^ 2 →
      A * g ≤ 1 / 4 → |l - bandCentre t| ≤ A * g →
      IsCoords b 0 N θ t (firstEnergy N l g) 1 r G → |r| ≤ W * g ^ 2 →
      |l + 3 * g * latticeGreen 0| ≤ B * (g ^ 2 + (ℓ ^ 2)⁻¹) := by
  obtain ⟨D, hD, hsite⟩ := tangent_site_average hSite
  obtain ⟨C, hC, hvar⟩ := shooting_refCov_zero_diag_bound
  obtain ⟨_, _, L, hL, hsymbol⟩ := hSymbols
  let R := D + W + 6 * L
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let B := 1 + 4 * R + 4 * A ^ 2 + 16 + 3 * (15 * C + 7) * (A + 2)
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro b N _ _ hb ho hN l g t ℓ r G θ hg hg₁ ht hℓ hℓN htℓ hsize hAg hband hcoords hr
  have ht₁ : t ∈ Ioc 0 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hν : (1 : ℝ) ∈ Icc (1 / 2) 2 := by constructor <;> norm_num
  have hband' : l ∈ Icc (bandCentre t - A * g) (bandCentre t + A * g) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hband
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hl := shooting_entry_band_inside ht.1.le ht.2 hAg hband'
  obtain ⟨hpos, hlong⟩ := (hsymbol b hb ho 0 1 hν).2.2.2.2 N hN t ht₁
  obtain ⟨hv, hvC⟩ := hvar b N 1 hν t ht₁ hsize 0
  have hlong₀ := hlong 0
  have hdist : torusDist (0 : TorusSite N) 0 = 0 := by
    simp [torusDist, cdist]
  rw [refZ4_torusLift_zero, tangent_refCovZ4_zero hGreen, hdist, add_zero, mul_one] at hlong₀
  have hlong₁ : g * |refCov b 0 N 1 t 0 0 - (latticeGreen 0 - 1 / 64)| ≤
      R * (g ^ 2 + (ℓ ^ 2)⁻¹) := by
    have h := mul_le_mul_of_nonneg_left hlong₀ hg.le
    rw [mul_left_comm g L] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (tangent_longline_error hg hg₁ ht.1 hℓ hℓN htℓ hsize)
      hL.le).trans (by
        dsimp only [R]
        nlinarith only [mul_nonneg (add_nonneg hD hW) (show 0 ≤ g ^ 2 + (ℓ ^ 2)⁻¹ by positivity)]))
  have hsite' := hsite b N l g t hl.1.le hg hg₁ ht₁ hsize hpos
  have he := hcoords.2.2.2.2.2.1
  rw [shooting_entry_coordB b N hl.1.le hg hg₁ ht.1,
    shooting_refInvDerivT_zero b N zero_lt_one ht.1] at he
  have hco : r = shootEntryAvg b N t g 2 l - t := by
    have h1 : matrixTotal (1 : Matrix (TorusSite N) (TorusSite N) ℝ) = 1 := by
      simp [matrixTotal, Matrix.one_apply]
    rw [h1] at he
    simpa [matrixTotal, Matrix.diagonal] using he
  let v := (1 + l / 64)⁻¹
  have hsite'' : |v * l - t + 3 * g * (v ^ 4 * refCov b 0 N 1 t 0 0 + v ^ 3 / 64)| ≤ R * g ^ 2 := by
    have he' : v * l - t + 3 * g * (v ^ 4 * refCov b 0 N 1 t 0 0 + v ^ 3 / 64) =
        r - (shootEntryAvg b N t g 2 l - v * l -
          3 * g * (v ^ 4 * refCov b 0 N 1 t 0 0 + v ^ 3 / 64)) := by
      rw [hco]
      ring
    rw [he']
    exact (abs_sub ..).trans ((add_le_add hr hsite').trans (by
      dsimp only [R]
      nlinarith only [mul_nonneg (show 0 ≤ 6 * L by positivity) (sq_nonneg g)]))
  exact tangent_mass_scalar hg hg₁ ht hA hv hvC hR htℓ hl hband hsite'' hlong₁

end Phi44.Proofs
