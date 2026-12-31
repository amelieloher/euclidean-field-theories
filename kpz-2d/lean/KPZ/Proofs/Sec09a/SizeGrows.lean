module

public import KPZ.Statements.Sec09a.Levels
public import KPZ.Statements.Sec09a.Lower
import KPZ.Proofs.Sec09a.SizeGrows.Exclude
import KPZ.Proofs.Sec09a.SizeGrows.Scales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 9.17: why the size grows

After excluding levels, the contrapositive of Lemma 9.13 provides an integer
ratio maximum near half the observation time. The real-time comparison and
Lemma 9.16 then give (9.19) and the proposition
(Step 2 of the proof of Proposition 9.17).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

open SizeGrowsProof

private theorem late_maximum (hroom : RoomForAttempts.Stmt) (htrial : OneAttempt.Stmt)
    (hcap : LevelCap.Stmt) (hflat : LongFlatRanges.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ δ α tmin : ℝ, 0 < δ ∧ δ < 1 / 100 ∧ 0 < α ∧ α < 1 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
        ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ t : ℝ, tmin ≤ t →
          ∃ j : ℕ, IsRatioMax η d v P ξ δ j t ∧ α * t ≤ j := by
  obtain ⟨ε, hε, hε1, hno⟩ := exclude_level hroom htrial hcap η Cw hCw
  by_contra hbad
  push Not at hbad
  have h := hflat η Cw hCw (fun δ hδ hδ' α hα hα' tmin => by
    obtain ⟨Ω, hΩ, P, hP, ξ, hξ, d, v, hw, t, ht, hj⟩ := hbad δ α tmin hδ hδ' hα hα'
    exact ⟨Ω, hΩ, P, hP, ξ, hξ, d, v, hw, t, ht, hj⟩) ε hε hε1
  obtain ⟨Ω, _, P, _, ξ, hξ, d, v, N, s, a, b, ℓ, hlev⟩ := h
  exact hno Ω P ξ hξ d v N s a b ℓ hlev

/-- Proposition 9.17 and the enlarged size bound (9.19). -/
theorem sizeGrows_of (h1 : KPZ.RoomForAttempts.Stmt) (h2 : KPZ.OneAttempt.Stmt)
    (h3 : KPZ.LevelCap.Stmt) (h4 : KPZ.LongFlatRanges.Stmt) (h5 : KPZ.AfterNewMax.Stmt) : KPZ.SizeGrows.Stmt := by
  intro η Cw hCw
  obtain ⟨δ, α, tmin, hδ, hδ', hα, _hα', hlate⟩ := late_maximum h1 h2 h3 h4 η Cw hCw
  obtain ⟨c₀, s₀, hc₀, hafter⟩ := h5 η Cw hCw δ hδ hδ'
  obtain ⟨D, K, hD, hK, hbounds⟩ := hat_size_bounds η Cw hCw
  let T₀ := max 16 (max (2 * tmin) (2 * s₀ / α))
  have hT₀ : 16 ≤ T₀ := le_max_left _ _
  have hT₀0 : 0 < T₀ := by linarith only [hT₀]
  let J := 12 * K + D * (1 + 2 * D + 6 * K)
  let C₁ := J * ((2 / α) ^ δ / c₀)
  let C₂ := K * T₀ * (T₀ / 2) ^ δ
  let C := max C₁ C₂
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨δ, C⁻¹, C, hδ, hδ', inv_pos.mpr hC, hC, ?_⟩
  intro Ω _ P _ ξ hξ d v hw S T hS hST
  let A := twoEndedGrowthSize η d v P ξ
  let F := hatGrowthSize η d v P ξ
  have hA (t : ℝ) : 1 ≤ A t := size_one_le η d v P ξ t
  have hF (t : ℝ) : 1 ≤ F t := hat_size_one_le η d v P ξ t
  have hS0 : 0 < S := by linarith only [hS]
  have hT0 := hS0.trans_le hST
  have hquot : 0 < S / T := div_pos hS0 hT0
  have hδle : δ ≤ 1 := by linarith only [hδ']
  obtain ⟨hlin, hadd⟩ := hbounds Ω P ξ hξ d v hw
  have hmain : F S ≤ C * A T * (S / T) ^ δ := by
    by_cases hT : T₀ ≤ T
    · have hT16 := hT₀.trans hT
      have htmin : tmin ≤ T / 2 := by
        have hh : 2 * tmin ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
        linarith only [hh, hT]
      obtain ⟨m, hm, hlam⟩ := hlate Ω P ξ hξ d v hw (T / 2) htmin
      obtain ⟨hm4, hmT, hmmax⟩ := hm
      have hms : s₀ ≤ (m : ℝ) := by
        have hh : 2 * s₀ / α ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
        have hl := (div_le_iff₀ hα).1 hh
        linarith only [hl, hlam]
      have hnew : IsRatioMax η d v P ξ δ m m :=
        ⟨hm4, le_rfl, fun j hj hjm => hmmax j hj (hjm.trans hmT)⟩
      have ha := hafter Ω P ξ hξ d v hw m hms hnew T (by linarith only [hmT])
      have hM0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      let R := F m / (m : ℝ) ^ δ
      let B := R * S ^ δ
      have hR : 0 < R := div_pos ((by norm_num : (0 : ℝ) < 1).trans_le (hF m)) (by positivity)
      have h4 : 1 ≤ R * (4 : ℝ) ^ δ :=
        (hF 4).trans (by
          apply (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) δ)).1
          exact hmmax 4 le_rfl (by linarith only [hT16]))
      have h4' : (4 : ℝ) ^ δ ≤ 2 * S ^ δ := by
        have h₂ : (2 : ℝ) ^ δ ≤ 2 := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδle
        have hS₂ : (2 : ℝ) ^ δ ≤ S ^ δ :=
          Real.rpow_le_rpow (by norm_num) hS hδ.le
        calc
          _ = (2 : ℝ) ^ δ * (2 : ℝ) ^ δ := by
            rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          _ ≤ _ := mul_le_mul h₂ hS₂ (by positivity) (by norm_num)
      have hB : 1 / 2 ≤ B := by
        have hh := h4.trans (mul_le_mul_of_nonneg_left h4' hR.le)
        dsimp only [B]
        linarith only [hh]
      have hj (j : ℕ) (hj : 4 ≤ j) (hjT : (j : ℝ) ≤ T / 2) (hjS : (j : ℝ) ≤ S) :
          F j ≤ B := by
        have hRj : F j ≤ R * (j : ℝ) ^ δ :=
          (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) δ)).1 (hmmax j hj hjT)
        exact hRj.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hjS hδ.le) hR.le)
      have hmRatio : T / (m : ℝ) ≤ 2 / α := by
        rw [div_le_div_iff₀ hM0 hα]
        linarith only [hlam]
      have hprod : (S / (m : ℝ)) ^ δ = (T / (m : ℝ)) ^ δ * (S / T) ^ δ := by
        rw [← Real.mul_rpow (div_nonneg hT0.le hM0.le) hquot.le]
        congr 1
        field_simp
      have hB' : B ≤ ((2 / α) ^ δ / c₀) * A T * (S / T) ^ δ := by
        have hFm : F m ≤ A T / c₀ := (le_div_iff₀ hc₀).2 (by simpa only [mul_comm] using ha)
        calc
          _ = F m * (S / (m : ℝ)) ^ δ := by
            rw [Real.div_rpow hS0.le hM0.le]
            dsimp only [B, R]
            ring
          _ = F m * ((T / (m : ℝ)) ^ δ * (S / T) ^ δ) := by rw [hprod]
          _ ≤ (A T / c₀) * ((2 / α) ^ δ * (S / T) ^ δ) :=
            mul_le_mul hFm (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (div_nonneg hT0.le hM0.le) hmRatio hδ.le) (by positivity))
              (by positivity) (div_nonneg (by linarith only [hA T]) hc₀.le)
          _ = _ := by ring
      calc
        F S ≤ J * B := size_at_earlier_time hD hK hB hS hST hT16 hlin hadd hj
        _ ≤ C₁ * A T * (S / T) ^ δ := by
          dsimp only [C₁]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hB' hJ.le
        _ ≤ C * A T * (S / T) ^ δ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hA T])) (by positivity)
    · have hTle := (lt_of_not_ge hT).le
      have hTS : T / S ≤ T₀ / 2 := by
        rw [div_le_div_iff₀ hS0 (by norm_num : (0 : ℝ) < 2)]
        have hh := mul_le_mul_of_nonneg_left hS hT₀0.le
        linarith only [hh, hTle]
      have hprod : (T / S) ^ δ * (S / T) ^ δ = 1 := by
        rw [← Real.mul_rpow (div_nonneg hT0.le hS0.le) hquot.le]
        rw [show (T / S) * (S / T) = 1 by field_simp, Real.one_rpow]
      have hpow : 1 ≤ (T₀ / 2) ^ δ * (S / T) ^ δ := hprod ▸
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (div_nonneg hT0.le hS0.le) hTS hδ.le) (by positivity)
      calc
        F S ≤ K * T₀ := (hlin S hS).trans (mul_le_mul_of_nonneg_left (hST.trans hTle) hK.le)
        _ ≤ C₂ * A T * (S / T) ^ δ := by
          have h := mul_le_mul hpow (hA T) (by norm_num) (by positivity)
          dsimp only [C₂]
          convert mul_le_mul_of_nonneg_left h (show 0 ≤ K * T₀ by positivity) using 1 <;> ring
        _ ≤ C * A T * (S / T) ^ δ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hA T])) (by positivity)
  refine ⟨?_, hmain⟩
  have hAS : 0 < A S := (by norm_num : (0 : ℝ) < 1).trans_le (hA S)
  have hprod : (T / S) ^ δ * (S / T) ^ δ = 1 := by
    rw [← Real.mul_rpow (div_nonneg hT0.le hS0.le) hquot.le]
    rw [show (T / S) * (S / T) = 1 by field_simp, Real.one_rpow]
  have h1' : A S ≤ C * A T * (S / T) ^ δ := (le_max_left _ _).trans hmain
  have h2' := mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg (div_nonneg hT0.le hS0.le) δ)
  rw [mul_assoc (C * A T), mul_comm ((S / T) ^ δ), hprod, mul_one] at h2'
  apply (le_div_iff₀ hAS).2
  calc
    _ = C⁻¹ * (A S * (T / S) ^ δ) := by ring
    _ ≤ C⁻¹ * (C * A T) := mul_le_mul_of_nonneg_left h2' (inv_nonneg.mpr hC.le)
    _ = A T := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

end KPZ
