module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.StepObjects
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepCCont.Quartic
import Phi44.Proofs.S8a.StepCCont.Bounds
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Tactic.Ring

/-! # The fitted quartic remainder and its scale (paper lines 2100 and 2105) -/

open Real Matrix

namespace Phi44.Proofs

public theorem stepCCont_pointwise_quartic {b m N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} {ν ν' gm g' t t' ρ' A a K' Cs Cq Cg : ℝ}
    (hb : 3 ≤ b) (hρ' : 0 < ρ') (hν : ν ∈ Set.Icc (1 / 2) 2)
    (ht' : t' ∈ Set.Ioc 0 1) (htEq : t' = (b : ℝ)^2 * t)
    (hgm : 0 < gm) (hgm1 : gm ≤ 1) (hag : a ≤ A * gm)
    (hKgm : K' * gm ≤ 1) (hpK' : 0 < K') (hCs : 0 < Cs) (hCg : 0 < Cg) (hCq : 0 < Cq) :
    let ρ2 := 2 * ρ'
    let P := quarticProfile b (m + 1) N ν t'
    let Nm := stepN b m N ν t
    let Bβ := 81 * Cs * convexExpMass ρ2 ^ 4
    let H' := rgStep b N H
    (∀ xs, |Nm xs| + |P xs| ≤ Cs * env ρ2 1 xs) →
    tensorTotal P = ((1 + t' * tau b (m + 1))⁻¹)^4 →
    (∀ xs, |contractJ b m N ν t (coordF4 b m (b * N) t H ν gm) xs| ≤
      (1 / 32) * (K' * gm^2) * env ρ2 1 xs) →
    (∀ xs, |coordF4 b (m + 1) N t' H' ν' g' xs -
      contractJ b m N ν t (coordF4 b m (b * N) t H ν gm) xs -
      ν^4 * gm^2 * (Nm xs - tensorTotal Nm / tensorTotal P * P xs)| ≤
        Cq * (K' * gm^3 + a * gm) * env ρ' 1 xs) →
    |g' - (gm - betaCoef b m N ν t * gm^2)| ≤ Cg * (gm^3 + a * gm) →
    10 * (Bβ + Cg * (1 + A)) * gm ≤ 1 →
    16 * Cs * (1 + Bβ) + Cq * (1 + A) ≤ K' / 32 →
    (9 / 10 * gm ≤ g') ∧ (g' ≤ 2 * gm) ∧
      ∀ xs, |coordF4 b (m + 1) N t' H' ν' g' xs| ≤
        (1 / 2) * (K' * gm^2) * env ρ' 1 xs := by
  intro ρ2 P Nm Bβ H' hNP hPtot h4trans hq4 hgStep hGsmall hR4sm
  have hρ2 : 0 < ρ2 := by dsimp [ρ2]; positivity
  let R4c := 16 * Cs * (1 + Bβ) + Cq * (1 + A)
  have hDlow : (1 / 3 : ℝ) ≤ (1 + t' * tau b (m + 1))⁻¹ := by
    obtain ⟨hl, hh⟩ := tau_mem_Icc hb (m + 1)
    have htT := mul_le_mul ht'.2 hh hl (by norm_num : (0 : ℝ) ≤ 1)
    have h3 : 1 + t' * tau b (m + 1) ≤ 3 := by linarith only [htT]
    rw [one_div]
    exact inv_anti₀ (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht'.1.le hl)) h3
  have hPlow : (1 / 81 : ℝ) ≤ tensorTotal P := by
    rw [hPtot]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hDlow 4
    norm_num at h ⊢
    exact h
  have hPpos : 0 < tensorTotal P := (by norm_num : (0 : ℝ) < 1 / 81).trans_le hPlow
  have hNabs (xs : Fin 4 → TorusSite N) : |Nm xs| ≤ Cs * env ρ2 1 xs :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hNP xs)
  have hPabs (xs : Fin 4 → TorusSite N) : |P xs| ≤ Cs * env ρ2 1 xs :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hNP xs)
  have hBβ : 0 ≤ Bβ := by dsimp [Bβ]; positivity
  have hqtotal : |tensorTotal Nm / tensorTotal P| ≤ Bβ := by
    rw [abs_div, abs_of_pos hPpos, div_le_iff₀ hPpos]
    calc
      _ ≤ Cs * convexExpMass ρ2 ^ 4 := stepCCont_tensorTotal_bound hρ2 hCs.le Nm hNabs
      _ = Bβ * (1 / 81) := by dsimp [Bβ, ρ2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPlow hBβ
  have hνabs : |ν| ≤ 2 := abs_le.mpr ⟨by linarith only [hν.1], hν.2⟩
  have hbβ : |betaCoef b m N ν t| ≤ Bβ := by
    have hq : |-(ν^2 / 6)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) hνabs 2
      rw [sq_abs] at hh
      linarith only [hh]
    have he : betaCoef b m N ν t = -(ν^2 / 6) * (tensorTotal Nm / tensorTotal P) := by
      dsimp [betaCoef, Nm, P]
      rw [htEq, mul_div_assoc]
    rw [he, abs_mul]
    exact (mul_le_mul hq hqtotal (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hGclose : |g' - gm| ≤ (Bβ + Cg * (1 + A)) * gm^2 := by
    have hh1 : gm^3 + a * gm ≤ (1 + A) * gm^2 := by
      have hh2 := mul_le_mul_of_nonneg_right hgm1 (sq_nonneg gm)
      have hh3 := mul_le_mul_of_nonneg_right hag hgm.le
      nlinarith only [hh2, hh3]
    rw [show g' - gm = (g' - (gm - betaCoef b m N ν t * gm^2)) - betaCoef b m N ν t * gm^2 by ring]
    refine (abs_sub _ _).trans ?_
    have h := hgStep.trans (mul_le_mul_of_nonneg_left hh1 hCg.le)
    rw [abs_mul, abs_of_nonneg (sq_nonneg gm)]
    exact (add_le_add h (mul_le_mul_of_nonneg_right hbβ (sq_nonneg gm))).trans_eq (by ring)
  have hGδ : |g' - gm| ≤ gm / 10 := by
    refine hGclose.trans ?_
    have hh : 10 * (Bβ + Cg * (1 + A)) * gm ≤ 1 := hGsmall
    nlinarith only [mul_le_mul_of_nonneg_right hh hgm.le]
  have hgLow : 9 / 10 * gm ≤ g' := by linarith only [(abs_le.mp hGδ).1]
  have hgUpper : g' ≤ 2 * gm := by linarith only [(abs_le.mp hGδ).2, hgm.le]
  have h4final xs : |coordF4 b (m + 1) N t' H' ν' g' xs| ≤
      (1 / 2) * (K' * gm^2) * env ρ' 1 xs := by
    let en := env ρ' (1 : TorusField N) xs
    let L := coordF4 b (m + 1) N t' H' ν' g' xs
    let X := contractJ b m N ν t (coordF4 b m (b * N) t H ν gm) xs
    let Y := ν^4 * gm^2 * (Nm xs - tensorTotal Nm / tensorTotal P * P xs)
    have hEn : 0 ≤ en := stepCCont_env_nonneg _
    have hMono : env ρ2 1 xs ≤ en :=
      stepCCont_env_mono xs (by dsimp [ρ2]; linarith only [hρ'.le])
    have hX : |X| ≤ (1 / 32) * (K' * gm^2) * en :=
      (h4trans xs).trans (mul_le_mul_of_nonneg_left hMono (by positivity))
    have hY : |Y| ≤ 16 * Cs * (1 + Bβ) * gm^2 * en := by
      have hν4 := pow_le_pow_left₀ (abs_nonneg ν) hνabs 4
      rw [pow_abs, abs_of_nonneg (by positivity : 0 ≤ ν^4)] at hν4
      norm_num at hν4
      dsimp [Y]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ν^4 * gm^2)]
      have hN : |Nm xs| ≤ Cs * en := (hNabs xs).trans (mul_le_mul_of_nonneg_left hMono hCs.le)
      have hP : |P xs| ≤ Cs * en := (hPabs xs).trans (mul_le_mul_of_nonneg_left hMono hCs.le)
      have hQ : |tensorTotal Nm / tensorTotal P * P xs| ≤ Bβ * (Cs * en) := by
        rw [abs_mul]
        exact mul_le_mul hqtotal hP (abs_nonneg _) hBβ
      calc
        _ ≤ (16 * gm^2) * (Cs * en + Bβ * (Cs * en)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hν4 (sq_nonneg gm))
            ((abs_sub _ _).trans (add_le_add hN hQ)) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hE4 : |L - X - Y| ≤ Cq * (1 + A) * gm^2 * en := by
      have hh : |L - X - Y| ≤ Cq * (K' * gm^3 + a * gm) * en := hq4 xs
      have hh1 := mul_le_mul_of_nonneg_right hKgm (sq_nonneg gm)
      have hh2 := mul_le_mul_of_nonneg_right hag hgm.le
      have hh3 : K' * gm^3 + a * gm ≤ (1 + A) * gm^2 := by nlinarith only [hh1, hh2]
      calc
        _ ≤ Cq * (K' * gm^3 + a * gm) * en := hh
        _ ≤ Cq * ((1 + A) * gm^2) * en :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh3 hCq.le) hEn
        _ = _ := by ring
    change |L| ≤ _
    rw [show L = X + Y + (L - X - Y) by ring]
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hX hY)) hE4) |>.trans ?_
    have hh : R4c * gm^2 * en ≤ (1 / 32) * (K' * gm^2) * en := by
      convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR4sm (sq_nonneg gm)) hEn using 1
      ring
    calc
      _ = (1 / 32) * (K' * gm^2) * en + R4c * gm^2 * en := by
        change _ = _ + (16 * Cs * (1 + Bβ) + Cq * (1 + A)) * gm^2 * en
        ring
      _ ≤ (1 / 2) * (K' * gm^2) * en := by
        linarith only [hh, show 0 ≤ K' * gm^2 * en by positivity]
  exact ⟨hgLow, hgUpper, h4final⟩

end Phi44.Proofs
