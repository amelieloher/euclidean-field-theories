module

public import KPZ.Statements.Sec10.Localisation
public import KPZ.Proofs.Sec10.Localisation.Versions
import KPZ.Proofs.Sec10.Localisation.Long
import KPZ.Proofs.Sec10.Localisation.Short
import KPZ.Proofs.Sec10.Localisation.Moment

/-! Proposition 10.5 and its moment corollary. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open LocalisationProof

private theorem scale_half_power {M p : ℝ} (hM : 0 < M) :
    (M / 2) ^ (-p) = 2 ^ p * M ^ (-p) := by
  rw [Real.div_rpow hM.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, mul_comm]

private theorem small_radius_tail {Ω : Type} [MeasurableSpace Ω] {L : Measure Ω}
    [IsProbabilityMeasure L] {M p : ℝ} (hM₀ : 0 < M) (hM : M ≤ 2) (hp : 0 ≤ p) (E : Set Ω) :
    L E ≤ ENNReal.ofReal (2 ^ p * M ^ (-p)) := by
  refine prob_le_one.trans ?_
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hM₀.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hM₀ _)]
  exact Real.rpow_le_rpow hM₀.le hM hp

public theorem stationaryPathLocalisation : StationaryPathLocalisation.Stmt := by
  intro η Cw hw₁
  obtain ⟨Kf, hKf, hFree⟩ := stationary_free_end η Cw hw₁
  obtain ⟨Kl, hKl, hLong⟩ := stationary_long_tail η Cw hw₁
  obtain ⟨Km, hKm, hMoment⟩ := stationary_endpoint_moment η Cw hw₁
  obtain ⟨B, hB, hShort⟩ := short_removal η Cw hw₁
  let K := max Km (max Kf Kl)
  have hKf' : Kf ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKl' : Kl ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKm' : Km ≤ K := le_max_left _ _
  refine ⟨K, hKm.trans hKm', ?_⟩
  intro p hp
  obtain ⟨Cf, hCf, hFreeP⟩ := hFree p hp
  obtain ⟨Cs, hCs, hFreeS⟩ := hFree (2 * p) (by linarith)
  obtain ⟨Cl, hCl, hLong⟩ := hLong p hp
  let C := (Cf * 2 ^ p + Cl) + B * Cs ^ (1 / 2 : ℝ) + 2 ^ p
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCl' : Cf * 2 ^ p + Cl ≤ C := by
    dsimp only [C]
    have h₁ : 0 ≤ B * Cs ^ (1 / 2 : ℝ) := by positivity
    have h₂ : 0 ≤ (2 : ℝ) ^ p := by positivity
    linarith
  have hCs' : B * Cs ^ (1 / 2 : ℝ) ≤ C := by
    dsimp only [C]
    have h₁ : 0 ≤ Cf * (2 : ℝ) ^ p := by positivity
    have h₂ : 0 ≤ (2 : ℝ) ^ p := by positivity
    linarith
  have hC₂ : (2 : ℝ) ^ p ≤ C := by
    dsimp only [C]
    have h₁ : 0 ≤ Cf * (2 : ℝ) ^ p := by positivity
    have h₂ : 0 ≤ B * Cs ^ (1 / 2 : ℝ) := by positivity
    linarith
  have hCf' : Cf ≤ C := by
    have h := mul_le_mul_of_nonneg_left (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2)
      (zero_le_one.trans hp)) hCf.le
    linarith
  refine ⟨C, hC, ?_⟩
  intro j hj
  obtain ⟨Cj, hCj, hMomentJ⟩ := hMoment p hp j hj
  refine ⟨Cj, hCj, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw μ hμ H hH hmap hind
  let r := growthRadius η d v P ξ
  have hSide (k : ℝ) (hk : k ≤ K) (s : ℝ) (hs : K * r s ≤ l.toReal) :
      k * r s ≤ l.toReal := (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _)).trans hs
  have hUpgrade {D z : ℝ} (hD : D ≤ C) (hz : 0 ≤ z) :
      ENNReal.ofReal (D * z) ≤ ENNReal.ofReal (C * z) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD hz)
  constructor
  · intro t b ht hb hside y
    let T := max (t + b) 2
    let R := r T
    obtain ⟨ν, hν, hνeq, hprob, htail⟩ :=
      hFreeP l hl₈ hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw μ hμ H hH hmap hind
        t b ht hb (hSide Kf hKf' T hside) y
    refine ⟨ν, hν, hνeq, hprob, ?_⟩
    let L := sampledLaw η d v Pl ξl (Icc 0 t) 0 (t + b) ν
    intro M hM
    have hM₀ := zero_lt_one.trans_le hM
    have hMp : 0 ≤ M ^ (-p) := Real.rpow_nonneg hM₀.le _
    let E := segmentExcursion 0 (t + b) (M * R) y
    change L (Prod.snd ⁻¹' E) ≤ ENNReal.ofReal (C * M ^ (-p))
    by_cases hsmall : M ≤ 2
    · exact (small_radius_tail hM₀ hsmall (zero_le_one.trans hp) _).trans (hUpgrade hC₂ hMp)
    by_cases ht₀ : t = 0
    · have h := htail M hM
      rw [ht₀] at h
      simpa only [E, L, R, T, r, ht₀] using h.trans (hUpgrade hCf' hMp)
    by_cases ht₂ : t ≤ 2
    · have htb : 1 ≤ t + b := by linarith
      obtain ⟨ν₀, hν₀, hν₀eq, _, hf⟩ :=
        hFreeS l hl₈ hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw μ hμ H hH hmap hind
          0 (t + b) le_rfl htb (by simpa only [zero_add] using hSide Kf hKf' T hside) y
      have hva : ∀ᵐ ω ∂Pl, ν ω = ν₀ ω := by
        filter_upwards [hνeq, hν₀eq] with ω hω hω'
        rw [hω, hω', zero_add]
      have hSame := sampledLaw_congr_ae η d v Pl ξl (Icc 0 0) 0 (t + b) ν ν₀ hva
      have hfree' : sampledLaw η d v Pl ξl (Icc 0 0) 0 (t + b) ν
          (Prod.snd ⁻¹' E) ≤ ENNReal.ofReal (Cs * M ^ (-(2 * p))) := by
        rw [hSame]
        simpa only [E, T, R, r, zero_add] using hf M hM
      have hrem := hShort hl₈ hlt hξl hw hμ hH hmap hind
        (lt_of_le_of_ne ht (Ne.symm ht₀)) ht₂ hb y ν hν hνeq E (measurable_segmentExcursion ..)
      have hh := (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hfree' (by norm_num : 0 ≤ (2 : ℝ)⁻¹))
        (show 0 ≤ ENNReal.ofReal B from zero_le))
      refine hrem.trans (hh.trans ?_)
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.mul_rpow hCs.le (Real.rpow_nonneg hM₀.le _), ← Real.rpow_mul hM₀.le,
        show -(2 * p) * (1 / 2) = -p by ring, ← ENNReal.ofReal_mul hB₀, ← mul_assoc]
      exact hUpgrade hCs' hMp
    · have hh := hLong l hl₈ hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw μ hμ H hH hmap hind
        t b (le_of_not_ge ht₂) hb (hSide Kl hKl' T hside) y ν hνeq M hM
      have hfree' : L (Prod.snd ⁻¹' segmentExcursion t (t + b) ((M * R) / 2) y) ≤
          ENNReal.ofReal ((Cf * 2 ^ p) * M ^ (-p)) := by
        have h := htail (M / 2) (by linarith)
        rw [scale_half_power hM₀, ← mul_assoc,
          show M / 2 * r T = (M * R) / 2 by dsimp only [R]; ring] at h
        exact h
      refine hh.trans ((add_le_add hfree' le_rfl).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
      exact hUpgrade hCl' hMp
  · intro b hb hside
    exact hMomentJ l hl₈ hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw μ hμ H hH hmap hind b hb
      (hSide Km hKm' (max b 2) hside)

end KPZ
