module

public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import Mathlib.Analysis.Real.Pi.Bounds
import KPZ.Proofs.Sec09a.Box.Density
import KPZ.Proofs.Sec09a.Box.Join
import KPZ.Proofs.Sec09a.Box.Maximum
import KPZ.Proofs.Sec09a.Box.Slabs
import KPZ.Proofs.Sec09a.Box.Tails
import KPZ.Proofs.Sec08.Rough.Height

/-!
# Lemma 9.4: the bound (9.4)

Proof of Lemma 9.4. Cuts at `-t, 0, t, 2t` (the paper's `0, t, 2t, 3t`
shifted by `t`), the middle noise on `[0,t]`, the ends `2c₁ - c₂` and `2c₂ - c₁` on the line through
the centres (`Density.lean`), the join (8.14) of Lemma 8.7 (`Join.lean`), the first term of a
dense sequence of the squares at which `𝔉_{0,t}` exceeds the level in place of the maximiser
(`Maximum.lean`), and the lower tail of `𝔉_t` from Lemma 8.2 (`Tails.lean`).

`KPZ.threefoldMax_of`: `Deficit` is not used (`Â(t) ≤ C₀B` bounds the deficit from above, which is
what the lower tail needs).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ

open Box

private theorem log_density_ge {t B C₀ : ℝ} (ht : 0 < t) (hB : 1 ≤ B)
    (hlog : Real.log t ≤ C₀ * B) :
    -(16 + 2 * C₀) * B ≤ Real.log (3 * ((2 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(3 * B / 2))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi < 4 := Real.pi_lt_four
  have hx : 0 < 2 * Real.pi * t := by positivity
  have h1 : Real.log (3 * ((2 * Real.pi * t) ^ 2)⁻¹ * Real.exp (-(3 * B / 2))) =
      Real.log 3 - 2 * (Real.log (2 * Real.pi) + Real.log t) - 3 * B / 2 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num)
      (by positivity), Real.log_inv, Real.log_pow, Real.log_mul (by positivity) ht.ne',
      Real.log_exp]
    push_cast
    ring
  have h2 : Real.log (2 * Real.pi) ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi)
    linarith only [this, hpi2]
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [h1]
  linarith only [h2, h3, hlog, hB]

/-- **Lemma 9.4, the bound (9.4).** -/
public theorem threefoldMax_of (h2 : CutsJoins.partBounds.Stmt)
    (h3 : ConcavityTails.partHeight.Stmt) : ThreefoldMax.Stmt := by
  intro η Cw hCw C₀ hC₀
  obtain ⟨CX, hCX, hX⟩ := xi_tail h2 η hCw
  obtain ⟨Ch, ch, K₀, hCh, hch, hK₀, hT⟩ := height_tails h3
  set C₁ : ℝ := 2 * (1 + K₀) * C₀ + 2 * C₀ + 17 with hC₁
  have hC₁pos : 0 < C₁ := by positivity
  refine ⟨max C₁ (2 * CX), lt_max_of_lt_left hC₁pos, ?_⟩
  intro Ω _ P _ ξ hξ d v hw t B ht hB hhat c₁ c₂ a₁ a₂ ha₁ ha₁' ha₂ ha₂' u hu
  have hd := hw.d_pos
  have hv := hw.v_pos
  have ht2 : 2 ≤ t := by linarith only [ht]
  have ht0 : 0 < t := by linarith only [ht2]
  set γ := velocity η d v P ξ with hγ
  set M := meanHeight η d v P ξ t with hM
  set A := twoEndedGrowthSize η d v P ξ t with hA
  have hA1 : 1 ≤ A := by
    rw [hA, twoEndedGrowthSize]; linarith only [Real.sqrt_nonneg (ProbabilityTheory.variance
      (twoEndedHeight η d v ξ 0 t 0 0) P)]
  have hhat' : max A (1 + (γ * t - M)) + Real.log t ≤ C₀ * B := hhat
  have hA2 : A + Real.log t ≤ C₀ * B := le_trans (by gcongr; exact le_max_left _ _) hhat'
  have hD2 : 1 + (γ * t - M) + Real.log t ≤ C₀ * B :=
    le_trans (by gcongr; exact le_max_right _ _) hhat'
  have hlog : Real.log t ≤ C₀ * B := by linarith only [hA1, hA2]
  set ℓ : ℝ := γ * t - (1 + K₀) * C₀ * B with hℓ
  -- the lower tail of `𝔉_t`
  obtain ⟨-, hlowT⟩ := hT η d v hd hv Ω P ξ hξ t (by linarith only [ht])
  have hlowT' : 15 / 16 ≤ P.real {ω | M - K₀ * A ≤ twoEndedHeight η d v ξ 0 t 0 0 ω} := hlowT
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith only [ht2])
  have hlowP : P {ω | twoEndedHeight η d v ξ 0 t 0 0 ω < ℓ} ≤ 1 / 16 := by
    have hmeas : MeasurableSet {ω | M - K₀ * A ≤ twoEndedHeight η d v ξ 0 t 0 0 ω} :=
      measurableSet_le measurable_const (KPZ.Rough.measurable_height hd hv.le (by simp)
         hξ.toIsWhiteNoise (by linarith only [ht2]) 0 0)
    have hsub : {ω | twoEndedHeight η d v ξ 0 t 0 0 ω < ℓ} ⊆
        {ω | M - K₀ * A ≤ twoEndedHeight η d v ξ 0 t 0 0 ω}ᶜ := by
      intro ω (hω : twoEndedHeight η d v ξ 0 t 0 0 ω < ℓ)
      show ¬ (M - K₀ * A ≤ twoEndedHeight η d v ξ 0 t 0 0 ω)
      have : ℓ ≤ M - K₀ * A := by
        have : K₀ * A ≤ K₀ * (C₀ * B) := by
          refine mul_le_mul_of_nonneg_left ?_ hK₀.le
          linarith only [hA2, hlt0]
        rw [hℓ]
        linarith only [this, hD2, hlt0]
      exact not_le.mpr (hω.trans_le this)
    have h1 : P.real {ω | twoEndedHeight η d v ξ 0 t 0 0 ω < ℓ} ≤ 1 / 16 := by
      have := measureReal_mono hsub (measure_ne_top P _)
      rw [probReal_compl_eq_one_sub hmeas] at this
      linarith only [this, hlowT']
    calc P {ω | twoEndedHeight η d v ξ 0 t 0 0 ω < ℓ}
        = ENNReal.ofReal (P.real {ω | twoEndedHeight η d v ξ 0 t 0 0 ω < ℓ}) :=
          (ofReal_measureReal (measure_ne_top P _)).symm
      _ ≤ ENNReal.ofReal (1 / 16) := ENNReal.ofReal_le_ofReal h1
      _ = 1 / 16 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  -- the maximum and the two outer heights
  set Lv : ℝ := γ * t + C₁ * B + 2 * u with hLv
  obtain ⟨e, he, hmax⟩ := maximum_outer (η := η) (d := d) (v := v) hd hv hξ ht2 c₁ c₂ ha₁ ha₂
    Lv ℓ hlowP
  -- the join
  have hjoin := join_three (η := η) (d := d) (v := v) hd hv hξ ht2 (startPoint c₁ c₂)
    (endPoint c₁ c₂)
  set Gs : Set Ω := {ω | 3 * γ * t + u <
    twoEndedHeight η d v ξ (-t) (2 * t) (startPoint c₁ c₂) (endPoint c₁ c₂) ω} with hGs
  set Bad : Set Ω := {ω | u < |logXi η d v ξ t (startPoint c₁ c₂) (endPoint c₁ c₂) ω|} with hBad
  have hae : {ω | ∃ m, Lv < twoEndedHeight η d v ξ 0 t (e m).1 (e m).2 ω ∧
          ℓ ≤ twoEndedHeight η d v ξ (-t) 0 (startPoint c₁ c₂) (e m).1 ω ∧
          ℓ ≤ twoEndedHeight η d v ξ t (2 * t) (e m).2 (endPoint c₁ c₂) ω} ≤ᵐ[P] Gs ∪ Bad := by
    filter_upwards [hjoin] with ω hω hmem
    obtain ⟨m, h1, h2', h3'⟩ := hmem
    by_cases hb : u < |logXi η d v ξ t (startPoint c₁ c₂) (endPoint c₁ c₂) ω|
    · exact Or.inr hb
    · refine Or.inl ?_
      have hXi : -u ≤ logXi η d v ξ t (startPoint c₁ c₂) (endPoint c₁ c₂) ω :=
        (abs_le.1 (not_lt.1 hb)).1
      have hq := box_density_ge (t := t) (B := B) ht0 (by linarith only [hB])
        (he m).1 (he m).2 ha₁' ha₂'
      have hq' := log_density_ge ht0 hB hlog
      have hq'' := Real.log_le_log (by positivity) hq
      have := hω (e m).1 (e m).2
      show 3 * γ * t + u < _
      have h4 : C₁ * B = (2 * (1 + K₀) * C₀ + 2 * C₀ + 17) * B := by rw [hC₁]
      linarith only [h1, h2', h3', hXi, hq', hq'', this, h4, hℓ, hLv, hB]
  have hxi := (hX hw Ω P ξ hξ ht2 (startPoint c₁ c₂) (endPoint c₁ c₂) u hu)
  have hGeq : P Gs = P {ω | 3 * γ * t + u < twoEndedHeight η d v ξ 0 (3 * t) 0 0 ω} := by
    have := height_event_law (η := η) (d := d) (v := v) hd hv.le (le_top : ENNReal.ofReal d ≤ ⊤)
      hξ.toIsWhiteNoise (s := -t) (t := 2 * t) (by linarith only [ht2]) (startPoint c₁ c₂)
      (endPoint c₁ c₂) (S := Set.Ioi (3 * γ * t + u)) measurableSet_Ioi
    rw [show 2 * t - -t = 3 * t by ring] at this
    exact this
  have hseven : ENNReal.ofReal (7 / 8) = (7 / 8 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have key : ENNReal.ofReal (7 / 8) * P {ω | ∃ x ∈ closedSquare c₁ a₁, ∃ y ∈ closedSquare c₂ a₂,
      Lv < twoEndedHeight η d v ξ 0 t x y ω} ≤
      P {ω | 3 * γ * t + u < twoEndedHeight η d v ξ 0 (3 * t) 0 0 ω} +
        ENNReal.ofReal (CX * 2 * Real.exp (-u / 2)) := by
    rw [hseven]
    calc _ ≤ _ := hmax
      _ ≤ P (Gs ∪ Bad) := measure_mono_ae hae
      _ ≤ P Gs + P Bad := measure_union_le _ _
      _ ≤ _ := add_le_add (le_of_eq hGeq) hxi
  have hsubE : {ω | ∃ x ∈ closedSquare c₁ a₁, ∃ y ∈ closedSquare c₂ a₂,
      γ * t + max C₁ (2 * CX) * B + 2 * u < twoEndedHeight η d v ξ 0 t x y ω} ⊆
      {ω | ∃ x ∈ closedSquare c₁ a₁, ∃ y ∈ closedSquare c₂ a₂,
        Lv < twoEndedHeight η d v ξ 0 t x y ω} := by
    rintro ω ⟨x, hx, y, hy, h⟩
    refine ⟨x, hx, y, hy, lt_of_le_of_lt ?_ h⟩
    have : C₁ * B ≤ max C₁ (2 * CX) * B :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hB)
    rw [hLv]; linarith only [this]
  have h1 := measureReal_mono hsubE (measure_ne_top P _)
  have h2' := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨measure_ne_top P _, ENNReal.ofReal_ne_top⟩) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity)] at h2'
  have h3' : CX * 2 * Real.exp (-u / 2) ≤ max C₁ (2 * CX) * Real.exp (-u / 2) :=
    mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact le_max_right _ _) (Real.exp_pos _).le
  change 7 / 8 * (P _).toReal ≤ (P _).toReal + _
  change 7 / 8 * (P _).toReal ≤ (P _).toReal + CX * 2 * Real.exp (-u / 2) at h2'
  change (P _).toReal ≤ (P _).toReal at h1
  linarith only [h1, h2', h3']

end KPZ
