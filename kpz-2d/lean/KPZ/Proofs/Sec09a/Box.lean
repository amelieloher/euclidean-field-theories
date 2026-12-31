module

public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec08.Cuts
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.Box.Threefold
import KPZ.Proofs.Sec09a.Box.Tails
import KPZ.Proofs.Sec08.Rough.Height

/-!
# Lemma 9.4: boxes, from above

By (9.4) (`Box/Threefold.lean`,
`KPZ.threefoldMax_of`), `(7/8) P[M > γ̄t + CB + 2u] ≤ P[𝔉_{3t} > 3γ̄t + u] + Ce^{-u/2}`. Lemma
9.3 gives `E[𝔉_{3t}] ≤ 3γ̄t + C` and `A(3t) ≤ Â(3t) ≤ C Â(t) ≤ CB` (two applications of
`Â(s+t) ≤ C(Â(s) + Â(t))`), and the upper tail of `𝔉_{3t}` from Lemma 8.2 (`Box/Tails.lean`,
`ConcavityTails.partHeight`) bounds the right side by `Ce^{-cu/B}`. The case `z` small is trivial.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ

private theorem final_bound {CT CD Ch ch Λ B z A3 : ℝ} (hCT : 0 < CT) (hCD : 0 < CD)
    (hCh : 0 < Ch) (hch : 0 < ch) (hΛ : 0 < Λ) (hB : 1 ≤ B) (hz : CT + 2 * CD ≤ z)
    (hA1 : 1 ≤ A3) (hA3 : A3 ≤ Λ * B) :
    Ch * Real.exp (-(ch * ((z - CT) * B / 2 - CD) / A3)) +
        CT * Real.exp (-((z - CT) * B / 2) / 2) ≤
      (Ch * Real.exp (ch * CD / Λ) + CT) * Real.exp (min (ch / (2 * Λ)) (1 / 4) * CT) *
        Real.exp (-(min (ch / (2 * Λ)) (1 / 4) * z)) := by
  set cm := min (ch / (2 * Λ)) (1 / 4) with hcm
  have hcm1 : cm ≤ ch / (2 * Λ) := min_le_left _ _
  have hcm2 : cm ≤ 1 / 4 := min_le_right _ _
  set w := z - CT with hw
  have hwcd : 2 * CD ≤ w := by linarith only [hz, hw]
  have hw0 : 0 ≤ w := (mul_nonneg (by norm_num) hCD.le).trans hwcd
  have hwB : w ≤ w * B := le_mul_of_one_le_right hw0 hB
  have hu : CD ≤ w * B / 2 := by linarith only [hwcd, hwB]
  have hA0 : 0 < A3 := zero_lt_one.trans_le hA1
  have hexp : Real.exp (-(cm * z)) * Real.exp (cm * CT) = Real.exp (-(cm * w)) := by
    rw [← Real.exp_add, hw]; congr 1; ring
  have hmain : Real.exp (-(cm * w)) = Real.exp (cm * CT) * Real.exp (-(cm * z)) := by
    rw [← hexp]; ring
  -- first term
  have t1 : ch * ((w * B / 2 - CD) / (Λ * B)) ≤ ch * ((w * B / 2 - CD) / A3) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sub_nonneg.mpr hu) hA0 hA3) hch.le
  have t2 : ch * w / (2 * Λ) - ch * CD / Λ ≤ ch * ((w * B / 2 - CD) / (Λ * B)) := by
    have : ch * ((w * B / 2 - CD) / (Λ * B)) = ch * w / (2 * Λ) - ch * CD / (Λ * B) := by
      field_simp
    rw [this]
    have h2 : ch * CD / (Λ * B) ≤ ch * CD / Λ :=
      div_le_div_of_nonneg_left (mul_nonneg hch.le hCD.le) hΛ
        (le_mul_of_one_le_right hΛ.le hB)
    exact sub_le_sub_left h2 _
  have t3 : cm * w ≤ ch * w / (2 * Λ) := by
    have := mul_le_mul_of_nonneg_right hcm1 hw0
    calc cm * w ≤ ch / (2 * Λ) * w := this
      _ = ch * w / (2 * Λ) := by ring
  have e1 : Real.exp (-(ch * ((w * B / 2 - CD)) / A3)) ≤
      Real.exp (ch * CD / Λ) * Real.exp (-(cm * w)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : ch * (w * B / 2 - CD) / A3 = ch * ((w * B / 2 - CD) / A3) := by ring
    rw [this]
    linarith only [t1, t2, t3]
  -- second term
  have e2 : Real.exp (-(w * B / 2) / 2) ≤ Real.exp (-(cm * w)) := by
    refine Real.exp_le_exp.2 ?_
    linarith only [mul_le_mul_of_nonneg_right hcm2 hw0, hwB]
  calc Ch * Real.exp (-(ch * (w * B / 2 - CD) / A3)) + CT * Real.exp (-(w * B / 2) / 2)
      ≤ Ch * (Real.exp (ch * CD / Λ) * Real.exp (-(cm * w))) + CT * Real.exp (-(cm * w)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 hCh.le) (mul_le_mul_of_nonneg_left e2 hCT.le)
    _ = (Ch * Real.exp (ch * CD / Λ) + CT) * Real.exp (-(cm * w)) := by ring
    _ = _ := by rw [hmain]; ring

/-- **Lemma 9.4** (Boxes, from above). -/
public theorem boxUpper_of (h1 : Deficit.Stmt) (h2 : CutsJoins.partBounds.Stmt)
    (h3 : ConcavityTails.partHeight.Stmt) : BoxUpper.Stmt := by
  intro η Cw hCw C₀ hC₀
  obtain ⟨CT, hCT, hT⟩ := threefoldMax_of h2 h3 η Cw hCw C₀ hC₀
  obtain ⟨CD, hCD, hD⟩ := h1 η Cw hCw
  obtain ⟨Ch, ch, K₀, hCh, hch, hK₀, hTail⟩ := Box.height_tails h3
  set Λ : ℝ := CD * (2 * CD + 1) * C₀ with hΛdef
  have hΛ : 0 < Λ := by positivity
  set cm : ℝ := min (ch / (2 * Λ)) (1 / 4) with hcmdef
  have hcm : 0 < cm := lt_min (by positivity) (by norm_num)
  set z₁ : ℝ := CT + 2 * CD with hz₁
  refine ⟨max (8 / 7 * ((Ch * Real.exp (ch * CD / Λ) + CT) * Real.exp (cm * CT)))
    (Real.exp (cm * z₁)), cm, lt_max_of_lt_left (by positivity), hcm, ?_⟩
  intro Ω _ P _ ξ hξ d v hw t B ht hB hhat c₁ c₂ a₁ a₂ ha₁ ha₁' ha₂ ha₂' z hz
  by_cases hz1 : z ≤ z₁
  · calc _ ≤ (1 : ℝ) := measureReal_le_one
      _ ≤ Real.exp (cm * z₁) * Real.exp (-(cm * z)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hz1 hcm.le])
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  replace hz1 := not_le.1 hz1
  have hd := hw.d_pos
  have hv := hw.v_pos
  have ht0 : 0 < t := by linarith only [ht]
  set u : ℝ := (z - CT) * B / 2 with hu
  have hu0 : 0 ≤ u := by
    have : 0 ≤ z - CT := by linarith only [hz1, hz₁, hCD]
    positivity
  have hmain := hT Ω P ξ hξ d v hw t B ht hB hhat c₁ c₂ a₁ a₂ ha₁ ha₁' ha₂ ha₂' u hu0
  have hlev : velocity η d v P ξ * t + CT * B + 2 * u = velocity η d v P ξ * t + z * B := by
    rw [hu]; ring
  rw [hlev] at hmain
  -- the facts of Lemma 9.3
  obtain ⟨-, -, -, -, hdef, -, hhatC⟩ := hD Ω P ξ hξ d v hw
  have hdef3 := (hdef (3 * t) (by linarith only [ht])).1
  have hs1 := hhatC (2 * t) t (by linarith only [ht]) (by linarith only [ht])
  have hs2 := hhatC t t (by linarith only [ht]) (by linarith only [ht])
  rw [show 2 * t + t = 3 * t by ring] at hs1
  rw [← two_mul] at hs2
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith only [ht])
  have hht : hatGrowthSize η d v P ξ t ≤ C₀ * B := by linarith only [hhat, hlog]
  set A3 : ℝ := twoEndedGrowthSize η d v P ξ (3 * t) with hA3def
  have hA1 : 1 ≤ A3 := by
    rw [hA3def, twoEndedGrowthSize]
    linarith only [Real.sqrt_nonneg (ProbabilityTheory.variance
      (twoEndedHeight η d v ξ 0 (3 * t) 0 0) P)]
  have hA3hat : A3 ≤ hatGrowthSize η d v P ξ (3 * t) := le_max_left _ _
  have hA3 : A3 ≤ Λ * B := by
    have h2t : hatGrowthSize η d v P ξ (2 * t) ≤ CD * (2 * hatGrowthSize η d v P ξ t) := by
      simpa [two_mul] using hs2
    have : hatGrowthSize η d v P ξ (3 * t) ≤
        CD * (CD * (2 * hatGrowthSize η d v P ξ t) + hatGrowthSize η d v P ξ t) :=
      hs1.trans (mul_le_mul_of_nonneg_left (add_le_add h2t le_rfl) hCD.le)
    have h4 : CD * (CD * (2 * hatGrowthSize η d v P ξ t) + hatGrowthSize η d v P ξ t) ≤
        CD * (CD * (2 * (C₀ * B)) + C₀ * B) := by gcongr
    calc A3 ≤ _ := hA3hat.trans this
      _ ≤ _ := h4
      _ = Λ * B := by rw [hΛdef]; ring
  -- the upper tail of `𝔉_{3t}`
  obtain ⟨hup, -⟩ := hTail η d v hd hv Ω P ξ hξ (3 * t) (by linarith only [ht])
  have hF3 : MeasurableSet {ω | meanHeight η d v P ξ (3 * t) + (u - CD) <
      twoEndedHeight η d v ξ 0 (3 * t) 0 0 ω} := by
    exact measurableSet_lt measurable_const (KPZ.Rough.measurable_height hd hv.le (by simp)
      hξ.toIsWhiteNoise (by linarith only [ht]) 0 0)
  have hsub : {ω | 3 * velocity η d v P ξ * t + u < twoEndedHeight η d v ξ 0 (3 * t) 0 0 ω} ⊆
      {ω | meanHeight η d v P ξ (3 * t) + (u - CD) < twoEndedHeight η d v ξ 0 (3 * t) 0 0 ω} := by
    intro ω (hω : 3 * velocity η d v P ξ * t + u < _)
    show _ < _
    have : deficit η d v P ξ (3 * t) = velocity η d v P ξ * (3 * t) -
      meanHeight η d v P ξ (3 * t) := rfl
    linarith only [hω, this, hdef3]
  have htail := (measureReal_mono hsub (measure_ne_top P _)).trans (hup (u - CD))
  have hfin := final_bound (Λ := Λ) (A3 := A3) (z := z) (B := B) hCT hCD hCh hch hΛ hB
    (by linarith only [hz1, hz₁]) hA1 hA3
  have hfin' : Ch * Real.exp (-(ch * (u - CD) / A3)) + CT * Real.exp (-u / 2) ≤
      (Ch * Real.exp (ch * CD / Λ) + CT) * Real.exp (cm * CT) * Real.exp (-(cm * z)) := hfin
  have : 8 / 7 * (7 / 8 * P.real {ω | ∃ x ∈ closedSquare c₁ a₁, ∃ y ∈ closedSquare c₂ a₂,
      velocity η d v P ξ * t + z * B < twoEndedHeight η d v ξ 0 t x y ω}) ≤ _ :=
    mul_le_mul_of_nonneg_left hmain (by norm_num)
  have hC : 8 / 7 * ((Ch * Real.exp (ch * CD / Λ) + CT) * Real.exp (cm * CT)) *
      Real.exp (-(cm * z)) ≤ max (8 / 7 * ((Ch * Real.exp (ch * CD / Λ) + CT) *
        Real.exp (cm * CT))) (Real.exp (cm * z₁)) * Real.exp (-(cm * z)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  linarith only [this, htail, hfin', hC]

end KPZ
