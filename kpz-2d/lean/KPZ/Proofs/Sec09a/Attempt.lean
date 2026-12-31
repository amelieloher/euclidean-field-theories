module

public import KPZ.Statements.Sec09a.Levels
public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Sec09a.Attempt.Scales
import KPZ.Proofs.Sec09a.Attempt.Numeric
import KPZ.Proofs.Sec09a.Attempt.Height
import KPZ.Proofs.Sec09a.Attempt.Confine
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Sec09a.Tails
import KPZ.Proofs.Sec09a.Deficit.VertexBound
import KPZ.Proofs.Foundations.TwoEnded

/-! Lemma 9.14, one attempt.
The short attachment supplies the tilted mean and entropy. The level cap puts
the median below the velocity, and the sampled-path estimate controls confinement. -/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal

namespace KPZ

private theorem tilted_tail {Ω : Type} [MeasurableSpace Ω] {P P' : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {η : Mollifier} {d v s γ b ℓ C : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 < v) (hs : 2 ≤ s)
    (hℓ : 2 ≤ ℓ) (hJ : 0 ≤ 0.55 * ℓ + C)
    (hkl : klDiv P' P ≤ ENNReal.ofReal (0.55 * ℓ + C))
    (hi : Integrable (twoEndedHeight η d v ξ 0 s 0 0) P')
    (hmean : γ - 0.13 * b + ℓ ≤ (∫ ω, twoEndedHeight η d v ξ 0 s 0 0 ω ∂P') + 1)
    (hnum : Real.exp (-(0.551 * ℓ)) ≤
      Real.exp (-((0.55 * ℓ + C - Real.log (1 - (1 - 1 / ℓ))) / (1 - 1 / ℓ))) -
        Real.exp (-ℓ)) :
    Real.exp (-(0.551 * ℓ)) ≤
      P.real {ω | γ - 0.13 * b ≤ twoEndedHeight η d v ξ 0 s 0 0 ω} := by
  let F := twoEndedHeight η d v ξ 0 s 0 0
  let H := γ - 0.13 * b
  have hs' : 0 + 2 ≤ s := by linarith
  have hF : Measurable F := (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top
    Ω P ξ hξ.toIsWhiteNoise 0 s hs').2.1 0 0
  obtain ⟨_, _, _, _, ht⟩ := concavityTails_partHeight
  have hc := (ht η d v ⊤ hd hv le_top Ω P ξ hξ 0 s hs' 0 0).1
  have hpos : 0 < ℓ := by linarith
  have hlam₀ : 0 < 1 - 1 / ℓ := by rw [sub_pos, div_lt_one hpos]; linarith
  have hlam₁ : 1 - 1 / ℓ < 1 := sub_lt_self _ (one_div_pos.mpr hpos)
  have he := exponentialTail_partA Ω P F hF hc P' (0.55 * ℓ + C) hJ hkl hi
    (1 - 1 / ℓ) hlam₀ hlam₁ (H + ℓ) H (lt_add_of_pos_right H hpos) hmean
  rw [add_sub_cancel_left] at he
  exact hnum.trans he

/-- Lemma 9.14, with its three hypotheses in their fixed order. -/
public theorem oneAttempt_of (h1 : KPZ.ShortAttachment.Stmt) (h2 : KPZ.LevelCap.Stmt) : KPZ.OneAttempt.Stmt := by
  intro η Cw hCw
  obtain ⟨Ca, hCa, ha⟩ := h1 η Cw hCw 257 (by norm_num) (1 / 1000) (by norm_num) (by norm_num)
  obtain ⟨εc, Cc, _, hεc, hCc, _, hcap⟩ := h2 η Cw hCw
  obtain ⟨K, hK, hscale⟩ := Attempt.hatScale_linear η Cw hCw
  obtain ⟨Cp, cp, hCp, hcp, hpaths⟩ := sampledPathTails
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((Attempt.entropy_tail_numeric (4 + Ca)).and
      (Attempt.gaussian_tail_numeric.and (Attempt.sampled_tail_numeric hCp hcp)))
  let D := Real.log 2 + Real.log (2 * Real.pi)
  let L₀ := max L (max 4000 (max (K * Ca) (max ((2 * Cc) ^ 2) (2000 * |D|))))
  have hL₀ : 4000 ≤ L₀ := le_max_of_le_right (le_max_left _ _)
  let ε₀ := min εc (min (1 / L₀) (min 0.0005 (0.001 / (Ca + 1))))
  have hε₀ : 0 < ε₀ := by
    have : 0 < L₀ := by linarith
    dsimp only [ε₀]
    positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hlev
  have hε' : ε ≤ εc ∧ ε ≤ 1 / L₀ ∧ ε ≤ 0.0005 ∧ ε ≤ 0.001 / (Ca + 1) := by
    simpa only [ε₀, le_min_iff] using hε
  obtain ⟨hss, _, hℓb, hlogs⟩ := Attempt.level_bounds hlev
  have ⟨hεpos, hε₁, hw, _, hs, ha₄, hb₁, hℓ, hbhat, haHat, hj, has, hla, _, _, _, _⟩ := hlev
  have hLℓ : L₀ ≤ ℓ := by
    have hpos : 0 < L₀ := by linarith
    exact ((le_div_iff₀ hεpos).mpr (by
      have hh := (le_div_iff₀ hpos).mp hε'.2.1
      rwa [mul_comm] at hh)).trans hℓ
  have hℓ₄ : 4000 ≤ ℓ := hL₀.trans hLℓ
  have hℓ₀ : 0 < ℓ := by linarith
  have hb₀ : 0 < b := by linarith
  have hℓb' : ℓ ≤ b := hℓb.trans (mul_le_of_le_one_left hb₀.le hε₁)
  have hb₄ : 4000 ≤ b := hℓ₄.trans hℓb'
  have hs₄ : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₂ : (2 : ℝ) ≤ s := by linarith
  have hs₀ : (0 : ℝ) < s := by linarith
  have hamin : Ca ≤ s := by
    have hh : K * Ca ≤ L₀ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
    exact (le_of_mul_le_mul_left ((hh.trans (hLℓ.trans (hℓb'.trans hbhat))).trans
      (hscale Ω P ξ hξ d v hw s hs₂)) hK)
  have hexp : 3 < Real.exp ℓ := by linarith only [hℓ₄, Real.add_one_le_exp ℓ]
  have hwindow (j : ℕ) (hj₄ : 4 ≤ j) (hj₃ : j ≤ 3 * s) :
      Real.log s + hatGrowthSize η d v P ξ j ≤ 257 * b := by
    have hj₃' : (j : ℝ) ≤ 3 * s := by exact_mod_cast hj₃
    have hh := hj j hj₄ (hj₃'.trans_lt (by nlinarith only [mul_lt_mul_of_pos_left hexp hs₀]))
    linarith only [hh, hlogs, mul_le_of_le_one_left hb₀.le hε₁]
  obtain ⟨P', hP', hkl, hI, hM⟩ := ha Ω P ξ hξ d v hw a s ha₄ (by omega) hamin b
    (by linarith) (by
      have h : (4 : ℝ) ≤ a := by exact_mod_cast ha₄
      nlinarith only [mul_le_mul_of_nonneg_right h hb₀.le, hb₄]) hwindow
  let : IsProbabilityMeasure P' := hP'
  let γ := velocity η d v P ξ * s
  have hD : 1 + deficit η d v P ξ a ≤ b / 16 :=
    (le_max_right _ _).trans haHat
  have hCaLog : Ca * Real.log s ≤ 0.001 * b := by
    have hc := (le_div_iff₀ (by linarith : 0 < Ca + 1)).mp hε'.2.2.2
    have he : Ca * ε ≤ 0.001 := by nlinarith only [hc, hεpos]
    calc Ca * Real.log s ≤ Ca * (ε * b) := mul_le_mul_of_nonneg_left hlogs hCa.le
      _ = (Ca * ε) * b := by ring
      _ ≤ 0.001 * b := mul_le_mul_of_nonneg_right he hb₀.le
  have hM' : γ - 0.13 * b + ℓ ≤ (∫ ω, twoEndedHeight η d v ξ 0 s 0 0 ω ∂P') + 1 := by
    change γ - 2 * deficit η d v P ξ a - (1 / 1000) * b - Ca * Real.log s ≤ _ at hM
    have hℓsmall : ℓ ≤ 0.0005 * b := hℓb.trans (mul_le_mul_of_nonneg_right hε'.2.2.1 hb₀.le)
    linarith only [hM, hD, hCaLog, hℓsmall, hb₀]
  have hkl' := hkl.trans (ENNReal.ofReal_le_ofReal (show Real.log ((s : ℝ) / a) + Ca ≤
    0.55 * ℓ + (4 + Ca) by linarith only [hla]))
  obtain ⟨hnum, ⟨hup, hlow⟩, hpathNum⟩ := hL ℓ ((le_max_left _ _).trans hLℓ)
  have hH := tilted_tail hξ hw.d_pos hw.v_pos hs₂ (by linarith)
    (by linarith : 0 ≤ 0.55 * ℓ + (4 + Ca)) hkl' hI hM' hnum
  have hsd := (hcap Ω P ξ hξ ε hε'.1 d v N s a b ℓ hlev s hs
    (hss.trans (by omega))).2.2
  have hroot : 2 * Cc ≤ Real.sqrt ℓ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hℓ₀.le]
    exact (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))).trans hLℓ
  have hA : twoEndedGrowthSize η d v P ξ s < b := by
    have h : Cc * b / Real.sqrt ℓ ≤ b / 2 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hℓ₀) (by norm_num)]
      nlinarith only [mul_le_mul_of_nonneg_right hroot hb₀.le]
    unfold twoEndedGrowthSize
    linarith only [hsd, h, hb₄]
  have hmean : meanHeight η d v P ξ s ≤ γ - 0.999 * b := by
    have h : b ≤ 1 + deficit η d v P ξ s := by
      rcases le_max_iff.mp hbhat with hh | hh
      · exact False.elim (not_le_of_gt hA hh)
      · exact hh
    change b ≤ 1 + (γ - meanHeight η d v P ξ s) at h
    linarith only [h, hb₄]
  have hhigh := Attempt.raise_height hξ hw.d_pos hw.v_pos (by linarith : (2 : ℝ) < s)
    hb₀ hℓ₀ hmean hH hup hlow
  have hloss : Real.log 2 + Real.log (2 * Real.pi) + Real.log s ≤ (0.005 - 1 / 256) * b := by
    have hD₀ : 2000 * |D| ≤ L₀ :=
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    have hh := hD₀.trans (hLℓ.trans hℓb')
    change D + Real.log s ≤ _
    linarith only [le_abs_self D, hh, hlogs, mul_le_mul_of_nonneg_right hε'.2.2.1 hb₀.le, hb₀]
  intro o x y hx hy
  have hlaw : IdentDistrib (twoEndedHeight η d v ξ 0 s x y)
      (twoEndedHeight η d v ξ 0 s 0 0) P P := by
    simpa only [sub_zero] using deficit_height_identDistrib (η := η)
      hξ.toIsWhiteNoise hw.d_pos hw.v_pos.le 0 s (by linarith) x y
  have hprob : P.real {ω | γ + 0.09 * b < twoEndedHeight η d v ξ 0 s x y ω} =
      P.real {ω | γ + 0.09 * b < twoEndedHeight η d v ξ 0 s 0 0 ω} := by
    exact congrArg ENNReal.toReal (hlaw.measure_mem_eq measurableSet_Ioi)
  have hp := (hpaths η d v ⊤ hw.d_pos hw.v_pos le_top Ω P ξ hξ 0 s (by linarith)
    x y).2 ℓ hℓ₀.le
  simp only [zero_add, sub_zero, neg_mul] at hp
  exact Attempt.confine hξ hw.d_pos hw.v_pos hCp.le hs₂ hb₀ (by linarith) hA.le
    hloss hpathNum hx hy hp (hprob ▸ hhigh)

end KPZ
