module

public import KPZ.Statements.Sec09a.Deficit
public import KPZ.Statements.Sec09a.Sampled
public import KPZ.Statements.Sec09a.Tails
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.NewMax.Growth
import KPZ.Proofs.Foundations.TwoEnded

/-!
# A short attachment at a new maximum gives a point near the mean

Auxiliary file of Lemma 9.9, second case of the proof. At a new maximum `s` of `Â(j)/j^δ`
(large `s`, `h = Â(s)`), Lemma 9.7
(`ShortAttachment`, with `b = h`, `θ = 1/32`, `a = ⌊κs⌋`) and Lemma 9.2(a)
(`ExponentialTail.partA`, `λ = 1/2`) give `P[𝔉_s ≥ γ̄s - h/4] ≥ c₁`.
-/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace KPZ.NewMax

/-- `Â ≥ 1`. -/
public theorem one_le_hatGrowthSize (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) : 1 ≤ hatGrowthSize η d v P ξ t :=
  le_max_of_le_left (by
    have := Real.sqrt_nonneg (variance (twoEndedHeight η d v ξ 0 t 0 0) P)
    unfold twoEndedGrowthSize
    linarith)

/-- `𝖣(t) ≤ Â(t)`. -/
public theorem deficit_le_hat (η : Mollifier) (d v : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (t : ℝ) :
    deficit η d v P ξ t ≤ hatGrowthSize η d v P ξ t - 1 := by
  unfold hatGrowthSize
  have := le_max_right (twoEndedGrowthSize η d v P ξ t) (1 + deficit η d v P ξ t)
  linarith

/-- The exponential-tail step: from a law `P'` of small entropy with mean at least `γ - h/8`,
`P[Y ≥ γ - h/4] ≥ c₀/2`, where `c₀ = exp(-2(J + log 2))` and `h ≥ -8 log (c₀/2)`. -/
public theorem exptail_step (h3 : ExponentialTail.partA.Stmt) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hY : Measurable Y)
    (hconc : ConcaveOn ℝ Set.univ
      (fun z => Real.log ((P.prod (expMeasure 1)) {q | z ≤ Y q.1 + q.2}).toReal))
    (P' : Measure Ω) [IsProbabilityMeasure P'] (J c₀ h γ : ℝ) (hJ0 : 0 ≤ J)
    (hkl : klDiv P' P ≤ ENNReal.ofReal J) (hint : Integrable Y P')
    (hmean : γ - h / 8 ≤ (∫ ω, Y ω ∂P') + 1)
    (hc₀ : c₀ = Real.exp (-((J - Real.log (1 - 1 / 2)) / (1 / 2))))
    (hh : -8 * Real.log (c₀ / 2) ≤ h) (hh0 : 0 < h) :
    c₀ / 2 ≤ P.real {ω | γ - h / 4 ≤ Y ω} := by
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact Real.exp_pos _
  have hexp := h3 Ω P Y hY hconc P' J hJ0 hkl hint (1 / 2) (by norm_num) (by norm_num)
    (γ - h / 8) (γ - h / 4) (by linarith) hmean
  rw [← hc₀] at hexp
  have hsmall : Real.exp (-((γ - h / 8) - (γ - h / 4))) ≤ c₀ / 2 := by
    have : -((γ - h / 8) - (γ - h / 4)) ≤ Real.log (c₀ / 2) := by linarith
    calc _ ≤ Real.exp (Real.log (c₀ / 2)) := Real.exp_le_exp.mpr this
      _ = c₀ / 2 := Real.exp_log (by positivity)
  linarith

/-- The attachment step: at a new maximum `s ≥ s₁`, `P[𝔉_s ≥ γ̄s - h/4] ≥ c₁`. -/
public theorem newMax_attach (h1 : Deficit.Stmt) (h2 : ShortAttachment.Stmt)
    (h3 : ExponentialTail.partA.Stmt) (h5 : ConcavityTails.partHeight.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₁ s₁ : ℝ, 0 < c₁ ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v → ∀ s : ℕ, s₁ ≤ s → IsRatioMax η d v P ξ δ s s →
      c₁ ≤ P.real {ω | velocity η d v P ξ * s - hatGrowthSize η d v P ξ s / 4 ≤
        twoEndedHeight η d v ξ 0 s 0 0 ω} := by
  obtain ⟨C₁, hC₁, H1⟩ := h1 η Cw hCw
  obtain ⟨C₅, c₅, hC₅, hc₅, H5⟩ := h5
  set K : ℝ := 2 * C₁ ^ 2 + C₁ + 1 with hK
  have hK1 : 1 ≤ K := by linarith only [sq_nonneg C₁, hC₁]
  obtain ⟨Ca, hCa, H2⟩ := h2 η Cw hCw (K + 1) (by linarith) (1 / 32) (by norm_num) (by norm_num)
  set κ : ℝ := min (1 / 8) ((1 / 32 : ℝ) ^ (1 / δ)) with hκ
  have hκpos : 0 < κ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hκ8 : κ ≤ 1 / 8 := min_le_left _ _
  have hκδ : κ ^ δ ≤ 1 / 32 := by
    calc κ ^ δ ≤ ((1 / 32 : ℝ) ^ (1 / δ)) ^ δ :=
          Real.rpow_le_rpow hκpos.le (min_le_right _ _) hδ.le
      _ = 1 / 32 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
  set J : ℝ := Real.log (2 / κ) + Ca with hJ
  have hJ0 : 0 ≤ J := by
    have : 0 ≤ Real.log (2 / κ) := Real.log_nonneg (by
      rw [le_div_iff₀ hκpos]; linarith only [hκ8])
    exact add_nonneg this hCa.le
  set c₀ : ℝ := Real.exp (-((J - Real.log (1 - 1 / 2)) / (1 / 2))) with hc₀
  have hc₀pos : 0 < c₀ := Real.exp_pos _
  -- the thresholds
  obtain ⟨sL, hsL⟩ := eventually_log_le hδ (by positivity : 0 < 1 / (32 * (Ca + 1)))
  set T : ℝ := max 32 (-8 * Real.log (c₀ / 2)) with hT
  have hT0 : 0 ≤ T := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨c₀ / 2, max (max 12 Ca) (max (4 / κ) (max (4 * T ^ (1 / δ)) sL)), by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs hmax
  have hd := hw.d_pos
  have hv := hw.v_pos
  obtain ⟨⟨hs12, hsCa⟩, hsκ, hsT, hsL'⟩ :
      ((12 : ℝ) ≤ s ∧ Ca ≤ s) ∧ 4 / κ ≤ s ∧ 4 * T ^ (1 / δ) ≤ s ∧ sL ≤ s := by
    simp only [max_le_iff] at hs
    exact ⟨⟨hs.1.1, hs.1.2⟩, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  have hs12' : 12 ≤ s := by exact_mod_cast hs12
  have hs4 : 4 ≤ s := by omega
  have hs0 : (0 : ℝ) < s := by linarith only [hs12]
  set f : ℝ → ℝ := hatGrowthSize η d v P ξ with hf
  set h : ℝ := f s with hh
  have hmax' : ∀ j : ℕ, 4 ≤ j → (j : ℝ) ≤ s → f j / (j : ℝ) ^ δ ≤ f s / (s : ℝ) ^ δ :=
    hmax.2.2
  have hf1 : ∀ t, 1 ≤ f t := fun t => one_le_hatGrowthSize η d v P ξ t
  have hh0 : 0 ≤ h := le_trans zero_le_one (hf1 _)
  have hge : ((s : ℝ) / 4) ^ δ ≤ h := rpow_le_of_ratioMax hmax' (hf1 4) hs4
  have hTle : T ≤ ((s : ℝ) / 4) ^ δ := le_rpow_of_ge hδ hT0 hsT
  have h32 : 32 ≤ h := le_trans (le_trans (le_max_left _ _) hTle) hge
  have hlogc : -8 * Real.log (c₀ / 2) ≤ h := le_trans (le_trans (le_max_right _ _) hTle) hge
  have hlog := hsL s hsL'
  have hlog1 : Real.log s ≤ h := by
    refine hlog.trans (le_trans ?_ hge)
    have : 1 / (32 * (Ca + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only [hCa]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) this
  have hlog2 : Ca * Real.log s ≤ h / 32 := by
    have hw0 : 0 ≤ ((s : ℝ) / 4) ^ δ := Real.rpow_nonneg (by positivity) _
    have hc : Ca * (1 / (32 * (Ca + 1))) ≤ 1 / 32 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only
    calc Ca * Real.log s ≤ Ca * (1 / (32 * (Ca + 1)) * ((s : ℝ) / 4) ^ δ) :=
          mul_le_mul_of_nonneg_left hlog hCa.le
      _ = (Ca * (1 / (32 * (Ca + 1)))) * ((s : ℝ) / 4) ^ δ := by ring
      _ ≤ 1 / 32 * ((s : ℝ) / 4) ^ δ := mul_le_mul_of_nonneg_right hc hw0
      _ ≤ 1 / 32 * h := mul_le_mul_of_nonneg_left hge (by norm_num)
      _ = h / 32 := by ring
  -- `Â ≤ K h` on `[4, 3s]`
  have H := H1 Ω P ξ hξ d v hw
  have hadd := H.2.2.2.2.2.2
  have hK' : ∀ j : ℕ, 4 ≤ j → j ≤ 3 * s → f j ≤ K * h := by
    intro j hj hj3
    by_cases hjs : j ≤ s
    · exact (le_of_ratioMax hδ hmax' hh0 hj hjs).trans (le_mul_of_one_le_left hh0 hK1)
    · have := le_of_split hC₁ hadd hs12' (fun j hj hjs => le_of_ratioMax hδ hmax' hh0 hj hjs)
        (by omega) hj3
      refine this.trans (mul_le_mul_of_nonneg_right ?_ hh0)
      rw [hK]; linarith only
  -- the short attachment
  set a : ℕ := ⌊κ * s⌋₊ with ha
  have hκs : 4 ≤ κ * s := by
    simpa only [mul_comm] using (div_le_iff₀ hκpos).mp hsκ
  have ha4 : 4 ≤ a := Nat.le_floor (by exact_mod_cast hκs)
  have haκ : (a : ℝ) ≤ κ * s := Nat.floor_le (by positivity)
  have haκ' : κ * s < a + 1 := Nat.lt_floor_add_one _
  have ha4R : (4 : ℝ) ≤ a := by exact_mod_cast ha4
  have has : 4 * a ≤ s := by
    have hκs' := mul_le_mul_of_nonneg_right hκ8 hs0.le
    exact_mod_cast (show 4 * (a : ℝ) ≤ s by linarith only [haκ, hκs', hs0])
  have hmesh : 4 ≤ (1 / 32 : ℝ) * a * h := by
    have := mul_le_mul ha4R h32 (by norm_num : (0 : ℝ) ≤ 32) (Nat.cast_nonneg a)
    linarith only [this]
  obtain ⟨P', hP', hkl, hint, hmean⟩ :=
    H2 Ω P ξ hξ d v hw a s ha4 has hsCa h (by linarith only [h32]) hmesh
      (fun j hj hj3 => by
        rw [add_mul, one_mul]
        rw [add_comm (K * h) h]
        exact add_le_add hlog1 (hK' j hj hj3))
  -- the mean under `P'`
  have hfa : f a ≤ h * (1 / 32) := by
    have h1 := le_mul_rpow_of_ratioMax hmax' ha4 (by exact_mod_cast (by omega : a ≤ s))
    have h2 : ((a : ℝ) / s) ^ δ ≤ κ ^ δ := by
      refine Real.rpow_le_rpow (by positivity) ?_ hδ.le
      exact (div_le_iff₀ hs0).2 (by simpa only [mul_comm] using haκ)
    calc f a ≤ f s * ((a : ℝ) / s) ^ δ := h1
      _ ≤ h * (1 / 32) := mul_le_mul le_rfl (h2.trans hκδ) (by positivity) hh0
  have hDa : deficit η d v P ξ a ≤ f a - 1 := deficit_le_hat η d v P ξ a
  have hmean' : velocity η d v P ξ * s - h / 8 ≤
      (∫ ω, twoEndedHeight η d v ξ 0 s 0 0 ω ∂P') + 1 := by
    linarith only [hmean, hDa, hfa, hlog2]
  -- the entropy bound
  have hcard : (s : ℝ) / a ≤ 2 / κ := by
    have ha0 : (0 : ℝ) < a := by linarith only [ha4R]
    rw [div_le_div_iff₀ ha0 hκpos, mul_comm (s : ℝ) κ]
    linarith only [haκ', ha4R]
  have hlogJ : Real.log ((s : ℝ) / a) + Ca ≤ J := by
    exact add_le_add (Real.log_le_log (by positivity) hcard) le_rfl
  have hkl' : klDiv P' P ≤ ENNReal.ofReal J := hkl.trans (ENNReal.ofReal_le_ofReal hlogJ)
  have hY : Measurable (twoEndedHeight η d v ξ 0 s 0 0) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise 0 s
      (by linarith only [hs12])).2.1 0 0
  have hconc := (H5 η d v ⊤ hd hv le_top Ω P ξ hξ 0 s (by linarith only [hs12]) 0 0).1
  have := hP'
  exact exptail_step h3 P _ hY hconc P' J c₀ h _ hJ0 hkl' hint hmean' hc₀ hlogc
    (by linarith only [h32])

end KPZ.NewMax
