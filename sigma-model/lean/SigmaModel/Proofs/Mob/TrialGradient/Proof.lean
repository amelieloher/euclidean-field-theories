module

public import SigmaModel.Proofs.Mob.TrialGradient.Fixed
public import SigmaModel.Proofs.Mob.Normalizer.Direction

/-! MobTrialGradient, l.mob.trials/ii, L5511 and L5533–L5539.
Open inputs are the direction Gram estimate, microscopic means and wave scales.
The averaged chord comparison uses the nested microscopic means at L5261. -/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace SigmaModel

open MobTrialGradientProof

noncomputable section

private theorem mean_error_transfer {n R L j : ℕ} [NeZero R]
    (β : ℝ) (B : ℕ → ℝ) (p : ℝ≥0) (a : Site R R) {C b : ℝ}
    (hC : 0 ≤ C) (hb : 1 ≤ b) (hBj : b ≤ B j)
    (h :
      eLpNorm (fun q : Config (Site R R) n =>
        mobMean (mobAmplitude n β (B j)) (square a (L^j)) q - meanDir q (square a (L^j)))
        (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (C/B j) ∧
      eLpNorm (fun q : Config (Site R R) n =>
        meanDir q (square a (L^j)) - mobRightDir a (L^j) q)
        (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (C/Real.sqrt (B j))) :
    eLpNorm (fun q : Config (Site R R) n =>
      mobMean (mobAmplitude n β (B j)) (square a (L^j)) q - meanDir q (square a (L^j)))
      (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (C*mobEpsilon b^2) ∧
    eLpNorm (fun q : Config (Site R R) n =>
      meanDir q (square a (L^j)) - mobRightDir a (L^j) q)
      (p : ℝ≥0∞) (torusLaw β R R n) ≤ ENNReal.ofReal (C*mobEpsilon b) := by
  have hsc := finer_error_scales hb hBj
  exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv]; gcongr; exact hsc.1)),
    h.2.trans (ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv]; gcongr; exact hsc.2.1))⟩

theorem MobTrialGradient.proof_of (hGram : MobDirectionGram.Stmt)
    (hMean : MobMeanCloseness.Stmt) (hWave : MobWaveScales.Stmt) : MobTrialGradient.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lg, hLg, hg⟩ := hGram n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lm, hLm, hm⟩ := hMean n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max Lg Lm, hLg.trans (le_max_left _ _), ?_⟩
  intro L _ hL hdy K A σ hA hRules κ C₀ O ε P D M₀ hP hM₀
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨Hg, hHg, hg⟩ := hg L ((le_max_left _ _).trans hL) hdy K A σ hA hRules
    κ C₀ O ε P D M₀ hP hM₀
  obtain ⟨Hm, hHm, hm⟩ := hm L ((le_max_right _ _).trans hL) hdy K A σ hA hRules
    κ C₀ O ε P D M₀ hP hM₀
  refine ⟨max Hg Hm, hHg.trans (le_max_left _ _), ?_⟩
  intro H hH m hm₁ ρ hρ
  obtain ⟨cMin, hcMin, hg⟩ := hg H ((le_max_left _ _).trans hH)
  specialize hm H ((le_max_right _ _).trans hH)
  refine ⟨cMin, hcMin, ?_⟩
  intro c₀ hc₀ gap hgap α hrad D₂ hD₂ C₁ p hC₁ hp
  obtain ⟨Cg, Pg, hCg, hPg, hg⟩ := hg c₀ hc₀ ρ hρ p hp
  obtain ⟨Cm, Pm, hCm, hPm, hm⟩ := hm p hp
  obtain ⟨hαzero, Ca, hCa, hrad⟩ := hrad
  obtain ⟨Cr, Pr, hCr, hPr, hrad⟩ := hrad p hp
  obtain ⟨Cw, Bw, hCw, hBw, hw⟩ := wave_scale_comparison hWave hn hL₂
    (hHg.trans ((le_max_left _ _).trans hH)) hm₁ hgap hD₂
  let Cd := 2*Cm + Real.sqrt (6*(Cm+4*Cw))
  let Clam := 16*Cw+10*Ca
  let C := (1+Clam)*C₁^2*(Cg+2*Cd)+Clam*C₁^2+8*C₁^2
  let Pmin := max Pg (max Pm Pr)
  have hp₀ : 0 ≤ p := by linarith
  let pNN : ℝ≥0 := ⟨p, hp₀⟩
  have hpNN : 1 ≤ pNN := by exact_mod_cast (show 1 ≤ p by linarith)
  refine ⟨C, Pmin, by dsimp [C, Cd, Clam]; positivity,
    hPg.trans_le (le_max_left _ _), ?_⟩
  intro Pper hPper
  obtain ⟨Bg, hBg, hg⟩ := hg Pper ((le_max_left _ _).trans hPper)
  obtain ⟨Bm, hBm, hm⟩ := hm Pper ((le_max_left _ _).trans ((le_max_right _ _).trans hPper))
  obtain ⟨Br, hBr, hrad⟩ := hrad Pper ((le_max_right _ _).trans ((le_max_right _ _).trans hPper))
  have hPp : 0 < Pper := hPg.trans_le ((le_max_left _ _).trans hPper)
  have hc : 0 < c₀ := hcMin.trans_le hc₀
  have hLreal : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hlog : 0 < Real.log L := Real.log_pos hLreal
  let Dmar := 2*stiffGamma n L*Pper/Real.log L
  have hDmar : 0 ≤ Dmar := by
    unfold Dmar
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (SpinPredictionBounds.gamma_pos hn hL₂).le) hPp.le) hlog.le
  let Bsmooth := (6*c₀+1)^3
  have hBsmooth : 0 ≤ Bsmooth := by dsimp [Bsmooth]; positivity
  let Bmin := 2+Bg+Bm+Br+Bw+2*Ca+Bsmooth+Dmar
  refine ⟨Bmin, by dsimp [Bmin]; linarith, ?_⟩
  intro β b B Y s hsetup R _ r Bᵣ J i k hwin hBJ
  have hrem (l : ℕ) (hl : l ≤ gridTop n L H β) :
      IsRemaining n β ((L : ℝ)^l) (B l) := (hsetup.strength l hl).2.1
  have hβ : 0 < β := by linarith [hsetup.beta_ge, hsetup.h_large]
  have hrect := hwin.2.2.2.2.2.2.2.2.2
  have hki := hwin.2.2.2.2.2.2.2.1
  have hiJ := hwin.2.2.2.2.2.2.2.2.1
  have hkJ : k ≤ J := hki.trans hiJ
  have hJ : J ≤ gridTop n L H β := hrect.1
  have hBJ₁ : 1 ≤ B J := by dsimp [Bmin] at hBJ; linarith
  have hanti (l : ℕ) (hl : l ≤ J) : B J ≤ B l :=
    SpinPredictionBounds.remaining_anti hn hL₂ (hrem l (hl.trans hJ)) (hrem J hJ) hl
  have hBk : B J ≤ B k := hanti k hkJ
  have hBk₀ : 0 < B k := (zero_lt_one.trans_le hBJ₁).trans_le hBk
  have hBJ₀ : 0 < B J := zero_lt_one.trans_le hBJ₁
  have hBminG : Bg ≤ B k := (show Bg ≤ B J by dsimp [Bmin] at hBJ; linarith).trans hBk
  have hBminM : Bm ≤ B J := by dsimp [Bmin] at hBJ; linarith
  have hBminR : Br ≤ B J := by dsimp [Bmin] at hBJ; linarith
  have hBminW : Bw ≤ B J := by dsimp [Bmin] at hBJ; linarith
  have hmargin : 2*stiffGamma n L*Pper ≤ B J * Real.log L :=
    (div_le_iff₀ hlog).mp (show Dmar ≤ B J by dsimp [Bmin] at hBJ; linarith)
  have hrectK := fine_rect_window hn hL₂ hkJ hrect hrem hBJ₁ hPp.le hmargin
  obtain ⟨hscale, hgapK, hside⟩ := hw hsetup.beta_ge hrem hwin hBminW
  have hgapJ : k = 0 ∨ gap * Real.log (B k) ≤ (J-k : ℕ) := by
    rcases hgapK with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (by exact_mod_cast Nat.sub_le_sub_right hiJ k))
  have hα := (hrad β b B Y hsetup R J k hkJ hBminR hrect hgapJ).1
  have hgap' := (le_abs_self (B k-B J)).trans hscale
  have hnorm := normalized_scale hn hβ hBJ₁ hBk hCw.le hgap' hCa hα
    (show 2*Ca ≤ B J by dsimp [Bmin] at hBJ; linarith)
  have hε := epsilon_bounds hBJ₁
  have hLam : |(mobAmplitude n β (B k)/α β k)^2 /
      ((B k/β)*mobilityScale n β (B J))-1| ≤ Clam*mobEpsilon (B J) :=
    hnorm.2.2.trans (by
      change Clam*mobEpsilon (B J)^2 ≤ Clam*mobEpsilon (B J)
      have h0 : 0 ≤ Clam := by dsimp [Clam]; positivity
      gcongr
      nlinarith [hε.1, hε.2.1])
  have hsm : ∀ l ≤ k, 1 < B l ∧ 3*c₀*mobEpsilon (B l) < 1/2 := by
    intro l hl
    have hBl := hanti l (hl.trans hkJ)
    have hlarge : Bsmooth ≤ B l := (show Bsmooth ≤ B J by dsimp [Bmin] at hBJ; linarith).trans hBl
    refine ⟨(show 1 < B J by dsimp [Bmin] at hBJ; linarith).trans_le hBl, ?_⟩
    exact smoothing_threshold hc hlarge
  have hy := (MobDirectionSmooth.proof n L hL₂ ρ hρ c₀ hc B k hsm).1
  have hmean (l : ℕ) (hl : l = J ∨ l = k) (a : Site R R) := by
    have hle : l ≤ J := hl.elim (fun h => h ▸ le_rfl) (fun h => h.symm ▸ hkJ)
    have hrectL : MobRectWindow L s.N l R R (B l) Pper := by
      rcases hl with rfl | rfl
      · exact hrect
      · exact hrectK
    exact mean_error_transfer (n := n) (L := L) β B pNN a hCm hBJ₁ (hanti l hle)
      (by
        have hh := hm β b B Y hsetup l (hBminM.trans (hanti l hle)) R R hrectL a
        rw [← ENNReal.ofReal_coe_nnreal]
        exact hh)
  have hgram (a : Site R R) := by
    have hh := hg β b B Y hsetup k hBminG R R hrectK a
    have hpcoe : (pNN : ℝ≥0∞) = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [← hpcoe] at hh
    exact hh
  refine ⟨hnorm.1, ?_⟩
  intro a Q b' c' hb' hc' kind hkind
  have hkind' : kind = MobTrialEstimate.gradient := Set.mem_singleton_iff.mp hkind
  subst kind
  have hc'' : MobProfileBound (square a (L^J)) r C₁ ((L^J : ℕ):ℝ) c' := by
    simpa only [Nat.cast_pow, Q] using hc'
  exact fixed_estimate (n := n) (L := L) (R := R) (J := J) (k := k)
    hn hkJ hrect.2.2.2.1 β r hβ (zero_lt_one.trans_le hwin.2.1.1) pNN hpNN ρ c₀ B
    (mobAmplitude n β (B k)/α β k) Cg Cm Cw Clam C₁ hCg hCm hCw.le
    (by dsimp [Clam]; positivity) hC₁.le hBJ₁ hBk hgap' hLam hside hy hmean hgram a b' c' hc''

end

end SigmaModel


