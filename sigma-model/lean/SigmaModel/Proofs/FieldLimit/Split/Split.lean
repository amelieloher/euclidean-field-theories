module

public import SigmaModel.Proofs.FieldLimit.Split.LevelEstimate
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Excess.Slope.Bump

/-! FieldSplit (L7912–L7927). Transfer the cell radial moments from one
admitted dyadic period and apply the weighted refinement estimate. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

theorem FieldSplit.proof_of (hTransfer : FieldTransfer.Stmt) : FieldSplit.Stmt := by
  intro n hn
  obtain ⟨φ, hφ⟩ := exists_isBump
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hCst, hLs, setup⟩ :=
    RegularSetupExists.proof n hn φ hφ
  obtain ⟨Lm, hLm, mean⟩ := MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max Ls Lm, by omega, ?_⟩
  intro L hL hdy a ha
  have hL₂ : 2 ≤ L := by omega
  let : NeZero L := ⟨by omega⟩
  obtain ⟨K, A₀, σ, κ, Cfree, O, ε, hA₀, rules, P₀, hP₀, setup⟩ :=
    setup L ((le_max_left ..).trans hL) hdy
  obtain ⟨D₀, hD₀, setup⟩ := setup P₀ le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, setup⟩ := setup D₀ le_rfl
  obtain ⟨Hm, hHm, mean⟩ := mean L ((le_max_right ..).trans hL) hdy
    K A₀ σ (by linarith) rules κ Cfree O ε P₀ D₀ M₀ hP₀ hM₀
  let H := max Hs Hm
  have hH : 2 ≤ H := hHs.trans (le_max_left ..)
  obtain ⟨βt, Ct, hβt, hCt, transfer⟩ := hTransfer n hn a ha
  let β₀ := max H βt
  refine ⟨β₀, by dsimp [β₀]; linarith [le_max_left H βt], ?_⟩
  intro A hA p hp
  let pNN : ℝ≥0 := ⟨p, by linarith⟩
  have hpNN : 1 ≤ pNN := by exact_mod_cast (show 1 ≤ p by linarith)
  have hpcast : (pNN : ℝ≥0∞) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  obtain ⟨Cm, Pm, hCm, hPm, mean⟩ := mean H (le_max_right ..) (4*p) (by linarith)
  let Pper := max 1 Pm
  have hPper : 1 ≤ Pper := le_max_left ..
  obtain ⟨Bm, hBm, mean⟩ := mean Pper (le_max_right ..)
  obtain ⟨Mw, hMw, window⟩ := FieldSplit.period_window hn hL₂ hdy hH ha hPper
  obtain ⟨Tr, hTr, rounded⟩ := FieldSplit.rounded_strength hn hL₂
  let G := 2 * stiffGamma n L
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (SpinPredictionBounds.gamma_pos hn hL₂).le
  let D := Ct * Cm * (1+G)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨C, hC, level⟩ := FieldSplit.level_estimate n L hn hL₂ pNN hpNN D G hD hG
  let M := max Mw (max Tr Bm)
  have hM : 1 ≤ M := by
    exact (by linarith : 1 ≤ H).trans (hMw.trans (le_max_left ..))
  refine ⟨C, M, hC, hM, ?_⟩
  intro β R _ r B range k hk hkr S hS m f V hf i hi hik
  obtain ⟨hβ₀, hR, hRa, hr, hB, hrem⟩ := range
  have hβH : H ≤ β := (le_max_left ..).trans hβ₀
  have hβ : 0 < β := by linarith
  have hβt' : βt ≤ β := (le_max_right ..).trans hβ₀
  have hBpos : 0 < B := by linarith
  have hrpos : 0 < r := by linarith
  obtain ⟨b, Bs, Y, hs⟩ := setup H (le_max_left ..) β hβH
  obtain ⟨P, hP, hPd, hpLo, hpHi, hwindow⟩ :=
    window ((le_max_left ..).trans hB) hrem hR hRa hkr S hS
  let : NeZero P := ⟨by omega⟩
  have hSpos (j : ℕ) (hj : j ≤ k) : 1 ≤ S j := by
    have h := (hwindow j hj).1
    linarith [hMw, hH]
  have hrad (j : ℕ) (hj : j ≤ k) (o : Site R R) :
      SpinLpLe (torusLaw β R R n) pNN
        (fun q => mobMean (mobAmplitude n β (S j)) (square o (L^j)) q -
          meanDir q (square o (L^j))) (Ct*Cm/S j) := by
    obtain ⟨hBj, hfit, hw⟩ := hwindow j hj
    have he : Bs j = S j := isRemaining_unique hn (hs.strength j hw.1).2.1 (hS j hj)
    have hBj' : Bm ≤ Bs j := by
      rw [he]
      exact ((le_max_right Tr Bm).trans ((le_max_right Mw _).trans hB)).trans
        (CostLabelOne.remaining_le hn (hS j hj) hrem
          ((pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hj).trans hkr))
    have hw' : MobRectWindow L (gridTop n L H β) j P P (Bs j) Pper := by rwa [he]
    have hmean (x : Site P P) :
        eLpNorm (fun q => mobMean (mobAmplitude n β (S j)) (square x (L^j)) q -
          meanDir q (square x (L^j))) (ENNReal.ofReal (4*p)) (torusLaw β P P n) ≤
          ENNReal.ofReal (Cm/S j) := by
      have hh := (mean β b Bs Y hs j hBj' P P hw' x).1
      simpa only [he] using hh
    have ht := FieldSplit.transfer_mean (by omega : L^j ≤ R) (by have := hw.2.2.2.1; omega)
      hCt.le (fun x F hF => transfer β hβt' R P hR hP hRa hPd hpLo hpHi
        x (L^j) hfit F p hF (by linarith)) hmean o
    refine ⟨((MobTrialGradientProof.measurable_mobMean _ _).sub
      (MassLocalDirection.measurable_mean _)).stronglyMeasurable, ?_⟩
    rw [hpcast]
    simpa only [mul_div_assoc] using ht
  have hiprev : i-1 ≤ k := by omega
  have hbi := hSpos i hik
  have hbb := SpinPredictionBounds.remaining_anti hn hL₂ (hS (i-1) hiprev)
    (hS i hik) (by omega)
  have hgap := (SpinPredictionBounds.remaining_spacing hn hL₂ (hS (i-1) hiprev)
    (hS i hik) (by omega) hbi).2
  rw [show i - (i - 1) = 1 by omega, Nat.cast_one, mul_one] at hgap
  have hD' : Ct*Cm ≤ D := by dsimp [D]; nlinarith [mul_nonneg (mul_nonneg hCt.le hCm) hG]
  have hchild (o : Site R R) :
      SpinLpLe (torusLaw β R R n) pNN
        (fun q => mobMean (mobAmplitude n β (S (i-1))) (square o (L^(i-1))) q -
          meanDir q (square o (L^(i-1)))) (D/S (i-1)) :=
    (hrad (i-1) hiprev o).mono (div_le_div_of_nonneg_right hD' (by linarith))
  have hparent (o : Site R R) :
      SpinLpLe (torusLaw β R R n) pNN
        (fun q => mobMean (mobAmplitude n β (S i)) (square o (L^i)) q -
          meanDir q (square o (L^i))) (D/S (i-1)) := by
    apply (hrad i hik o).mono
    have hratio : S (i-1) ≤ (1+G)*S i := by
      nlinarith [mul_nonneg hG (sub_nonneg.mpr hbi)]
    have hpos : 0 < S (i-1) := by linarith
    rw [div_le_div_iff₀ (by linarith : 0 < S i) hpos]
    dsimp [D]
    calc
      _ ≤ Ct*Cm*((1+G)*S i) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by ring
  have hfit : L^i ≤ R := by have := (hwindow i hik).2.1; omega
  have hbclose : S k ≤ 2*B :=
    rounded ((le_max_left Tr Bm).trans ((le_max_right Mw _).trans hB)) hrem (hS k le_rfl) hk
  have hh := level (R := R) (i := i) (S := S) hβ hrpos hBpos
    (show 0 < S k by linarith [hSpos k le_rfl]) hbclose (by omega) hfit hbi hbb hgap
    hchild hparent hf
  simpa only [hpcast] using hh

end SigmaModel
