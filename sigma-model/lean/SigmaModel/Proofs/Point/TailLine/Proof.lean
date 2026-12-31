module

public import SigmaModel.Statements.Point.Tail
public import SigmaModel.Proofs.Point.TailLine.Moment
public import SigmaModel.Proofs.Point.TailLine.Integral
public import SigmaModel.Proofs.Point.TailLine.Scales
public import SigmaModel.Proofs.Mass.MeanChord.Admitted
public import SigmaModel.Proofs.Mass.LocalPeriod.Period
public import SigmaModel.Proofs.Cost.TraceLow.Scales
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Statements.Spin.Setup
public import SigmaModel.Statements.Excess.Rectangle

/-! PointTailLine, L7836–L7847. Fix a line depth below the grid top, use the
sixteenth moment on an admitted square, then transfer through the pressure window. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel

namespace PointTailLine

private theorem terminal_congr {n l L j j' r : ℕ} [NeZero L] [NeZero r]
    {g : ℕ → StepGrid} {b B : ℕ → ℝ} {β Cm : ℝ}
    (he : j' = j)
    (hm : let X := rectChain (towerSide L r j') (towerSide L r j')
      ∀ (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ j))),
        SpinLpLe (X.locHistoryLaw (n := n) g b β j') 16
          (fun q => ‖spinMeanHarmonic l 0 (L ^ j)
            (spinAmplitude n l (B 0) (B j')) X Y line (q ⟨0, Nat.zero_lt_succ j'⟩)‖ - 1)
          (Cm * spinNoise (b j') ^ 2)) :
    let X := rectChain (towerSide L r j) (towerSide L r j)
    ∀ (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ j))),
      SpinLpLe (X.locHistoryLaw (n := n) g b β j) 16
        (fun q => ‖spinMeanHarmonic l 0 (L ^ j)
          (spinAmplitude n l (B 0) (B j)) X Y line (q 0)‖ - 1)
        (Cm * spinNoise (b j) ^ 2) := by
  subst j'
  exact hm

private theorem square_from_tower {n L j Q : ℕ} [NeZero L] [NeZero Q] {H P D β A M₀ : ℝ}
    {K : StepRules} {φ : ℝ → ℝ} {Ag : ℕ → ℝ} {F : FormClass} {cg cs Cst : ℝ}
    {σ : ℕ → ℕ → ℝ} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
    {κ : ℕ → Lattice → ℝ} {Cfree : ℕ → Lattice → Lattice → ℝ}
    {O : ℕ → StepOps Lattice Lattice} {ε : ℕ → EdgeCoef} {Cm Pper : ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (hQ : 3 ≤ Q) (hCm : 0 ≤ Cm)
    (hreg : LocRegularRules K φ L Ag A σ)
    (hs : RegularSetup φ K ⟨L, H, P, D, gridTop n L H β⟩ Ag F cg cs Cst A σ β M₀
      b B Y κ Cfree O ε)
    (hj : j ≤ gridTop n L H β) (hmargin : LocMargin L (gridTop n L H β) j Q Q (B j) Pper)
    (hside : ∃ r : ℕ, 0 < r ∧ Q = towerSide L r j 0 ∧
      ∀ k ≤ j, A * (StepScales.mk L H P D (gridTop n L H β) : StepScales n).M k ≤
        (L : ℝ) ^ (j - k) * r)
    (l : ℕ) (hmean : ∀ (r : ℕ) [NeZero r],
      let X := rectChain (towerSide L r j) (towerSide L r j)
      X.IsAdmitted K.grid (⟨L, H, P, D, gridTop n L H β⟩ : StepScales n) A j →
      LocMargin L (gridTop n L H β) j (towerSide L r j 0) (towerSide L r j 0) (B j) Pper →
      ∀ (Y : Lattice) (line : Option (Fin 2 × Fin (L ^ j))),
        SpinLpLe (X.locHistoryLaw (n := n) K.grid b β j) 16
          (fun q => ‖spinMeanHarmonic l 0 (L ^ j)
            (spinAmplitude n l (B 0) (B j)) X Y line (q 0)‖ - 1)
          (Cm * spinNoise (b j) ^ 2)) :
    eLpNorm (fun q => ‖lineMean (n := n) (t := Q) (w := Q) l (L ^ j) q‖) 16
      (torusLaw β Q Q n) ≤ ENNReal.ofReal ((1 + Cm) * spinAmplitude n l (B 0) (B j)) := by
  obtain ⟨r, hr, hQr, hside⟩ := hside
  have : NeZero r := ⟨hr.ne'⟩
  have hAd : (rectChain (towerSide L r j) (towerSide L r j)).IsAdmitted
      K.grid (⟨L, H, P, D, gridTop n L H β⟩ : StepScales n) A j := by
    rw [hs.grid]
    exact rectChain_isAdmitted φ L r r j _ A hj (fun i hi => ⟨hside i hi, hside i hi⟩)
  have hγ := (SpinPredictionBounds.gamma_pos hn hL).le
  have hb (i : ℕ) (hi : i ≤ j) : 1 ≤ b i :=
    Tools.one_le_strength hγ hs.h_large (hs.strength i (hi.trans hj)).1
  have hReg (i : ℕ) (hi : i < j) : (K.grid i).IsRegular Ag ∧ 0 < b i :=
    ⟨by rw [hs.grid]; exact hreg.1, zero_lt_one.trans_le (hb i hi.le)⟩
  have hBj := (hs.strength j hj).2.1
  have hB₀ := (hs.strength 0 (Nat.zero_le _)).2.1
  have hZ : 0 < spinAmplitude n l (B 0) (B j) :=
    Real.rpow_pos_of_pos (div_pos ((inv_pos.mpr (by positivity)).trans_le hBj.2.2.1)
      ((inv_pos.mpr (by positivity)).trans_le hB₀.2.2.1)) _
  have hm := hmean r hAd (by simpa only [← hQr] using hmargin)
  have h := tower_line hn hCm (hb j le_rfl) hZ hAd.compatible hReg hm
  subst Q
  exact h

end PointTailLine

open PointTailLine

theorem PointTailLine.proof_of (hwindow : CountWindow.Stmt) : PointTailLine.Stmt := by
  intro n hn a ε ha hε hεa l hl
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  obtain ⟨Ag, F, cg, cs, Cst, Ls, _, _, _, hLs, setup⟩ :=
    RegularSetupExists.proof n hn φ hφ
  obtain ⟨Lm, _, mean⟩ := SpinMeanCloseness.proof n hn φ hφ F
  let L := 2 ^ (max Ls Lm)
  have hL : max Ls Lm ≤ L := Nat.lt_two_pow_self.le
  have hL8 : 8 ≤ L := hLs.trans ((le_max_left _ _).trans hL)
  have : NeZero L := ⟨by omega⟩
  have hdy : IsDyadic L := ⟨_, rfl⟩
  obtain ⟨K, A, σ, κ, Cfree, O, edge, hA, hreg, P, _, setup⟩ :=
    setup L ((le_max_left _ _).trans hL) hdy
  obtain ⟨D, _, setup⟩ := setup P le_rfl
  obtain ⟨H, M₀, hH, hM₀, setup⟩ := setup D le_rfl
  obtain ⟨Cm, Pm, hCm, _, mean⟩ := mean L ((le_max_right _ _).trans hL) hdy K σ A P D H M₀
    (by linarith) l 16 hl (by norm_num)
  let Pper := max 7 Pm
  have hPper : 7 ≤ Pper := le_max_left _ _
  obtain ⟨Bm, hBm, mean⟩ := mean Pper (le_max_right _ _)
  obtain ⟨Be, hBe, ext⟩ := LocPrefixExtension.proof n L hn (by omega)
    A hA P D M₀ H hM₀.le hH 1 1 one_pos one_pos Pper (by linarith)
  obtain ⟨C₀, βw, hC₀, hβw, window⟩ := hwindow n hn a ha
  obtain ⟨Cs, hCs, transfer⟩ := square_norm C₀ hC₀.le
  obtain ⟨Bp, hBp, period⟩ := MassMeanChord.select_period MassLocalPeriod.proof hn
    (by omega : 2 ≤ L) hdy hH (by decide : 1 ≤ (1 : ℕ)) ha hC₀.le
    1 (by decide) (by linarith : 0 < Pper)
  let T := max Bp (max Bm Be)
  obtain ⟨h, U, βs, hU, hβs, depth⟩ := depth_choice hn (by omega : 2 ≤ L) hH hε (T := T)
  let C := Real.exp C₀ * (1 + Cs) * (1 + Cm) * U ^ spinNu n l
  have hC : 0 < C := by dsimp [C]; positivity
  have hβ₀ : 0 < max βw βs := hβw.trans_le (le_max_left βw βs)
  refine ⟨C ^ 2, max βw βs, pow_pos hC 2, hβ₀, ?_⟩
  intro β hβ
  have hHβ := hβs.trans ((le_max_right βw βs).trans hβ)
  have hβpos : 0 < β := by linarith
  let N := gridTop n L H β
  let j := N - h
  obtain ⟨hh, hcut, hbounds⟩ := depth β ((le_max_right βw βs).trans hβ)
  have hj : j ≤ N := Nat.sub_le ..
  obtain ⟨b, B, Y, hs⟩ := setup H le_rfl β hHβ
  have hrem (i : ℕ) (hi : i ≤ N) := (hs.strength i hi).2
  obtain ⟨hBj, hBU⟩ := hbounds (B j) (hrem j hj).1
  have hBzero : B 0 = β := by
    have h₀ := (hrem 0 (Nat.zero_le N)).1
    apply isRemaining_unique hn h₀
    refine ⟨by simp, h₀.2.1, h₀.2.1, by simp⟩
  have hBpos : 0 < B j := by linarith [hBp.trans (le_max_left _ _ : Bp ≤ T)]
  have hBZ := amplitude_le hn hl hβpos hBpos hBU
  refine ⟨L ^ j, Nat.one_le_pow _ _ (by omega), hcut, ?_⟩
  intro t R _ _ ht hR haR htR htR'
  obtain ⟨p, hp⟩ := LocPressureExists.proof n hn β hβpos
  obtain ⟨hR12, hw⟩ := window β p ((le_max_left βw βs).trans hβ) hp R haR
  have hwin : MassPressureWindow n β p C₀ R := fun t w _ _ _ _ => hw t w
  have hg : MassGridData n L H β B j := ⟨hHβ, hj, fun i hi => (hrem i hi).1⟩
  have had : MassAdmittedSide n L 1 H a C₀ β R := ⟨hR, haR, Or.inr ⟨p, hp, hwin⟩⟩
  obtain ⟨_, _, _, hfit, Q, hQ, hnear, hmar⟩ :=
    period β B j R hg ((le_max_left _ _).trans hBj) had
  have hfit' : 4 * L ^ j ≤ R := by
    have hLpos : 1 ≤ L := by omega
    norm_num at hfit
    nlinarith only [hfit, hLpos]
  have : NeZero Q := ⟨by omega⟩
  have hm : LocMargin L N j Q Q (B j) Pper := hmar j (by omega)
  have hm' := hm
  obtain ⟨d, hd⟩ := hm'
  obtain ⟨J, hJd, hlag, hside⟩ := ext β hHβ B b hrem j d Q Q hQ hQ
    (((le_max_right Bm Be).trans (le_max_right Bp _)).trans hBj) hd
  have hjJ : j ≤ J := by have := hlag j le_rfl; omega
  have hadmit := MassMeanChord.tower_admission
    (s := (⟨L, H, P, D, N⟩ : StepScales n)) (A := A)
    (by omega : 0 < Q) hjJ hJd hd.2.2.1 (fun i hi => (hside i hi).2.2.2.1)
  have hmean (r : ℕ) [NeZero r] := mean N β b B Y κ Cfree (SpinMeanSetup.ofRegular hs)
    0 j (by simpa using hj) (by simpa using
      (((le_max_left Bm Be).trans (le_max_right Bp _)).trans hBj)) r r
  have honQ := square_from_tower hn (by omega : 2 ≤ L) hQ hCm.le hreg hs hj hm hadmit l
    (fun r _ hAd hm => by
      have hh := hmean r (by simpa only [Nat.zero_add] using hAd)
        (by simpa only [Nat.zero_add] using hm)
      exact terminal_congr (Nat.zero_add j) hh.2)
  have honR : eLpNorm (fun q => ‖lineMean (n := n) (t := R) (w := R) l (L ^ j) q‖) 4
      (torusLaw β R R n) ≤ ENNReal.ofReal ((1 + Cs) * ((1 + Cm) *
      spinAmplitude n l (B 0) (B j))) := by
    have hM : 0 ≤ (1 + Cm) * spinAmplitude n l (B 0) (B j) := by
      rw [hBzero]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (div_nonneg hBpos.le hβpos.le) _)
    rcases hnear with rfl | ⟨⟨pr, hpr, hw'⟩, hd, hlo, hhi⟩
    · have := isProbabilityMeasure_torusLaw (n := n) (by omega : 0 < n) β Q Q
      exact (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (4 : ℝ≥0∞) ≤ 16)).trans
        (honQ.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hCs, hM])))
    · have htr := transfer hn hβpos hR hQ hd hlo hhi hpr hw'
        (Nat.one_le_pow _ _ (by omega)) hfit' l
      refine htr.trans ((mul_le_mul' le_rfl honQ).trans ?_)
      rw [← ENNReal.ofReal_mul hCs.le]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [hCs, hM])
  have hrect := rectangle_norm hn hβpos hC₀.le hwin hR12 htR htR'
    (Nat.one_le_pow _ _ (by omega)) hfit' l
  have hnorm := hrect.trans (mul_le_mul' le_rfl honR)
  have hnonneg : 0 ≤ C * β ^ (-spinNu n l) := by dsimp [C]; positivity
  have hlast : eLpNorm (fun q => ‖lineMean (n := n) (t := t) (w := R) l (L ^ j) q‖) 2
      (torusLaw β t R n) ≤ ENNReal.ofReal (C * β ^ (-spinNu n l)) := by
    refine hnorm.trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hBzero]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    calc
      _ = (Real.exp C₀ * (1 + Cs) * (1 + Cm)) * spinAmplitude n l β (B j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hBZ (by positivity)
      _ = _ := by ring
  have hf := (continuous_lineMean (n := n) (t := t) (w := R) (by omega) l (L ^ j)).measurable
  rw [eLpNorm_norm _ hf.aestronglyMeasurable] at hlast
  have hI := integral_norm_sq_le_of_eLpNorm_le hnonneg hf.aestronglyMeasurable hlast
  rw [mul_pow, ← Real.rpow_mul_natCast hβpos.le] at hI
  rw [show -spinNu n l * (2 : ℕ) = -harmonicExponent n l by unfold spinNu; push_cast; ring] at hI
  exact hI

end SigmaModel

