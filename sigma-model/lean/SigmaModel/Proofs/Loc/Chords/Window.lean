module

public import SigmaModel.Proofs.Loc.Chords.Recurrence
public import SigmaModel.Proofs.Loc.Chords.Scale
public import SigmaModel.Proofs.Loc.Chords.Spatial
public import SigmaModel.Proofs.Loc.Chords.Terminal
public import SigmaModel.Statements.Loc.Chain
public import SigmaModel.Statements.Loc.DerivativeAssembly
public import SigmaModel.Proofs.Loc.History.Marginals

/-! Preparing `LocChordWindow` for the chord iteration (L3097-L3106). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

private theorem windowBudgetMono {s t a c c₁ K K₁ : ℝ} {m N : ℝ≥0∞}
    (hs : 0 ≤ s) (ht : 3 / 4 * s ≤ t) (ha : 0 < a) (hc₁ : 0 < c₁)
    (hc : c ≤ c₁ * (3 / 4) ^ 8) (hK : 0 ≤ K₁) (hKK : K₁ ≤ K) :
    ENNReal.ofReal (K₁ * Real.sqrt a) * m +
      ENNReal.ofReal (K₁ * Real.exp (-c₁ * t ^ 8 / a)) * N ≤
    ENNReal.ofReal (K * Real.sqrt a) * m +
      ENNReal.ofReal (K * Real.exp (-c * s ^ 8 / a)) * N := by
  have hdecay : c * s ^ 8 ≤ c₁ * t ^ 8 := calc
    _ ≤ (c₁ * (3 / 4) ^ 8) * s ^ 8 := mul_le_mul_of_nonneg_right hc (pow_nonneg hs _)
    _ = c₁ * ((3 / 4) * s) ^ 8 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by gcongr
  have hexp : Real.exp (-c₁ * t ^ 8 / a) ≤ Real.exp (-c * s ^ 8 / a) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ ha.le
    linarith only [hdecay]
  apply add_le_add
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hKK (Real.sqrt_nonneg _))) _
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul hKK hexp (Real.exp_nonneg _) (hK.trans hKK))) _


private theorem terminalLagBudget {s p c K : ℝ} {h : ℕ} {m N d : ℝ≥0∞}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hc : c ≤ 1) (hK : 512 ≤ K)
    (hhalf : (1 / 2 : ℝ) ^ (h - 1) * s ^ 8 ≤ 2)
    (hd : d ≤ ENNReal.ofReal (256 * s ^ 8) * m +
      ENNReal.ofReal (4 * Real.exp (-(s ^ 8) / p)) * N) :
    (1 / 2 : ℝ≥0∞) ^ (h - 1) * d ≤
      ENNReal.ofReal (K * Real.sqrt p) * m +
      ENNReal.ofReal (K * Real.exp (-c * s ^ 8 / p)) * N := by
  let f := (1 / 2 : ℝ≥0∞) ^ (h - 1)
  have hf : f = ENNReal.ofReal ((1 / 2 : ℝ) ^ (h - 1)) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [f]
  have h₁ : f * ENNReal.ofReal (256 * s ^ 8) ≤ ENNReal.ofReal (K * Real.sqrt p) := by
    rw [hf, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hsqrt : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp
    calc
      _ ≤ 512 := by nlinarith only [hhalf]
      _ ≤ K * Real.sqrt p := by nlinarith only [hK, hsqrt,
        mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ K by linarith)]
  have h₂ : f * ENNReal.ofReal (4 * Real.exp (-(s ^ 8) / p)) ≤
      ENNReal.ofReal (K * Real.exp (-c * s ^ 8 / p)) := by
    have hf₁ : f ≤ 1 := pow_le_one₀ (by simp) (by norm_num)
    have hexp : Real.exp (-(s ^ 8) / p) ≤ Real.exp (-c * s ^ 8 / p) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ s ^ 8 by positivity)]
    calc
      _ ≤ 1 * ENNReal.ofReal (4 * Real.exp (-(s ^ 8) / p)) := mul_le_mul_left hf₁ _
      _ ≤ _ := by
        rw [one_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul (by linarith) hexp
          (Real.exp_nonneg _) (by linarith))
  refine (mul_le_mul_right hd f).trans ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_left h₁ m) (mul_le_mul_left h₂ N)


/-- Prepare the recurrence and terminal bound from L3097–L3106. -/
theorem LocChordWindow.proof_of (score : LocChordScore.Stmt) (free : LocFreeMoment.Stmt)
    (traceRows : TraceRows.Stmt) (bondTail : LocBondTail.Stmt) : LocChordWindow.Stmt := by
  classical
  obtain ⟨D, hD, recurrence⟩ := LocChordWindow.recurrenceFromNamed score free traceRows
  refine ⟨D, hD, ?_⟩
  simp only [LocWeightedChords.AtExponent, ite_true]
  intro n hn φ A F
  obtain ⟨L₀, hR⟩ := recurrence n hn φ A F
  refine ⟨L₀, ?_⟩
  intro L _ hL hLL hDyad K C_L σ κ C hK hF hκ hC P Dlog Cstrength hP hstrength C₁ hC₁
  obtain ⟨cr, Kr, br, hcr, hKr, hbr, hRec⟩ :=
    hR L hL hLL hDyad K C_L σ κ C hK hF hκ hC P Dlog Cstrength hP hstrength
  obtain ⟨ct, hct, hT⟩ := LocBondTail.onChain bondTail n L hn hL φ A K C_L σ
    hK.1 hK.2.1 hK.2.2.2.1 hK.2.2.2.2.1 hK.2.2.2.2.2 P Dlog hP
  obtain ⟨_, bt, _, hbt, hTail⟩ := hT 1 zero_lt_one
  let γ := stiffGamma n L
  have hγ : 0 ≤ γ := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL')) (by positivity)
  have hC₁' : 0 ≤ C₁ := (div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))).trans hC₁.le
  let S := max 1 (max (4 * Real.log 8) (4 / (ct * (3 / 4) ^ 16)))
  let threshold := max (8 * max br bt) (max ((4 * γ * (2 * C₁ + 1)) ^ 2) (Real.exp S))
  let c := min 1 (cr * (3 / 4) ^ 8)
  let Kc := max 512 Kr
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  have hKc : 512 ≤ Kc := le_max_left _ _
  have hbmin : 1 < threshold :=
    (Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left 1 _))).trans_le (by
      dsimp [threshold]
      exact (le_max_right _ _).trans (le_max_right _ _))
  refine ⟨c, Kc, threshold, hc, by linarith, hbmin, ?_⟩
  intro H hH s β b B Y J t w _ _ hs had hav i hb hh hj hside W hfuture hLp hW p he hp hpmax
  let X := rectChain t w
  let μ := X.locHistoryLaw (n := n) K.grid b β J
  let h := locLag C₁ (b i)
  let m := locMoment μ (p : ℝ) W (fun _ => 1)
  let N := eLpNorm W 2 μ ^ (p : ℝ)⁻¹
  let budget := ENNReal.ofReal (Kc * Real.sqrt p) * m +
    ENNReal.ofReal (Kc * Real.exp (-c * Real.log (b i) ^ 8 / p)) * N
  let d := fun k : ℕ =>
    if hk : i.val + k ≤ J then
      let j : Fin (J + 1) := ⟨i.val + k, Nat.lt_succ_of_le hk⟩
      ⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b j e)
    else 0
  have hhJ : i.val + h ≤ J := hj
  have hh₁ : 1 ≤ h := hh
  have hL_s : s.L = L := congrArg StepScales.L hs.1
  have hH_s : s.H = H := congrArg StepScales.H hs.1
  have hP_s : s.P = P := congrArg StepScales.P hs.1
  have hD_s : s.D = Dlog := congrArg StepScales.D hs.1
  have hin (k : ℕ) (hk : k ≤ J) : s.InRange k (b k) :=
    (hs.2.2.2 k (hk.trans had.le)).1
  have hpos (k : ℕ) (hk : k ≤ J) : 0 < b k := by
    have hγ_s : 0 ≤ stiffGamma n s.L := by rwa [hL_s]
    have hh_s : 0 < s.h k := by
      unfold StepScales.h stepH
      rw [hH_s]
      have hn₀ : (0 : ℝ) ≤ (s.N - k : ℕ) := by positivity
      linarith [mul_nonneg hγ_s hn₀]
    linarith [(hin k hk).1]
  have hEx : Real.exp S ≤ b i :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have hLog : S ≤ Real.log (b i) := (Real.le_log_iff_exp_le (hpos i i.isLt.le)).mpr hEx
  have hLog₁ : 1 ≤ Real.log (b i) := (le_max_left _ _).trans hLog
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans_le hp₁
  have hRatio (k : ℕ) (hk₁ : i.val ≤ k) (hk₂ : k ≤ i.val + h) :
      b i / 8 ≤ b k ∧ b k ≤ 4 * b i := by
    have hγ_s : 0 ≤ stiffGamma n s.L := by rwa [hL_s]
    have hlarge : (4 * stiffGamma n s.L * (2 * C₁ + 1)) ^ 2 ≤ b i := by
      rw [hL_s]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans hb
    exact LocChordWindow.strengthInLag hC₁' hγ_s hk₁ ((hk₂.trans hhJ).trans had.le)
      hk₂ (hin i i.isLt.le) (hin k (hk₂.trans hhJ))
      ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hEx) hlarge
  have hlogs (k : ℕ) (hk₁ : i.val ≤ k) (hk₂ : k ≤ i.val + h) :
      3 / 4 * Real.log (b i) ≤ Real.log (b k) ∧ Real.log (b k) ≤ 2 * Real.log (b i) := by
    obtain ⟨hlo, hhi⟩ := hRatio k hk₁ hk₂
    exact LocChordWindow.logStrengthInLag (hpos i i.isLt.le)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hLog) hlo hhi
  have hthresh (k : ℕ) (hk₁ : i.val ≤ k) (hk₂ : k ≤ i.val + h) : max br bt ≤ b k := by
    have hb' : 8 * max br bt ≤ b i := (le_max_left _ _).trans hb
    linarith [(hRatio k hk₁ hk₂).1]
  have futureAt (j : Fin J) (hj' : j.val + 1 ≤ i.val + h) : X.IsLocFuture (j.val + 1) W :=
    ⟨hfuture.1, hfuture.2.mono (fun _ hk => hj'.trans hk)⟩
  have recAt (j : Fin J) (hji : i.val ≤ j.val) (hjh : j.val < i.val + h) :
      (∀ e : EdgeOf (X.Grp j), locMoment μ (p : ℝ) W (locChord K.grid b j (.inl e)) ≤
        budget + (1 / 2 : ℝ≥0∞) * (⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b j.succ e))) ∧
      (∀ x : X.Grp j, locMoment μ (p : ℝ) W (locChord K.grid b j (.inr x)) ≤
        budget + ENNReal.ofReal Kr *
          (⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b j.succ e))) := by
    have hj' : br ≤ b j := (le_max_left _ _).trans (hthresh j hji hjh.le)
    have hsidej := hside j hji hjh.le
    have hlogj := hlogs j hji hjh.le
    have hjp := LocChordWindow.momentOrderInLag (zero_le_one.trans hLog₁) hlogj.1 hpmax
    obtain ⟨hsp, hpar⟩ := hRec H hH s β b B Y J t w hs had hav j hsidej hj'
      W (futureAt j (by omega)) hLp hW p he hp hjp
    have hbudget : ENNReal.ofReal (Kr * Real.sqrt p) * m +
        ENNReal.ofReal (Kr * Real.exp (-cr * Real.log (b j) ^ 8 / p)) * N ≤ budget :=
      windowBudgetMono (zero_le_one.trans hLog₁) hlogj.1 hp₀ hcr
        (min_le_right _ _) (zero_le_one.trans hKr) (le_max_right _ _)
    exact ⟨fun e => (hsp e).trans (add_le_add_left hbudget _),
      fun x => (hpar x).trans (add_le_add_left hbudget _)⟩
  have hdIndex (k : ℕ) (hk : i.val + k ≤ J) :
      d k = ⨆ e, locMoment μ (p : ℝ) W
        (locSpatialChord b (⟨i.val + k, Nat.lt_succ_of_le hk⟩ : Fin (J + 1)) e) :=
    dite_eq_left hk
  change (∀ e, locMoment μ (p : ℝ) W (locChord K.grid b i e) ≤
      budget + ENNReal.ofReal Kc * d 1) ∧
    (∀ k, 1 ≤ k → k < h → d k ≤ budget + (1 / 2 : ℝ≥0∞) * d (k + 1)) ∧
    (1 / 2 : ℝ≥0∞) ^ (h - 1) * d h ≤ budget
  refine ⟨?_, ?_, ?_⟩
  · have hd₁ : d 1 = ⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b i.succ e) :=
      hdIndex 1 i.isLt
    rw [hd₁]
    obtain ⟨hs₁, hp₁'⟩ := recAt i le_rfl (by omega)
    intro e
    cases e with
    | inl e =>
      refine (hs₁ e).trans (add_le_add_right (mul_le_mul_left ?_ _) _)
      have hk : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Kc := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1).trans hk
    | inr x =>
      exact (hp₁' x).trans (add_le_add_right (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _) _)
  · intro k _ hk
    let j : Fin J := ⟨i.val + k, by omega⟩
    have hd₀ : d k = ⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b j.castSucc e) :=
      hdIndex k j.isLt.le
    have hd₁ : d (k + 1) = ⨆ e, locMoment μ (p : ℝ) W (locSpatialChord b j.succ e) :=
      hdIndex (k + 1) (by omega)
    rw [hd₀, hd₁]
    exact iSup_le (recAt j (by dsimp [j]; omega) (by dsimp [j]; omega)).1
  · let j : Fin (J + 1) := ⟨i.val + h, Nat.lt_succ_of_le hhJ⟩
    have hbare := hs.2.2.1
    have hcomp := had.compatible
    have hregular (k : ℕ) (hk : k < J) : (K.grid k).IsRegular A ∧ 0 < b k := by
      exact ⟨by rw [hK.2.1]; exact hK.1, hpos k hk.le⟩
    have hmarg := LocHistoryMarginals.proof n hn K.grid A b β J X hcomp hregular
    have hmap := (hmarg.2 j).2.2.2
    have hsides := rectChain_sides φ L t w J (by rwa [← hK.2.1])
    have hbtj : bt ≤ b j := (le_max_right _ _).trans
      (hthresh (i.val + h) (by omega) le_rfl)
    have hrange : LocScaleRange n L P Dlog s j (b j) :=
      ⟨hL_s, hP_s, hD_s, hH_s.symm ▸ hH, hhJ.trans had.le, hin j hhJ⟩
    have hjSide := hside (i.val + h) (by omega) le_rfl
    have hTailJ := hTail s β b Y j t w hbare (fun k hk => hpos k (hk.le.trans hhJ))
      (fun k hk => hsides k (hk.trans_le hhJ)) hrange hbtj hjSide.1 hjSide.2.1
      (Or.inr fun k hk => hav k (hk.trans hhJ))
    have hjlogs := hlogs (i.val + h) (by omega) le_rfl
    have hter : d h ≤ ENNReal.ofReal (256 * Real.log (b i) ^ 8) * m +
        ENNReal.ofReal (4 * Real.exp (-(Real.log (b i) ^ 8) / p)) * N := by
      rw [hdIndex h hhJ]
      apply iSup_le
      intro e
      have hE := (hTailJ {e}).1
      simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, Nat.cast_one,
        mul_one] at hE
      obtain ⟨hS, hbad⟩ := LocChordWindow.spatialChordTail e (hpos j hhJ) hmap (by
        simpa only [neg_mul] using hE)
      have hnonneg := LocChordWindow.spatialChordNonneg (b := b) (n := n) e
      have hZ := LocChordWindow.momentFromTail hfuture.1 hS hp₁ (M := 2 * Real.sqrt (b j))
        (by positivity)
        (fun q hq => by rw [abs_of_nonneg (hnonneg q)]; exact le_of_not_gt hq)
        (fun q => by
          rw [abs_of_nonneg (hnonneg q)]
          exact LocChordWindow.spatialChordBound e q) hbad
      refine hZ.trans (add_le_add ?_ ?_)
      · have hpow : Real.log (b j) ^ 8 ≤ (2 * Real.log (b i)) ^ 8 :=
          pow_le_pow_left₀ (by linarith [hjlogs.1]) hjlogs.2 _
        rw [mul_pow, show (2 : ℝ) ^ 8 = 256 by norm_num] at hpow
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) m
      · have hE' := LocChordWindow.terminalErrorAbsorb (hpos i i.isLt.le) hct hp₀ hLog₁
          (((le_max_right _ _).trans (le_max_right _ _)).trans hLog)
          hjlogs.1 (hRatio (i.val + h) (by omega) le_rfl).2 hpmax
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hE') N
    exact terminalLagBudget hLog₁ hp₁ (min_le_left _ _) hKc
      (LocChordWindow.halfLagPow hC₁ hLog₁ hh₁ (Nat.le_ceil _)) hter

end SigmaModel
