module

public import SigmaModel.Proofs.Lift.DefectMean.Ratio
public import SigmaModel.Proofs.Lift.OffsetFar.Decay
public import SigmaModel.Proofs.Lift.OffsetFar.Kernel

/-! LiftOffsetFar, L4106–L4109. Expand derivatives of one column into local coefficient
factors and one separated density word, then sum the weighted exponential tail. -/

public section

namespace SigmaModel

open Classical MeasureTheory Tools LiftGrowth LiftOffsetFar
open scoped ENNReal

private theorem offsetFar_aux (hSmooth : LiftOneSmooth.Stmt) : LiftOffsetFar.Stmt := by
  intro n hn φ A F L instL hL hdy K C_L σpoly d c C hK hc hcC
    P Dlog H M₀ hP hH hM₀ Dcut hDcut hFar p a h hp ha hh
  refine ⟨1, zero_lt_one, ?_⟩
  intro Jorder Cjet Cerror hCerror
  obtain ⟨cfar, Cfar, bfar, hcfar, hCfar, hbfar, far⟩ :=
    uniform_far_words hFar n L hn hL K φ A C_L σpoly hK P Dlog hP (h + 1) (2 * p)
      (by linarith)
  obtain ⟨Q, hQ, hratio⟩ := LiftDefectMean.history_ratio hn hL hH hM₀.le
  obtain ⟨E, Kjet, bjet, hKjet, hbjet, jet⟩ :=
    uniform_smooth hSmooth n L hn hL φ A F σpoly C_L d c C Q hc hcC hQ (h + 1) Jorder Cjet
  obtain ⟨brange, hbrange, range⟩ :=
    LiftOneRange.proof n hn L hL φ A F σpoly C_L d Cjet Jorder
  obtain ⟨N₀, hN₀, count⟩ := columnSupport_card n
  obtain ⟨blog, hblog, logBound⟩ := log_small h
  let N := N₀ + 2
  let rate := cfar / (2 * L * 2 ^ Dcut)
  let Kpoint := (N * (h + 2) * Kjet) ^ (h + 1) * (2 * Cfar)
  obtain ⟨W, hW, tail⟩ := weighted_tail h Dcut ((36 + E) * (h + 1)) a rate Kpoint ha
    (by dsimp [rate]; positivity) (by dsimp [Kpoint, N]; positivity)
  let P₀ : ℝ := (max 30 (Dcut + 2) : ℕ) + 4
  refine ⟨W, P₀, hW, by dsimp [P₀]; positivity, ?_⟩
  intro Pper hPper
  obtain ⟨Bext, hBext, sides⟩ := margin_sides hn hL hdy φ K hK.2.1 C_L P Dlog H M₀
    hH hM₀.le Dcut Pper (by dsimp [P₀] at hPper; linarith)
  let γ := stiffGamma n L
  have hγ : 0 ≤ γ := stiffGamma_nonneg hn (by omega)
  let bmin := 1 + bfar + bjet + brange + blog + 2 * M₀ + 2 * γ +
    2 * (L : ℝ) * 2 ^ (Dcut + 1) + 4 * L
  have hbjet' : 0 < bjet := (Real.exp_pos 1).trans hbjet
  have hbrange' : 0 < brange := (Real.exp_pos 1).trans hbrange
  have hLnon : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hscaleNon : 0 ≤ 2 * (L : ℝ) * 2 ^ (Dcut + 1) := by positivity
  let B₀ := max Bext (M₀ + bmin)
  refine ⟨B₀, hBext.trans_le (le_max_left ..), ?_⟩
  intro s β b B Y κ Cf J m₀ t w _ _ _ _ _ hist hB X μ i hi D hmatch hlocal horder hupper
    hspec _ included τ
  have hs := hist.1
  have had := hist.2.1
  have hm := hist.2.2.2.2.1
  have hmN : m₀ ≤ s.N := hm.le.trans had.le
  have hlarge (j : ℕ) (hj : j ≤ m₀) : bmin ≤ b j :=
    LiftChordProof.strength_lower hn hL hs hmN hj ((le_max_right ..).trans hB)
  have hbmin : 1 ≤ bmin := by dsimp [bmin]; linarith
  have hbi := hlarge i hi.le
  have hbn := hlarge (i.val + 1) (by omega)
  have hb : 1 ≤ b i := hbmin.trans hbi
  have hbnext : 0 < b (i.val + 1) := zero_lt_one.trans_le (hbmin.trans hbn)
  have hcomp : b (i.val + 1) ≤ 2 * b i := by
    have hB' := abs_le.mp (hs.2.2.2 (i.val + 1) (by omega)).2.2
    have hnear := LiftChordProof.adjacent_strength hn hL hs (by omega : i.val + 1 ≤ s.N)
      (by dsimp [bmin] at hbn; linarith)
    have hnear' : b (i.val + 1) - b i ≤ 2 * M₀ + 2 * γ := (abs_le.mp hnear).2
    dsimp [bmin] at hbi
    linarith
  have hside := sides s β b B Y J m₀ t w hist ((le_max_left ..).trans hB)
  have setup : ChainSetup n L X K.grid A b J :=
    chainSetup hn hL (congrArg StepScales.L hs.1) (by simpa [hs.1] using hH) had.le
      (fun k hk => (hs.2.2.2 k (hk.trans had.le)).1) had.compatible
      (fun k _ => by rw [hK.2.1]; exact hK.1)
  have hgrid : D.grid = K.grid i := by rw [LiftStepData.grid, hmatch.1, hmatch.2.1]
  have hstrength : D.strength = b i := hmatch.2.2.1
  have hsideGrid : (K.grid i).side = L := by rw [hK.2.1]; rfl
  have hreg : D.grid.IsRegular A := by rw [hgrid]; exact setup.regular i i.isLt
  have hperiod : LiftPatchPeriod D X i := by
    refine ⟨by rw [hgrid]; exact setup.compatible i i.isLt, ?_⟩
    rw [hstrength]
    apply Periods.long_square
    · exact (pow_le_pow_left₀ (Real.log_nonneg hb)
        (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)]) 30).trans
        (hside i hi.le).2.1
    · exact (pow_le_pow_left₀ (Real.log_nonneg hb)
        (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)]) 30).trans
        (hside i hi.le).2.2
  have hcov V : (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef := by
    rw [hupper]
    exact (LiftGaussian.proof c C hc hcC _ _ (hspec V)).1
  have hq := hratio hist (hBext.le.trans ((le_max_left ..).trans hB)) i hi
  have hjet := jet D (by rw [hstrength]; dsimp [bmin] at hbi; linarith)
    horder hlocal hupper hspec (by rw [hstrength, hmatch.2.2.2.1]; exact hq.1)
    (by rw [hstrength, hmatch.2.2.2.1]; exact hq.2) X i hperiod
  have hrange := range D (by rw [hstrength]; dsimp [bmin] at hbi; linarith)
    horder hlocal hcov X i hperiod
  let k := ⌈N₀ * b i ^ 36⌉₊ + 1
  have hcard (a : LiftLabel (X.Grp (i.val + 1)) n) :
      (columnSupport X D.grid i (Real.log D.strength) a).card + 1 ≤ k := by
    rw [hstrength]
    have hc := count X D.grid i hperiod.1 (b i) hb a
    have hceil := hc.trans (Nat.le_ceil _)
    exact Nat.add_le_add_right (by exact_mod_cast hceil) 1
  have hk : (k : ℝ) ≤ N * b i ^ 36 := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ N₀ * b i ^ 36 by positivity)
    dsimp [k, N]
    push_cast
    nlinarith [one_le_pow₀ hb (n := 36)]
  have data : ComponentData X i (K.grid i) (D.kernel X i) (Real.log (b i))
      (Kjet * b i ^ E) (h + 1) k := by
    have h := component_data hn X i D (Kjet * D.strength ^ E)
      (by rw [hstrength]; exact one_le_mul_of_one_le_of_one_le hKjet (one_le_pow₀ hb))
      k hreg.lawful hperiod hcard hrange hjet
    rwa [hgrid, hstrength] at h
  have hrec := rectChain_sides φ L t w J (by rw [← hK.2.1]; exact had.compatible)
  have hav := hist.available
  have hword (j : Fin (J + 1)) (hj : j = i.castSucc ∨ j = i.succ)
      (word : LocWord (X.Grp j) n) (l : ℕ) (hlen : 2 ≤ word.length)
      (hlen' : word.length ≤ h + 1) (hu : word.IsUnit)
      (hd : ∃ a ∈ word, ∃ a' ∈ word, l ≤ (X.per j).graphDist a.1 a'.1)
      (hsep : b j.val ^ (Dcut + 1) ≤ (l : ℝ)) :
      eLpNorm (fun q : X.LocHistory J n => locWordDeriv word
        (X.locAction K.grid b β j.val) (q j)) (ENNReal.ofReal (2 * p)) μ ≤
        ENNReal.ofReal (Cfar * Real.exp (-cfar * l / b j.val ^ Dcut)) := by
    have hjm : j.val ≤ m₀ := by rcases hj with rfl | rfl <;> simp <;> omega
    have hbj := hlarge j hjm
    have hscale : LocScaleRange n L P Dlog s j (b j) :=
      ⟨congrArg StepScales.L hs.1, congrArg StepScales.P hs.1, congrArg StepScales.D hs.1,
        by simpa [hs.1] using hH, hjm.trans hmN, (hs.2.2.2 j (hjm.trans hmN)).1⟩
    have hmeas := (LocActionDerivative.proof n hn A (4 + 2 * γ) setup.one_le_Q
      word.length (by omega)).choose_spec.2 K.grid X b β J setup.compatible hs.2.2.1
        setup.one_le setup.regAll j (by omega) word rfl hu |>.1
    rw [marginal_norm X K.grid b β A hn setup.compatible setup.steps j _ _ hmeas]
    exact far s β b Y j t w hs.2.2.1 (fun k hk => setup.one_le k (by omega))
      (fun k hk => hrec k (by omega)) hscale
      (fun k hk => (hs.2.2.2 k (by omega)).1)
      (by dsimp [bmin] at hbj; linarith) (hside j hjm).1
      (Or.inr fun k hk => hav k (by omega)) word l hlen hlen' hu hd hsep
  have hpoint := pointwise_decay hn (by omega : 0 < h) hL X i K.grid b β A (D.kernel X i)
    N Kjet Cfar cfar (by dsimp [N]; positivity) (by linarith) hCfar hcfar data
    setup.steps hsideGrid hb hbnext hcomp hk
    (logBound _ (by dsimp [bmin] at hbi; linarith))
    (by dsimp [bmin] at hbi; linarith) (by dsimp [bmin] at hbi; linarith)
    (2 * p) (by linarith) hword
  unfold TorusChain.liftOffsetNormOn
  simp only [included, offsetRadius_eq]
  apply tail (X.per (i.val + 1)) (b i) hb
  intro z hz
  apply iSup_le
  intro Y₀
  exact hpoint τ z (by rwa [offsetRadius_eq]) Y₀

/-- e.lift.offset, far offsets, L4106–L4109. -/
theorem LiftOffsetFar.proof_of (hSmooth : LiftOneSmooth.Stmt) : LiftOffsetFar.Stmt :=
  offsetFar_aux hSmooth

end SigmaModel
