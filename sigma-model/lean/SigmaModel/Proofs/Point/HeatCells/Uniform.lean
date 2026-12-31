module

public import SigmaModel.Proofs.Point.HeatCells.Transfer
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Spin.Means.Closed.SpinMeanCloseness
public import SigmaModel.Proofs.Mass.MeanChord.Admitted
public import SigmaModel.Proofs.Mob.Normalizer.Normalizer
public import SigmaModel.Proofs.Mob.Normalizer.Direction
public import SigmaModel.Proofs.Mob.Telescope.Window
public import SigmaModel.Proofs.Cost.TraceLow.Scales
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Statements.Excess.Rectangle
public import SigmaModel.Statements.Spin.Setup

/-! Uniform smooth cell witnesses, L7684–L7704. Choose the moment and period
thresholds before the temperature and cell, using the regular observation data. -/

public section

namespace SigmaModel.PointHeatCells

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- The smooth local direction and its three analytic bounds at the grid stiffness. -/
structure CellWitness (n l R ell : ℕ) [NeZero R] (β B K C : ℝ)
    (o : Site R R) where
  y : (MobOffset ell → Amb n) → Amb n
  H : Amb n → Tensor n l
  smooth_y : ContDiff ℝ (↑(⊤ : ℕ∞)) y
  smooth_H : ContDiff ℝ (↑(⊤ : ℕ∞)) H
  unit_y : ∀ q : Config (MobOffset ell) n, ‖y (ambient q)‖ ≤ 1
  size_H : ∀ z, ‖z‖ ≤ 1 → ‖H z‖ ≤ 1 + 2 * K
  deriv_H : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ H z‖ ≤ K
  length : eLpNorm (fun q =>
    ‖cellAverage l (spinAmplitude n l β B) (mobCellSpins (s := ell) o q)‖ - 1)
      2 (torusLaw β R R n) ≤ ENNReal.ofReal (C / B)
  error : eLpNorm (fun q =>
    cellAverage l (spinAmplitude n l β B) (mobCellSpins (s := ell) o q) -
      H (y (ambient (mobCellSpins o q))))
      2 (torusLaw β R R n) ≤ ENNReal.ofReal (C / Real.sqrt B)
  gradient : eLpNorm (fun q => MassLocalDirection.jacobianSize y (mobCellSpins o q))
    2 (torusLaw β R R n) ≤ ENNReal.ofReal (C / (ell * Real.sqrt (B / β)))

private theorem harmonic_size {n l : ℕ} (hn : 0 < n) {H : Amb n → Tensor n l}
    (he : ∀ e : Sph n, H e = harmonic l e) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖H z - H w‖ ≤ K * ‖z - w‖)
    (z : Amb n) (hz : ‖z‖ ≤ 1) : ‖H z‖ ≤ 1 + 2 * K := by
  let e : Sph n := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  have h := hlip z e hz (by simp)
  have hdist : ‖z - (e : Amb n)‖ ≤ 2 := by
    have hunit : ‖(e : Amb n)‖ = 1 := by simp
    exact (norm_sub_le z (e : Amb n)).trans (by linarith)
  have hsz := norm_harmonic_le l (e : Amb n)
  rw [← he e] at hsz
  calc
    _ = ‖(H z - H e) + H e‖ := by rw [sub_add_cancel]
    _ ≤ ‖H z - H e‖ + ‖H e‖ := norm_add_le _ _
    _ ≤ K * 2 + 1 := add_le_add (h.trans (mul_le_mul_of_nonneg_left hdist hK)) hsz
    _ = _ := by ring

private theorem noise_bounds {b B : ℝ} (hB : 1 ≤ B) (hb : B / 2 ≤ b) :
    spinNoise b ^ 2 ≤ 2 / B ∧ spinNoise b ≤ 2 / Real.sqrt B := by
  have hb' : 0 < b := by linarith
  have hB' : 0 < B := by linarith
  have h₁ : b⁻¹ ≤ 2 / B := by
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hb' hB').2 (by linarith)
  refine ⟨(SpinPredictionBounds.noise_sq hb').trans_le h₁, ?_⟩
  apply (sq_le_sq₀ (SpinPredictionBounds.noise_pos hb').le (by positivity)).mp
  rw [SpinPredictionBounds.noise_sq hb', div_pow, Real.sq_sqrt hB'.le]
  exact h₁.trans (by gcongr; norm_num)

/-- The short history of a cell on a comparison torus satisfies the mean hypotheses. -/
private theorem cell_history_exists {n L R j d J : ℕ} [NeZero L] [NeZero R]
    {s : StepScales n} {A : ℝ} {K : StepRules} {φ : ℝ → ℝ}
    (hjN : j ≤ s.N) (hjJ : j ≤ J) (hJd : J ≤ d) (hd : L ^ d ∣ R)
    (hg : K.grid = fun _ => ordinaryGrid φ L)
    (hside : ∀ k ≤ J, A * s.M k ≤ (R : ℝ) / (L : ℝ) ^ k) :
    ∃ t : ℕ, ∃ _ : NeZero t, R = towerSide L t j 0 ∧
      (rectChain (towerSide L t j) (towerSide L t j)).IsAdmitted K.grid s A j := by
  obtain ⟨t, ht, hR, hts⟩ := MassMeanChord.tower_admission (s := s) (A := A)
    (NeZero.pos R) hjJ hJd hd hside
  let : NeZero t := ⟨ht.ne'⟩
  refine ⟨t, inferInstance, hR, ?_⟩
  rw [hg]
  apply rectChain_isAdmitted φ L t t j s A hjN
  intro k hk
  exact ⟨hts k hk, hts k hk⟩

private theorem witness_from_moments {n l R P ell : ℕ} [NeZero R] [NeZero P]
    (hn : 3 ≤ n) {β B K Jc Cm C₁ Cc Cg : ℝ} (hB : 1 ≤ B) (hβ : 0 < β)
    (hK : 0 ≤ K) (hJc : 0 ≤ Jc) (hCm : 0 ≤ Cm) (hC₁ : 0 ≤ C₁)
    (hCc : 0 ≤ Cc) (hCg : 0 ≤ Cg)
    (Harm : Amb n → Tensor n l) (hHarm : ContDiff ℝ (↑(⊤ : ℕ∞)) Harm)
    (hEq : ∀ e : Sph n, Harm e = harmonic l e)
    (hDer : ∀ z, ‖z‖ ≤ 1 → ‖fderiv ℝ Harm z‖ ≤ K)
    (hLip : ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖Harm z - Harm w‖ ≤ K * ‖z - w‖)
    (transfer : CellTransfer (n := n) (R := R) (P := P) (ell := ell) β 2 Jc)
    (y : (MobOffset ell → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (hyn : ∀ q : Config (MobOffset ell) n, ‖y (ambient q)‖ ≤ 1)
    (hlen : eLpNorm (fun q => ‖cellAverage (ell := ell) l (spinAmplitude n l β B)
      (mobCellSpins 0 q)‖ - 1) 8 (torusLaw β P P n) ≤ ENNReal.ofReal (2 * Cm / B))
    (hdiff : eLpNorm (fun q => cellAverage (ell := ell) l (spinAmplitude n l β B)
      (mobCellSpins 0 q) - Harm (meanDir q (square 0 ell))) 8 (torusLaw β P P n) ≤
        ENNReal.ofReal (2 * (Cm + 2 * K * C₁) / Real.sqrt B))
    (hcP : eLpNorm (fun q => y (ambient (mobCellSpins 0 q)) - meanDir q (square 0 ell))
      8 (torusLaw β P P n) ≤ ENNReal.ofReal (Cc / B))
    (hgP : ∀ o : Site P P, eLpNorm (fun q => MassLocalDirection.jacobianSize y (mobCellSpins o q))
      8 (torusLaw β P P n) ≤ ENNReal.ofReal (n * (1 + Cg) / (ell * Real.sqrt (B / β)))) :
    let C := 1 + Jc * (2 * Cm + 2 * (Cm + 2 * K * C₁) + K * Cc + n * (1 + Cg))
    ∀ o : Site R R, Nonempty (CellWitness n l R ell β B K C o) := by
  let C := 1 + Jc * (2 * Cm + 2 * (Cm + 2 * K * C₁) + K * Cc + n * (1 + Cg))
  have h₁ : Jc * (2 * Cm) ≤ C := by
    dsimp [C]
    nlinarith only [show 0 ≤ Jc * (2 * (Cm + 2 * K * C₁) + K * Cc + n * (1 + Cg)) by
      positivity]
  have h₂ : Jc * (2 * (Cm + 2 * K * C₁) + K * Cc) ≤ C := by
    dsimp [C]
    nlinarith only [show 0 ≤ Jc * (2 * Cm + n * (1 + Cg)) by positivity]
  have h₃ : Jc * (n * (1 + Cg)) ≤ C := by
    dsimp [C]
    nlinarith only [show 0 ≤ Jc * (2 * Cm + 2 * (Cm + 2 * K * C₁) + K * Cc) by positivity]
  have ht := transfer_cell hn (S := spinAmplitude n l β B) transfer
    y hy hyn Harm hHarm.continuous hK (by positivity) (by positivity) (by positivity)
    (by positivity) hLip hlen hdiff hcP hgP
  change ∀ o : Site R R, Nonempty (CellWitness n l R ell β B K C o)
  intro o
  obtain ⟨hlen', hdiff', hg'⟩ := ht o
  refine ⟨⟨y, Harm, hy, hHarm, hyn, harmonic_size (by omega) hEq hK hLip, hDer,
    ?_, ?_, ?_⟩⟩
  · exact hlen'.trans (ENNReal.ofReal_le_ofReal (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h₁ (by linarith)))
  · apply hdiff'.trans
    apply ENNReal.ofReal_le_ofReal
    have hb : 0 < B := by linarith
    have hs := div_le_div_of_nonneg_left hCc (Real.sqrt_pos.mpr hb)
      (Real.sqrt_le_self_iff.mpr (Or.inr hB))
    calc
      _ ≤ Jc * ((2 * (Cm + 2 * K * C₁)) / Real.sqrt B +
          K * (Cc / Real.sqrt B)) := by gcongr
      _ = (Jc * (2 * (Cm + 2 * K * C₁) + K * Cc)) / Real.sqrt B := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h₂ (by positivity)
  · exact hg'.trans (ENNReal.ofReal_le_ofReal (by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h₃ (by positivity)))

/-- Produce moment constants for all grid cells in the target periods. -/
theorem uniform_cell (hclose : MobDirectionCloseness.Stmt)
    (hgram : MobDirectionGram.Stmt) (hwindow : CountWindow.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a) (l : ℕ) (hl : 1 ≤ l) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → IsDyadic L →
    ∃ H K C B₀ : ℝ, 2 ≤ H ∧ 0 < K ∧ 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β : ℝ) (B : ℕ → ℝ) (j R : ℕ) [NeZero R], MassGridData n L H β B j →
      B₀ ≤ B j → 3 ≤ R → a * rBeta n β ≤ R →
      L ^ j ≤ R ∧ ∀ o : Site R R, Nonempty (CellWitness n l R (L ^ j) β (B j) K C o) := by
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hCst, hLs, setup⟩ :=
    RegularSetupExists.proof n hn φ hφ
  obtain ⟨Lm, _, means⟩ := SpinMeanCloseness.proof n hn φ hφ F
  obtain ⟨Lc, _, close⟩ := hclose n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lg, _, gram⟩ := hgram n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Harm, K, hK, hHarm, hEq, hDer, hLip⟩ := harmonic_extension n l (by omega)
  obtain ⟨ρ, hρ⟩ := MobNormalizer.proof.1
  obtain ⟨W, β₀, hW, hβ₀, window⟩ := hwindow n hn a ha
  refine ⟨max Ls (max Lm (max Lc Lg)), by omega, ?_⟩
  intro L hL hdy
  simp only [max_le_iff] at hL
  have hL8 : 8 ≤ L := hLs.trans hL.1
  let : NeZero L := ⟨by omega⟩
  obtain ⟨Rules, A, σ, κ, Cfree, O, ε, hA, hRules, Pcut, hP, setup⟩ :=
    setup L hL.1 hdy
  obtain ⟨Dlog, _, setup⟩ := setup Pcut le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, setup⟩ := setup Dlog le_rfl
  obtain ⟨Hc, hHc, close⟩ := close L hL.2.2.1 hdy Rules A σ (by linarith) hRules
    κ Cfree O ε Pcut Dlog M₀ hP hM₀
  obtain ⟨Hg, hHg, gram⟩ := gram L hL.2.2.2 hdy Rules A σ (by linarith) hRules
    κ Cfree O ε Pcut Dlog M₀ hP hM₀
  let H := max Hs (max Hc Hg)
  have hH : 2 ≤ H := hHs.trans (le_max_left ..)
  obtain ⟨cc, hcc, close⟩ := close H ((le_max_left ..).trans (le_max_right ..))
  obtain ⟨cG, hcG, gram⟩ := gram H ((le_max_right ..).trans (le_max_right ..))
  let c := max cc cG
  have hc : 0 < c := hcc.trans_le (le_max_left ..)
  obtain ⟨Bs, hBs, hsmooth⟩ := MobTelescope.small_epsilon c hc
  obtain ⟨Cm, Pm, hCm, hPm, mean⟩ := means L hL.2.1 hdy Rules σ A Pcut Dlog H M₀
    (by linarith) l 8 hl (by norm_num)
  obtain ⟨C₁, P₁, hC₁, hP₁, mean₁⟩ := means L hL.2.1 hdy Rules σ A Pcut Dlog H M₀
    (by linarith) 1 8 le_rfl (by norm_num)
  obtain ⟨Cc, Pc, hCc, hPc, close⟩ := close c (le_max_left ..) ρ hρ 8 1
    (by norm_num) one_pos
  obtain ⟨Cg, Pg, hCg, hPg, gram⟩ := gram c (le_max_right ..) ρ hρ 8 (by norm_num)
  let Q := max 7 (max Pm (max P₁ (max Pc Pg)))
  have hQ : 7 ≤ Q := le_max_left ..
  obtain ⟨Bm, hBm, mean⟩ := mean Q ((le_max_left ..).trans (le_max_right ..))
  obtain ⟨B₁, hB₁, mean₁⟩ := mean₁ Q
    ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
  obtain ⟨Bc, hBc, close⟩ := close Q
    ((le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))
  obtain ⟨Bg, hBg, gram⟩ := gram Q
    ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))
  obtain ⟨Be, hBe, extend⟩ := LocPrefixExtension.proof n L hn (by omega) A hA
    Pcut Dlog M₀ H hM₀.le hH 1 1 one_pos one_pos Q (by linarith)
  obtain ⟨Jc, hJc, compare⟩ := MassLocalDirection.comparison hn (by omega : 2 ≤ L) hdy
    (mStar := 1) hH le_rfl ha hW.le (by linarith : 0 < Q) (p := 2) le_rfl
  obtain ⟨Bp, hBp, compare⟩ := compare 1 le_rfl
  let T := max Bm (max B₁ (max Bc (max Bg (max Be (max Bp (max Bs (max β₀ (2*M₀+2))))))))
  let C := 1 + Jc * (2 * Cm + 2 * (Cm + 2 * K * C₁) + K * Cc + n * (1 + Cg))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨H, K, C, max 1 T, hH, hK, hC, le_max_left .., ?_⟩
  intro β B j R _ hgrid hB hR hRa
  have hT : T ≤ B j := (le_max_right ..).trans hB
  dsimp [T] at hT
  simp only [max_le_iff] at hT
  have hBj : 1 ≤ B j := (le_max_left ..).trans hB
  have hβ : 0 < β := by linarith [hgrid.1]
  have hβlarge : β₀ ≤ β := hT.2.2.2.2.2.2.2.1.trans ((hgrid.2.2 j hgrid.2.1).le hn)
  obtain ⟨pressure, hp⟩ := LocPressureExists.proof n hn β hβ
  have hside : MassAdmittedSide n L 1 H a W β R :=
    ⟨hR, hRa, Or.inr ⟨pressure, hp, fun t w _ _ _ _ => (window β pressure hβlarge hp
      R hRa).2 t w⟩⟩
  obtain ⟨b, B', Y, hset⟩ := setup H (le_max_left ..) β hgrid.1
  have hset := MassMeanChord.setup_remaining hn hset hgrid.2.2
  obtain ⟨P, hPne, hwin, hfit, transfer⟩ := compare β B j R hgrid hT.2.2.2.2.2.1 hside
  let : NeZero P := hPne
  have hfitP : L ^ j ≤ P := hwin.2.2.2.2.1
  let s : StepScales n := ⟨L, H, Pcut, Dlog, gridTop n L H β⟩
  obtain ⟨d, hd⟩ := hwin.2.2.2.2.2
  obtain ⟨J, hJd, hJ, hJs⟩ := extend β hgrid.1 B b
    (fun k hk => (hset.strength k hk).2) j d P P hwin.2.1 hwin.2.2.1 hT.2.2.2.2.1 hd
  have hjJ : j ≤ J := by have := hJ j le_rfl; omega
  obtain ⟨t, ht, hPt, had⟩ := cell_history_exists (s := s) hgrid.2.1 hjJ hJd hd.2.2.1
    hset.grid (fun k hk => (hJs k hk).2.2.2.1)
  let : NeZero t := ht
  let Sides := towerSide L t j
  have hmargin : LocMargin L s.N j (Sides 0) (Sides 0) (B j) Q := by
    change LocMargin L s.N j (towerSide L t j 0) (towerSide L t j 0) (B j) Q
    rw [← hPt]
    exact hwin.2.2.2.2.2
  have hm := mean s.N β b B Y κ Cfree (SpinMeanSetup.ofRegular hset) 0 j
    (by simpa using hgrid.2.1) (by simpa using hT.1) t t
    (by simpa only [Nat.zero_add] using had) (by simpa only [Nat.zero_add] using hmargin)
  have hm₁ := mean₁ s.N β b B Y κ Cfree (SpinMeanSetup.ofRegular hset) 0 j
    (by simpa using hgrid.2.1) (by simpa using hT.2.1) t t
    (by simpa only [Nat.zero_add] using had) (by simpa only [Nat.zero_add] using hmargin)
  have hBzero : B 0 = β := MobTelescope.remaining_zero hn (hgrid.2.2 0 (Nat.zero_le _))
  have hbj : B j / 2 ≤ b j := by
    have h := abs_le.mp (hset.strength j hgrid.2.1).2.2
    linarith [hT.2.2.2.2.2.2.2.2]
  have hreg (i : ℕ) (hi : i < j) : (Rules.grid i).IsRegular Ag ∧ 0 < b i :=
    ⟨by rw [hset.grid]; exact hRules.1, zero_lt_one.trans_le
      (Tools.one_le_strength (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH
        (hset.strength i (hi.le.trans hgrid.2.1)).1)⟩
  have hZ : 0 < spinAmplitude n 1 β (B j) := by unfold spinAmplitude; positivity
  have hmean := dyadic_mean hn l (p := 8) (by norm_num) hCm.le hC₁.le
    (by linarith : 0 < b j) hBzero hZ Harm hHarm.continuous hEq hK.le hLip
    had.compatible hreg (by simpa only [Nat.zero_add] using hm.1)
    (by simpa only [Nat.zero_add] using hm₁.1)
    (by
      let M (k : ℕ) := SpinLpLe
        ((rectChain (towerSide L t k) (towerSide L t k)).locHistoryLaw (n := n)
          Rules.grid b β k) 8
        (fun q => ‖spinMeanHarmonic l 0 (L ^ j) (spinAmplitude n l (B 0) (B k))
          (rectChain (towerSide L t k) (towerSide L t k)) 0 none (q 0)‖ - 1)
        (Cm * spinNoise (b k) ^ 2)
      have hh := hm.2 0 none
      change M (0 + j) at hh
      rw [Nat.zero_add] at hh
      exact hh)
  have hmeanP :
      eLpNorm (fun q => ‖cellAverage (ell := L ^ j) l (spinAmplitude n l β (B j))
        (mobCellSpins 0 q)‖ - 1) 8 (torusLaw β P P n) ≤
          ENNReal.ofReal (Cm * spinNoise (b j) ^ 2) ∧
      eLpNorm (fun q => cellAverage (ell := L ^ j) l (spinAmplitude n l β (B j))
        (mobCellSpins 0 q) - Harm (meanDir q (square 0 (L ^ j)))) 8
          (torusLaw β P P n) ≤ ENNReal.ofReal ((Cm + 2 * K * C₁) * spinNoise (b j)) := by
    subst P
    simpa only [ENNReal.coe_ofNat] using hmean
  have hsm (i : ℕ) (hi : i ≤ j) : 1 < B i ∧ 3 * c * mobEpsilon (B i) < 1 / 2 := by
    have hbi := hT.2.2.2.2.2.2.1.trans (SpinPredictionBounds.remaining_anti hn
      (by omega : 2 ≤ L) (hgrid.2.2 i (hi.trans hgrid.2.1)) (hgrid.2.2 j hgrid.2.1) hi)
    exact ⟨hBs.trans_le hbi, hsmooth _ hbi⟩
  obtain ⟨hy, hyn⟩ := MobDirectionSmooth.proof n L (by omega) ρ hρ c hc B j hsm
  let y := mobDirection (n := n) (L := L) ρ c B j
  have hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y := hy
  have hyn' (q : Config (MobOffset (L ^ j)) n) : ‖y (ambient q)‖ ≤ 1 := (hyn q).1
  have hcP := close β b B Y hset j hT.2.2.1 P P hwin (0 : Site P P)
  have hcP' : eLpNorm (fun q => y (ambient (mobCellSpins 0 q)) - meanDir q (square 0 (L ^ j)))
      8 (torusLaw β P P n) ≤ ENNReal.ofReal (Cc / B j) := by
    simpa only [y, Real.rpow_neg_one, div_eq_mul_inv, ENNReal.ofReal_ofNat] using hcP
  have hgP (o : Site P P) : eLpNorm (fun q => MassLocalDirection.jacobianSize y (mobCellSpins o q))
      8 (torusLaw β P P n) ≤
        ENNReal.ofReal (n * (1 + Cg) / ((L ^ j : ℕ) * Real.sqrt (B j / β))) := by
    have h := gram β b B Y hset j hT.2.2.2.1 P P hwin o
    have hε : mobEpsilon (B j) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hBj (by norm_num)
    have h' := MassLocalDirection.gram_moment hn hβ (by linarith : 0 < B j)
      (by norm_num : 1 ≤ (8 : ℝ)) hCg (pow_pos (by omega : 0 < L) _) hy o
      (h.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hCg hε)))
    simpa only [ENNReal.ofReal_ofNat] using h'
  have hnoise := noise_bounds hBj hbj
  have hlen := hmeanP.1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hnoise.1 hCm.le))
  have hdiff := hmeanP.2.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hnoise.2 (by positivity :
      0 ≤ Cm + 2 * K * C₁)))
  have htransfer : CellTransfer (n := n) (R := R) (P := P) (ell := L ^ j) β 2 Jc :=
    transfer
  refine ⟨hfit, witness_from_moments hn hBj hβ hK.le (by linarith) hCm.le hC₁.le hCc hCg
    Harm hHarm hEq hDer hLip htransfer y hy hyn' ?_ ?_ hcP' hgP⟩
  · simpa only [← mul_div_assoc, mul_comm Cm 2] using hlen
  · simpa only [← mul_div_assoc, mul_comm (Cm + 2 * K * C₁) 2] using hdiff

end

end SigmaModel.PointHeatCells

