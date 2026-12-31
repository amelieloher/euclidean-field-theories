module

public import SigmaModel.Proofs.Lift.Chords.Scales
public import SigmaModel.Proofs.Spin.Smoothing.Scales
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Statements.Lift.Error

/-! The large-strength and period premises needed for the smooth lift in L3990–L3995,
under the history margin of L3809. -/

public section

namespace SigmaModel.LiftDefectMean
open Tools SpinPredictionBounds

/-- The history margin implies the regularity and large patch premises at all earlier levels. -/
theorem history_threshold {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 3 ≤ L)
    {K : StepRules} {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : K.grid = fun _ => ordinaryGrid φ L) (hreg : (ordinaryGrid φ L).IsRegular A)
    {H P Dlog C_L M₀ Pper : ℝ} (hH : 2 ≤ H) (hM : 0 < M₀) (hPper : 2 ≤ Pper)
    (u : ℝ) :
    ∃ Bmin : ℝ, 1 < Bmin ∧
      ∀ {s : StepScales n} {β : ℝ} {b B : ℕ → ℝ} {Y : ℕ → BulkPart ℝ n}
        {J m₀ : ℕ} {t w : ℕ → ℕ} [∀ j, NeZero (t j)] [∀ j, NeZero (w j)],
        LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
        Bmin ≤ B m₀ →
        (∀ k < J, (K.grid k).IsRegular A ∧ 0 < b k) ∧
        ∀ i < m₀, u ≤ b i ∧ (Periods.square (t i) (w i)).Long (Real.log (b i) ^ 30) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (LocScore.logPower_eventually_le 30 (a := 1) (ε := 1) (by norm_num) (by norm_num))
  let v := max u T
  let Q := 2 * stiffGamma n L * Pper / Real.log L
  let Bmin := max (2 * M₀ + 4) (max (M₀ + v) Q)
  refine ⟨Bmin, by dsimp [Bmin]; linarith [le_max_left (2 * M₀ + 4) (max (M₀ + v) Q)], ?_⟩
  intro s β b B Y J m₀ t w _ _ hist hB
  have hsc := hist.1
  have had := hist.2.1
  have hm : m₀ < J := hist.2.2.2.2.1
  have hmN : m₀ ≤ s.N := hm.le.trans had.le
  have hlarge : 2 * M₀ + 4 ≤ B m₀ := (le_max_left ..).trans hB
  have hBv : M₀ + v ≤ B m₀ := (le_max_left ..).trans ((le_max_right ..).trans hB)
  have hBQ : Q ≤ B m₀ := (le_max_right ..).trans ((le_max_right ..).trans hB)
  have hγ := stiffGamma_nonneg hn (by omega : 1 ≤ L)
  have hsL : s.L = L := congrArg StepScales.L hsc.1
  have hsH : s.H = H := congrArg StepScales.H hsc.1
  refine ⟨fun k hk => ⟨by rw [hg]; exact hreg, ?_⟩, ?_⟩
  · exact zero_lt_one.trans_le (one_le_strength (by rwa [hsL]) (by rwa [hsH])
      (hsc.2.2.2 k (hk.le.trans had.le)).1)
  intro i hi
  have hiN : i ≤ s.N := hi.le.trans hmN
  have hlow := LiftChordProof.strength_lower hn (by omega : 2 ≤ L) hsc hmN hi.le hBv
  refine ⟨(le_max_left ..).trans hlow, ?_⟩
  have hBi := remaining_anti hn (by omega : 2 ≤ L) (hsc.2.2.2 i hiN).2.1
    (hsc.2.2.2 m₀ hmN).2.1 hi.le
  have hBi' : 2 * M₀ + 4 ≤ B i := hlarge.trans hBi
  have hbB : b i ≤ B i ^ 2 := by
    have hh := (abs_le.mp (hsc.2.2.2 i hiN).2.2).2
    nlinarith [mul_nonneg (show 0 ≤ B i - 2 by linarith) (show 0 ≤ B i by linarith)]
  have hlogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hmar : LocMargin L s.N m₀ (t 0) (w 0) (B m₀) Pper := by
    obtain ⟨j, _, hj⟩ := hist.2.2.2.2.2.1
    exact ⟨j, hj⟩
  have hmar' := margin_down hn (by omega : 2 ≤ L) (hsc.2.2.2 i hiN).2.1
    (hsc.2.2.2 m₀ hmN).2.1 hi.le (by linarith : 1 ≤ B m₀)
    (by linarith : 0 ≤ Pper) ((div_le_iff₀ hlogL).mp hBQ) hmar
  have hsides := rectChain_sides φ L t w J (show (rectChain t w).IsCompatible
    (fun _ => ordinaryGrid φ L) J from hg ▸ had.compatible)
  obtain ⟨ht, hw⟩ := SpinSmoothing.margin_patch_sides hL hPper
    (by linarith : 2 ≤ B i) hbB (fun k hk => hsides k (by omega)) hmar'
  have hlog : Real.log (b i) ^ 30 ≤ b i := by
    simpa only [one_mul, Real.rpow_one, show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] using hT (b i) ((le_max_right ..).trans hlow)
  exact Periods.long_square _ _ _ (hlog.trans ht) (hlog.trans hw)

end SigmaModel.LiftDefectMean
