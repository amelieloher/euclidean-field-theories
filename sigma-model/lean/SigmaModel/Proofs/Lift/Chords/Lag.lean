module

public import SigmaModel.Proofs.Lift.Chords.Combine
public import SigmaModel.Proofs.Lift.Chords.Window
public import SigmaModel.Proofs.Lift.Chords.RootBound
public import SigmaModel.Proofs.Loc.Chords.Closed.LocChords
public import SigmaModel.Proofs.Cost.AngleChord.Extension
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! LiftChordLag.Stmt, L3809 and L4276–L4281, also L4671–L4677. The fixed-order
weighted chord estimate is applied on both levels, with the history continued
through the required lags using the margin witness. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open LiftChordProof

private theorem future_mono {X : TorusChain} {J n : ℕ} {k l : ℕ}
    {f : X.LocHistory J n → ℝ} (h : X.IsLocFuture l f) (hk : k ≤ l) :
    X.IsLocFuture k f := by
  refine ⟨h.1, ?_⟩
  intro q q' he
  exact h.2 fun j hj => he j (hk.trans hj)

/-- The margin gives an admitted history through the lag, with the original sides
through the common prefix and the derivative side bounds. -/
private theorem extend_chord_history {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 3 ≤ L)
    (hdy : IsDyadic L) {φ : ℝ → ℝ} {K : StepRules}
    (hgrid : K.grid = fun _ => ordinaryGrid φ L)
    (C_L P Dlog H M₀ : ℝ) (hH : 2 ≤ H) (hM : 0 ≤ M₀)
    (D : ℕ) (C₁ Pper : ℝ) (hC₁ : 0 < C₁) (hPper : (D : ℝ) + 5 < Pper) :
    ∃ Bext : ℝ, 1 < Bext ∧
      ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ l, NeZero (t l)] [∀ l, NeZero (w l)],
        LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
        Bext ≤ B m₀ →
        let t' := CostAngleChord.extendSide (t 0) L
        let w' := CostAngleChord.extendSide (w 0) L
        ∃ J',
          (∀ k ≤ m₀, k + locLag C₁ (b k) + 2 ≤ J') ∧
          (rectChain t' w').IsAdmitted K.grid s C_L J' ∧
          (∀ k < J', LocDerivativeSides D (t' k) (w' k) (b k)) ∧
          ∀ k ≤ min J J', t k = t' k ∧ w k = w' k := by
  obtain ⟨Bext, hBext, ext⟩ := LocPrefixExtension.proof n L hn (by omega) (max C_L 3)
    (le_max_right ..) P Dlog M₀ H hM hH (D + 2 : ℕ) C₁ (by positivity) hC₁
    Pper (by push_cast; linarith)
  refine ⟨Bext, hBext, ?_⟩
  intro s β b B Y J m₀ t w _ _ history hB t' w'
  have hsc := history.1
  have had := history.2.1
  obtain ⟨j, _, margin⟩ := history.2.2.2.2.2.1
  have hsN : s.N = gridTop n L H β := congrArg StepScales.N hsc.1
  obtain ⟨J', hJ', hlag, hlong⟩ := ext β hsc.2.1 B b
    (fun k hk => (hsc.2.2.2 k (by omega)).2) m₀ j (t 0) (w 0)
    history.2.2.1 history.2.2.2.1 hB (by simpa only [hsN] using margin)
  obtain ⟨had', hside⟩ := CostAngleChord.extension_admitted hL hdy
    (NeZero.pos (t 0)) (NeZero.pos (w 0)) φ (hJ'.trans margin.2.1)
    (max C_L 3) (D + 2 : ℕ) D rfl hJ' margin.2.2.1 margin.2.2.2.1 b
    (by simpa only [← hsc.1] using hlong)
  have had'₀ : (rectChain t' w').IsAdmitted K.grid s C_L J' := by
    rw [hgrid]
    exact ⟨had'.le, had'.compatible, fun k hk => (had'.long k hk).mono
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))⟩
  have hsides := rectChain_sides φ L t w J (by rw [← hgrid]; exact had.compatible)
  refine ⟨J', hlag, had'₀, hside, ?_⟩
  intro k hk
  exact ⟨(CostAngleChord.extendSide_congr (by omega) (fun v hv => (hsides v hv).1)
      (by omega : k ≤ J)).symm,
    (CostAngleChord.extendSide_congr (by omega) (fun v hv => (hsides v hv).2)
      (by omega : k ≤ J)).symm⟩

theorem LiftChordLag.proof : LiftChordLag.Stmt := by
  classical
  intro n hn φ Ag F
  obtain ⟨D, _, weighted⟩ := LocChords.proof.1
  obtain ⟨L₀, weighted⟩ := weighted n hn φ Ag F
  refine ⟨max 3 L₀, ?_⟩
  intro L _ hL hL₀ hdy K C_L σpoly hr P Dlog H M₀ a hP hH hM ha
  let C₁ := 8 / Real.log 2 + 1
  have hC₁ : 8 / Real.log 2 < C₁ := by dsimp [C₁]; linarith
  have hC₁p : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁p, ?_⟩
  by_cases hfree : ∃ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
      (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cf
  · obtain ⟨κ, Cf, hform, hbase, htower⟩ := hfree
    obtain ⟨c, Kc, b₀, hc, hKc, hb₀, weighted⟩ := weighted L hL
      ((le_max_right ..).trans hL₀) hdy K C_L σpoly κ Cf hr hform hbase htower
      P Dlog M₀ hP hM.le C₁ hC₁
    obtain ⟨_, _, _, _, _, _, _, fixed⟩ := LocChords.proof.2 c Kc hc hKc
    intro p hp
    obtain ⟨cA, CA, bA, hcA, hCA, hbA, fixed⟩ := fixed (2 * p) (by linarith)
    let A := max 1 (CA ^ p⁻¹)
    let M := 1 + 3 * DriftHighPrediction.latticeExpSum a +
      2 * (Real.exp (a * L) * DriftHighPrediction.latticeExpSum a)
    let C := M ^ 2 * A
    let c' := cA / (32 * p)
    let P₀ : ℝ := (D : ℝ) + 6
    have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
    have hMpos : 0 < M := by
      dsimp [M]
      have := DriftHighPrediction.latticeExpSum_pos ha
      positivity
    refine ⟨C, c', P₀, by dsimp [C]; positivity, by dsimp [c']; positivity,
      by dsimp [P₀]; positivity, ?_⟩
    intro Pper hPper
    obtain ⟨Bext, hBext, ext⟩ := extend_chord_history hn
      (show 3 ≤ L from (le_max_left ..).trans hL₀) hdy hr.2.1
      C_L P Dlog H M₀ hH hM.le D C₁ Pper hC₁p (by dsimp [P₀] at hPper; linarith)
    let γ := stiffGamma n L
    have hγ : 0 ≤ γ := Tools.stiffGamma_nonneg hn (by omega)
    let u := max (Real.exp 2) (max b₀ bA) + (2 * M₀ + 2 * γ)
    let B₀ := max Bext (M₀ + u)
    refine ⟨B₀, hBext.trans_le (le_max_left ..), ?_⟩
    intro s β b B Y κ' Cf' J m₀ t w _ _ _ _ _ history hB X μ
    have hsc := history.1
    have had := history.2.1
    have hJN := had.le
    have hm := history.2.2.2.2.1
    have hprefix := history.2.2.2.2.2.2
    obtain ⟨J', hlag, had'₀, hside, hsame⟩ := ext s β b B Y J m₀ t w history
      ((le_max_left ..).trans hB)
    have hsteps (k : ℕ) (hk : k < s.N) : (K.grid k).IsRegular Ag ∧ 0 < b k := by
      refine ⟨by rw [hr.2.1]; exact hr.1, ?_⟩
      exact zero_lt_one.trans_le (Tools.one_le_strength
        (by simpa only [congrArg StepScales.L hsc.1] using hγ)
        (by simpa only [congrArg StepScales.H hsc.1] using hH)
        (hsc.2.2.2 k hk.le).1)
    let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn K.grid Ag b β J X
      had.compatible (fun k hk => hsteps k (hk.trans_le had.le))).1
    have hlarge (k : ℕ) (hk : k ≤ m₀) : u ≤ b k :=
      strength_lower hn hL hsc (show m₀ ≤ s.N by omega) hk ((le_max_right ..).trans hB)
    have hu₀ : Real.exp 2 ≤ u := by
      dsimp [u]
      linarith [le_max_left (Real.exp 2) (max b₀ bA)]
    have hu₁ : b₀ ≤ u := by
      dsimp [u]
      linarith [le_max_right (Real.exp 2) (max b₀ bA), le_max_left b₀ bA]
    have hu₂ : bA ≤ u := by
      dsimp [u]
      linarith [le_max_right (Real.exp 2) (max b₀ bA), le_max_right b₀ bA]
    have hu₃ : 2 * M₀ + 2 * γ ≤ u := by
      dsimp [u]
      linarith [le_max_left (Real.exp 2) (max b₀ bA), Real.exp_nonneg 2]
    have hlog (k : ℕ) (hk : k ≤ m₀) : 2 ≤ Real.log (b k) :=
      (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (hu₀.trans (hlarge k hk)))).mpr
        (hu₀.trans (hlarge k hk))
    intro i hi f hf hf₂ x r hr'
    have hi' : i.val + 1 < J := by omega
    have hB' : 1 ≤ B (i.val + 1) := by
      have hb := hlarge (i.val + 1) (by omega)
      have hd := abs_le.mp (hsc.2.2.2 (i.val + 1) (by omega)).2.2
      linarith [hu₃, hu₀, Real.add_one_le_exp 2]
    have hdiff := abs_le.mp (adjacent_strength hn hL hsc (by omega) hB')
    have hlo : b i / 2 ≤ b (i.val + 1) := by
      linarith [hu₃.trans (hlarge (i.val + 1) (by omega))]
    have hhi : b (i.val + 1) ≤ 2 * b i := by
      linarith [hu₃.trans (hlarge i hi.le)]
    have hlog' := log_scale (hu₀.trans (hlarge i hi.le))
      (hu₀.trans (hlarge (i.val + 1) (by omega))) hlo hhi
    let W := fun h : X.LocHistory J n => |f h| ^ p
    have hW : X.IsLocFuture (i.val + 2 + locLag (2 * C₁) (b i)) W :=
      ⟨(continuous_abs.measurable.comp hf.1).pow_const p, fun q q' he => by dsimp [W]; rw [hf.2 he]⟩
    have hWmem : MemLp W 2 μ := (weighted_test_memLp (by linarith : 0 < p) hf₂).1
    have hf₁ : MemLp f (ENNReal.ofReal p) μ :=
      hf₂.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
    let budget := ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ +
      ENNReal.ofReal (A * Real.exp (-c' * Real.log (b i) ^ 5)) *
        eLpNorm f (ENNReal.ofReal (2 * p)) μ
    have hbudget : budget ≠ ∞ := by
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf₁.eLpNorm_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf₂.eLpNorm_ne_top⟩
    have hbound (k : Fin J) (hk : k.val ≤ m₀)
        (hfuture : k.val + locLag C₁ (b k) ≤ i.val + 2 + locLag (2 * C₁) (b i))
        (hloglo : 1 / 2 * Real.log (b i) ≤ Real.log (b k)) (e : LocChord X k) :
        eLpNorm (fun h => locChord K.grid b k e h ^ 2 * f h) (ENNReal.ofReal p) μ ≤ budget := by
      have hY := locChord_measurable (n := n) K.grid b k e
      have htest := fixed (X.LocHistory J n) μ (b k) W (locChord K.grid b k e)
        (hu₂.trans (hlarge k hk)) hY hWmem
      apply chord_norm_from_integral hp hCA hcA (by linarith [hlog i hi.le]) hloglo
        hf.1 hY hf₂
      apply htest
      intro q hEven hq hqwin
      have hwin : k.val + locLag C₁ (b k) < J' := by
        have := hlag k hk
        omega
      refine window_on_history hn had had'₀ hside hsame hsteps k
        (locLag C₁ (b k)) (k.val + locLag C₁ (b k)) hwin q
        (ENNReal.ofReal (Kc * Real.sqrt q))
        (ENNReal.ofReal (Kc * Real.exp (-c * Real.log (b k) ^ 8 / q))) ?_
        W (future_mono hW hfuture) hWmem (.of_forall fun _ => by dsimp [W]; positivity) e
      intro N T U _ _ XN hadN hkN hlagN hsideN μN W' hW' hWmem' hWpos'
      exact weighted H hH s β b B Y N T U hsc hadN ((hprefix N hadN.le).2 _ hadN)
        ⟨k.val, hkN⟩ (hu₁.trans (hlarge k hk)) (lag_pos hC₁p (hlog k hk)) hlagN
        hsideN W' hW' hWmem' hWpos' q hEven hq hqwin
    have hFine := hbound i hi.le (by
      have h := lag_comparison hC₁p.le (hlog i hi.le) (hlog i hi.le) (by linarith [hlog i hi.le])
      omega) (by linarith [hlog i hi.le])
    have hOut := hbound ⟨i.val + 1, hi'⟩ (by change i.val + 1 ≤ m₀; omega) (by
      have h := lag_comparison hC₁p.le (hlog i hi.le) (hlog (i.val + 1) (by omega)) hlog'.2
      dsimp
      omega) hlog'.1
    have hconst : eLpNorm f (ENNReal.ofReal p) μ ≤ budget := calc
      _ ≤ ENNReal.ofReal A * eLpNorm f (ENNReal.ofReal p) μ := by
        conv_lhs => rw [← one_mul (eLpNorm f (ENNReal.ofReal p) μ)]
        exact mul_le_mul_left (by simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (le_max_left 1 (CA ^ p⁻¹))) _
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
    have hcombined := combine_chords ha hp i hi' (hsteps i (i.isLt.trans_le had.le)).1.lawful
      (had.compatible i i.isLt) (by linarith [hlog i hi.le]) f hf.1 budget hbudget hconst
      hFine hOut x r hr'
    have hside_grid : (K.grid i).side = L := by rw [hr.2.1]; rfl
    dsimp only at hcombined
    rw [hside_grid] at hcombined
    refine ⟨hcombined.1, hcombined.2.trans_eq ?_⟩
    change ENNReal.ofReal (M ^ 2) * budget = _
    dsimp only [budget, C]
    rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg M),
      ← ENNReal.ofReal_mul (sq_nonneg M)]
    congr 2
    ring
  · intro p hp
    refine ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    intro Pper _
    refine ⟨2, by norm_num, ?_⟩
    intro s β b B Y κ Cf J m₀ t w _ _ hform hbase htower
    exact (hfree ⟨κ, Cf, hform, hbase, htower⟩).elim

end SigmaModel

