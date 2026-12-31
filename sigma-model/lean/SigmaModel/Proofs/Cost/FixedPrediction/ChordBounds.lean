module

public import SigmaModel.Proofs.Lift.Chords.Window
public import SigmaModel.Proofs.Lift.Chords.Scales
public import SigmaModel.Proofs.Loc.Chords.Closed.LocChords
public import SigmaModel.Proofs.Cost.AngleChord.ChordMoment
public import SigmaModel.Proofs.Cost.AngleChord.Extension
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Statements.Lift.History

/-! Unweighted parent and spatial chord moments on a common history (L4967–L4970).
The margin extension and fixed-moment estimate follow the argument of
`SigmaModel.Proofs.Cost.AngleChord.ParentBounds`. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostFixedPrediction

/-- An unscaled bond or parent difference on a history. -/
@[expose] def chordVector {X : TorusChain} {n J : ℕ} (g : ℕ → StepGrid)
    (i : Fin J) (e : LocChord X i) (q : X.LocHistory J n) : Amb n :=
  match e with
  | .inl f => (X.per i.val).diff (q i.castSucc) f
  | .inr x => (q i.castSucc x : Amb n) -
      q i.succ ((X.per i.val).blockOf (g i) (X.per (i.val + 1)) x)

theorem continuous_chordVector {X : TorusChain} {n J : ℕ} (g : ℕ → StepGrid)
    (i : Fin J) (e : LocChord X i) :
    Continuous (chordVector (n := n) g i e) := by
  cases e with
  | inl f =>
    change Continuous (fun q : X.LocHistory J n => (q i.castSucc ((X.per i).tip f) :
      Amb n) - q i.castSucc f.1)
    fun_prop
  | inr x =>
    change Continuous (fun q : X.LocHistory J n => (q i.castSucc x : Amb n) -
      q i.succ ((X.per i).blockOf (g i) (X.per (i.val + 1)) x))
    fun_prop

/-- All chords up to a given level have the same uniform fixed-order budget in
units of the stiffness of that level. The margin allows continuation past the lag. -/
theorem chord_bounds (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (Ag : ℕ → ℝ)
    (F : FormClass) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ) (κ : ℕ → Lattice → ℝ)
      (Cfree : ℕ → Lattice → Lattice → ℝ),
    LocRegularRules K φ L Ag A σ →
    (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
    ∀ P Dlog M₀ H : ℝ, 1000 ≤ P → 0 < M₀ → 2 ≤ H →
    ∀ p : ℕ, Even p → 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)],
      LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b B Y t w J m₀ →
      Bmin ≤ B m₀ →
      let X := rectChain t w
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      ∀ (k : ℕ), k ≤ m₀ → ∀ (i : Fin J), i.val ≤ k → ∀ e : LocChord X i,
        eLpNorm (chordVector K.grid i e) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (C / Real.sqrt (B k)) := by
  obtain ⟨D, _, hc⟩ := LocChords.proof.1
  obtain ⟨L₀, hc⟩ := hc n hn φ Ag F
  refine ⟨max 3 L₀, le_max_left .., ?_⟩
  intro L _ hL hdy K A σ κ Cfree hr hform hbase htower P Dlog M₀ H hP hM hH p he hp
  have hL₃ : 3 ≤ L := (le_max_left ..).trans hL
  have hL₂ : 2 ≤ L := by omega
  let C₁ := 8 / Real.log 2 + 1
  have hC₁ : 8 / Real.log 2 < C₁ := by dsimp [C₁]; linarith
  have hC₁p : 0 < C₁ := by dsimp [C₁]; positivity
  obtain ⟨c, Kc, b₀, hcp, hKc, hb₀, hc⟩ := hc L hL₂ ((le_max_right ..).trans hL)
    hdy K A σ κ Cfree hr hform hbase htower P Dlog M₀ hP hM.le C₁ hC₁
  let Pmin : ℝ := D + 6
  refine ⟨2 * Kc * (Real.sqrt p + 1), Pmin, by positivity, by positivity, ?_⟩
  intro Pper hPper
  obtain ⟨B₀, hB₀, ext⟩ := LocPrefixExtension.proof n L hn hL₂ (max 3 A)
    (le_max_left ..) P Dlog M₀ H hM.le hH (D + 2 : ℕ) C₁ (by positivity) hC₁p
      Pper (by dsimp [Pmin] at hPper; push_cast; linarith)
  let Bmin := max B₀ (max (2 * M₀ + 2) (M₀ + max b₀ (Real.exp (p + 2))))
  refine ⟨Bmin, hB₀.trans_le (le_max_left ..), ?_⟩
  intro s β b B Y J m₀ t w _ _ history hB X μ k hk i hi e
  have hs := history.1
  have had := history.2.1
  have hJN := had.le
  have hm := history.2.2.2.2.1
  have hprefix := history.2.2.2.2.2.2
  obtain ⟨j, _, hj⟩ := history.2.2.2.2.2.1
  have hsN : s.N = gridTop n L H β := congrArg StepScales.N hs.1
  obtain ⟨J', hJ', hlag, hlong⟩ := ext β hs.2.1 B b
    (fun u hu => (hs.2.2.2 u (by omega)).2) m₀ j (t 0) (w 0)
    history.2.2.1 history.2.2.2.1 ((le_max_left ..).trans hB)
    (by simpa only [hsN] using hj)
  let t' := CostAngleChord.extendSide (t 0) L
  let w' := CostAngleChord.extendSide (w 0) L
  have hJs : J' ≤ s.N := hJ'.trans hj.2.1
  obtain ⟨had', hside⟩ := CostAngleChord.extension_admitted hL₃ hdy
    (NeZero.pos (t 0)) (NeZero.pos (w 0)) φ hJs (max 3 A) (D + 2 : ℕ) D
    rfl hJ' hj.2.2.1 hj.2.2.2.1 b
    (by simpa only [← hs.1] using hlong)
  have had'₀ : (rectChain t' w').IsAdmitted K.grid s A J' := by
    rw [hr.2.1]
    exact ⟨had'.le, had'.compatible, fun u hu => (had'.long u hu).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))⟩
  have hsteps (u : ℕ) (hu : u < s.N) : (K.grid u).IsRegular Ag ∧ 0 < b u := by
    refine ⟨by rw [hr.2.1]; exact hr.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (by simpa only [congrArg StepScales.L hs.1] using
        Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L))
      (by simpa only [congrArg StepScales.H hs.1] using hH) (hs.2.2.2 u hu.le).1)
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J X had.compatible
      (fun u hu => hsteps u (hu.trans_le had.le))).1
  have hBi : B k ≤ B i := SpinPredictionBounds.remaining_anti hn hL₂
    (hs.2.2.2 i (by omega : i.val ≤ s.N)).2.1 (hs.2.2.2 k (by omega)).2.1 hi
  have hBm : B m₀ ≤ B k := SpinPredictionBounds.remaining_anti hn hL₂
    (hs.2.2.2 k (by omega)).2.1 (hs.2.2.2 m₀ (by omega)).2.1 hk
  have hBk := hB.trans hBm
  have hdiff := abs_le.mp (hs.2.2.2 i (by omega)).2.2
  have hbig : M₀ + max b₀ (Real.exp (p + 2)) ≤ B k :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hBk)
  have hbexp : Real.exp (p + 2) ≤ b i := by
    linarith [le_max_right b₀ (Real.exp (p + 2))]
  have hb₀' : b₀ ≤ b i := by linarith [le_max_left b₀ (Real.exp (p + 2))]
  have hbi : 0 < b i := (Real.exp_pos _).trans_le hbexp
  have hlog : (p : ℝ) + 2 ≤ Real.log (b i) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hbexp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 1 ≤ locLag C₁ (b i) := LiftChordProof.lag_pos hC₁p (by linarith)
  have hq : (p : ℝ) ≤ Real.log (b i) ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ Real.log (b i) := by linarith
      _ = Real.log (b i) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsides := rectChain_sides φ L t w J (by rw [← hr.2.1]; exact had.compatible)
  have hsame (u : ℕ) (hu : u ≤ min J J') : t u = t' u ∧ w u = w' u :=
    ⟨(CostAngleChord.extendSide_congr (by omega) (fun v hv => (hsides v hv).1)
      (by omega : u ≤ J)).symm,
     (CostAngleChord.extendSide_congr (by omega) (fun v hv => (hsides v hv).2)
      (by omega : u ≤ J)).symm⟩
  have hwindow := hlag i.val (hi.trans hk)
  change i.val + locLag C₁ (b i) + 2 ≤ J' at hwindow
  have hmoment := LiftChordProof.window_on_history hn had had'₀ hside hsame hsteps
    i (locLag C₁ (b i)) (i.val + locLag C₁ (b i)) (by omega) p
    (ENNReal.ofReal (Kc * Real.sqrt p))
    (ENNReal.ofReal (Kc * Real.exp (-c * Real.log (b i) ^ 8 / p))) (by
      intro N T W _ _ XN hadN hiN hlagN hsideN μN W' hW' hWmem hWpos e'
      exact hc H hH s β b B Y N T W hs hadN ((hprefix N hadN.le).2 _ hadN)
        ⟨i.val, hiN⟩ hb₀' hl hlagN hsideN W' hW' hWmem hWpos p he hp hq e')
    (fun _ => 1) ⟨measurable_const, fun _ _ _ => rfl⟩ (memLp_const 1)
    (.of_forall fun _ => zero_le_one) e
  have hf := continuous_chordVector (n := n) K.grid i e
  have hnorm := CostAngleChord.unscale_chord μ (p := (p : ℝ)) (b := b i)
    (C := Kc) (c := c) (by linarith) hbi (by linarith) hcp.le
    (chordVector K.grid i e) hf.stronglyMeasurable (by
      cases e <;> exact hmoment)
  refine hnorm.trans (ENNReal.ofReal_le_ofReal ?_)
  have hB₂ : 2 * M₀ + 2 ≤ B k :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hBk)
  have hBpos : 0 < B k := by linarith only [hM, hB₂]
  have hbB : B k / 4 ≤ b i := by linarith only [hM, hB₂, hBi, hdiff.1]
  have hroot : Real.sqrt (B k) ≤ 2 * Real.sqrt (b i) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hBpos.le, mul_pow, Real.sq_sqrt hbi.le]
    linarith only [hbB]
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hbi) (Real.sqrt_pos.mpr hBpos)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ Kc * (Real.sqrt p + 1) by positivity)]

end SigmaModel.CostFixedPrediction
