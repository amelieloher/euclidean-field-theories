module

public import SigmaModel.Statements.Mob.Direction
public import SigmaModel.Proofs.Loc.Chords.Closed.LocChords
public import SigmaModel.Proofs.Cost.AngleChord.Extension
public import SigmaModel.Proofs.Cost.AngleChord.ChordMoment
public import SigmaModel.Proofs.Cost.AngleTensor.Rectangles
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Tools.History.Norms

/-! The spatial chord at the terminal level of the cell, L5282 and L3027–L3034. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobMeanProof

open CostAngleChord

noncomputable section

/-- A spatial chord observable is determined by the marginal at its level. -/
theorem spatial_norm_transport {n J j : ℕ} (hn : 3 ≤ n)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (Ag : ℕ → ℝ)
    (t w t' w' : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
    [∀ i, NeZero (t' i)] [∀ i, NeZero (w' i)]
    (hX : (rectChain t w).IsCompatible g J) (hX' : (rectChain t' w').IsCompatible g j)
    (hr : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hr' : ∀ i < j, (g i).IsRegular Ag ∧ 0 < b i) (hj : j ≤ J)
    (hs : ∀ i ≤ j, t i = t' i ∧ w i = w' i) (p C : ℝ≥0∞)
    (h : eLpNorm (fun q : (rectChain t w).LocHistory J n =>
        (q ⟨j, by omega⟩ 0 : Amb n) - q ⟨j, by omega⟩ (1, 0)) p
        ((rectChain t w).locHistoryLaw g b β J) ≤ C) :
    eLpNorm (fun q : (rectChain t' w').LocHistory j n =>
        (q (Fin.last j) 0 : Amb n) - q (Fin.last j) (1, 0)) p
        ((rectChain t' w').locHistoryLaw g b β j) ≤ C := by
  let F (a c : ℕ) (q : Config (Site a c) n) := (q 0 : Amb n) - q (1, 0)
  have hF (a c : ℕ) : Continuous (F a c) := by unfold F; fun_prop
  rw [Tools.history_level_eLpNorm hn hX hr ⟨j, by omega⟩ p (F (t j) (w j))
    (hF _ _).measurable.aestronglyMeasurable] at h
  rw [Tools.history_level_eLpNorm hn hX' hr' (Fin.last j) p (F (t' j) (w' j))
    (hF _ _).measurable.aestronglyMeasurable]
  exact rectChain_level_congr g b β j t w t' w' hs
    (fun a c _ _ Z f => eLpNorm (F a c) p
      ((productUnif (Site a c) n).withDensity fun q => ENNReal.ofReal (f q / Z)) ≤ C) h

/-- Admission and the fixed-order adjacent chord estimate at depth j. -/
theorem spatial_bounds (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (Ag : ℕ → ℝ)
    (F : FormClass) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ) (κ : ℕ → Lattice → ℝ)
      (Cfree : ℕ → Lattice → Lattice → ℝ),
    LocRegularRules K φ L Ag A σ →
    (∀ k, IsForm F (κ k)) → κ 0 = laplaceForm → IsFreeTower K.grid κ Cfree →
    ∀ P Dlog M₀ H : ℝ, 1000 ≤ P → 0 < M₀ → 2 ≤ H →
    ∀ p : ℕ, Even p → 2 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n),
      let s : StepScales n := ⟨L, H, P, Dlog, gridTop n L H β⟩
      LocChordScales s L P Dlog H M₀ β b B →
      (∀ j ≤ s.N, K.HasPrefix s A β b Y j) →
      ∀ (j R W : ℕ) [NeZero R] [NeZero W], Bmin ≤ B j →
      MobRectWindow L s.N j R W (B j) Pper →
      ∃ (t w : ℕ) (ht : 0 < t) (hw : 0 < w),
        letI : NeZero t := ⟨ht.ne'⟩
        letI : NeZero w := ⟨hw.ne'⟩
        let a := towerSide L t j
        let c := towerSide L w j
        let X := rectChain a c
        a 0 = R ∧ c 0 = W ∧ X.IsAdmitted K.grid s A j ∧
        eLpNorm (fun q : X.LocHistory j n =>
          (q (Fin.last j) 0 : Amb n) - q (Fin.last j) (1, 0))
          (ENNReal.ofReal p) (X.locHistoryLaw K.grid b β j) ≤
          ENNReal.ofReal (C / Real.sqrt (B j)) := by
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
  intro β b B Y s hs hprefix j R W _ _ hBj margin
  obtain ⟨hjN, hR, hW, _, _, u, hu⟩ := margin
  obtain ⟨J, hJ, hlag, hlong⟩ := ext β hs.2.1 B b
    (fun k hk => (hs.2.2.2 k hk).2) j u R W hR hW ((le_max_left ..).trans hBj) hu
  let t := extendSide R L
  let w := extendSide W L
  let X := rectChain t w
  obtain ⟨had, hside⟩ := extension_admitted hL₃ hdy (NeZero.pos R) (NeZero.pos W)
    φ (hJ.trans hu.2.1) (max 3 A) (D + 2 : ℕ) D rfl hJ hu.2.2.1 hu.2.2.2.1 b hlong
  have had' : X.IsAdmitted K.grid s A J := by
    rw [hr.2.1]
    exact ⟨had.le, had.compatible, fun k hk => (had.long k hk).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))⟩
  have hlag' := hlag j le_rfl
  have hjJ : j < J := by omega
  have hreg (k : ℕ) (hk : k < J) : (K.grid k).IsRegular Ag ∧ 0 < b k := by
    refine ⟨by rw [hr.2.1]; exact hr.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH (hs.2.2.2 k
        (hk.le.trans had'.le)).1)
  let μ := X.locHistoryLaw (n := n) K.grid b β J
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J X had'.compatible hreg).1
  have hdiff := abs_le.mp (hs.2.2.2 j hjN).2.2
  have hbig : M₀ + max b₀ (Real.exp (p + 2)) ≤ B j :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hBj)
  have hbexp : Real.exp (p + 2) ≤ b j := by
    linarith [le_max_right b₀ (Real.exp (p + 2))]
  have hb₀' : b₀ ≤ b j := by linarith [le_max_left b₀ (Real.exp (p + 2))]
  have hbj := (Real.exp_pos _).trans_le hbexp
  have hlog : (p : ℝ) + 2 ≤ Real.log (b j) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hbexp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 1 ≤ locLag C₁ (b j) := by
    unfold locLag
    exact Nat.one_le_ceil_iff.mpr (mul_pos hC₁p (Real.log_pos (by linarith)))
  have hq : (p : ℝ) ≤ Real.log (b j) ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ Real.log (b j) := by linarith
      _ = Real.log (b j) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmoment := hc H hH s β b B Y J t w hs had'
    ((hprefix J had'.le).2 X had') ⟨j, hjJ⟩ hb₀' hl (by
      change j + locLag C₁ (b j) ≤ J
      unfold locLag
      omega)
    (fun k _ hk => hside k (by
      change k ≤ j + locLag C₁ (b j) at hk
      unfold locLag at hk
      omega))
    (fun _ => (1 : ℝ)) ⟨measurable_const, fun _ _ _ => rfl⟩ (memLp_const 1)
    (.of_forall fun _ => zero_le_one) p he hp hq (.inl (0, 0))
  let f : X.LocHistory J n → Amb n := fun q =>
    (q ⟨j, by omega⟩ 0 : Amb n) - q ⟨j, by omega⟩ (1, 0)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hfun : locChord K.grid b (X := X) ⟨j, hjJ⟩ (.inl (0, 0)) =
      fun q : X.LocHistory J n => Real.sqrt (b j) * ‖f q‖ := by
    funext q
    change Real.sqrt (b j) * ‖(X.per j).diff (q ⟨j, by omega⟩) (0, 0)‖ =
      Real.sqrt (b j) * ‖f q‖
    have ht : (X.per j).tip (0, 0) = (1, 0) := by
      simp [Periods.tip, Periods.step, Periods.square, unitStep, X]
    rw [Periods.diff, ht, norm_sub_rev]
  dsimp only at hmoment
  rw [hfun] at hmoment
  have hnorm := unscale_chord μ (p := (p : ℝ)) (b := b j) (C := Kc) (c := c)
    (by linarith) hbj (by linarith) hcp.le f hf.stronglyMeasurable hmoment
  have hB₂ : 2 * M₀ + 2 ≤ B j :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hBj)
  have hB : 0 < B j := by linarith
  have hbB : B j / 4 ≤ b j := by linarith
  have hroot : Real.sqrt (B j) ≤ 2 * Real.sqrt (b j) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hB.le, mul_pow, Real.sq_sqrt hbj.le]
    linarith only [hbB]
  have hestimate : eLpNorm f (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * Kc * (Real.sqrt p + 1) / Real.sqrt (B j)) := by
    refine hnorm.trans (ENNReal.ofReal_le_ofReal ?_)
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hbj) (Real.sqrt_pos.mpr hB)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hroot
      (show 0 ≤ Kc * (Real.sqrt p + 1) by positivity)]
  obtain ⟨hsides, hadj⟩ := CostAngleTensor.tower_prefix had hjJ.le
  let a := towerSide L (t j) j
  let d := towerSide L (w j) j
  have hadj' : (rectChain a d).IsAdmitted K.grid s A j := by
    rw [hr.2.1]
    exact ⟨hadj.le, hadj.compatible, fun k hk => (hadj.long k hk).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))⟩
  refine ⟨t j, w j, NeZero.pos _, NeZero.pos _, ?_, ?_, hadj', ?_⟩
  · rw [(hsides 0 (Nat.zero_le _)).1]
    simp [extendSide, Nat.max_eq_right (by omega : 1 ≤ R)]
  · rw [(hsides 0 (Nat.zero_le _)).2]
    simp [extendSide, Nat.max_eq_right (by omega : 1 ≤ W)]
  exact spatial_norm_transport hn K.grid b β Ag t w a d had'.compatible hadj'.compatible
    hreg (fun i hi => hreg i (hi.trans hjJ)) hjJ.le
    (fun i hi => ⟨(hsides i hi).1.symm, (hsides i hi).2.symm⟩) _ _ hestimate

end

end SigmaModel.MobMeanProof
