module

public import SigmaModel.Statements.Spin.Setup
public import SigmaModel.Proofs.Loc.Chords.Closed.LocChords
public import SigmaModel.Proofs.Cost.AngleChord.ChordMoment
public import SigmaModel.Proofs.Cost.AngleChord.Extension
public import SigmaModel.Proofs.Cost.AngleChord.ParentTransport
public import SigmaModel.Proofs.Cost.AngleChord.Scales
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! The parent chord bound needed in L5007–L5010, on the original history. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CostAngleChord

theorem parent_bounds (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (Ag : ℕ → ℝ)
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
      ∀ (J : ℕ) (t w : ℕ → ℕ) [∀ i, NeZero (t i)] [∀ i, NeZero (w i)],
      3 ≤ t 0 → 3 ≤ w 0 →
      let X := rectChain t w
      X.IsAdmitted K.grid s A J →
      ∀ (k : ℕ) (hk : k ≤ J), Bmin ≤ B k → LocMargin L s.N k (t 0) (w 0) (B k) Pper →
      ∀ (i : ℕ) (hi : i < k) (x : Lattice),
      eLpNorm (fun q : X.LocHistory J n =>
        (q ⟨i, by omega⟩ ((X.per i).proj x) : Amb n) -
        q ⟨i + 1, by omega⟩ ((X.per i).blockOf (K.grid i) (X.per (i + 1))
          ((X.per i).proj x))) (ENNReal.ofReal p) (X.locHistoryLaw K.grid b β J) ≤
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
  intro β b B Y s hs hprefix J t w _ _ ht hw X had k hk hBk hm i hi x
  obtain ⟨j, hj⟩ := hm
  obtain ⟨J', hJ', hlag, hlong⟩ := ext β hs.2.1 B b
    (fun u hu => (hs.2.2.2 u hu).2) k j (t 0) (w 0) ht hw
    ((le_max_left ..).trans hBk) hj
  let t' := extendSide (t 0) L
  let w' := extendSide (w 0) L
  let X' := rectChain t' w'
  obtain ⟨had', hside⟩ := extension_admitted hL₃ hdy (NeZero.pos (t 0))
    (NeZero.pos (w 0)) φ (hJ'.trans hj.2.1) (max 3 A) (D + 2 : ℕ) D rfl
    hJ' hj.2.2.1 hj.2.2.2.1 b hlong
  have had'₀ : X'.IsAdmitted K.grid s A J' := by
    rw [hr.2.1]
    exact ⟨had'.le, had'.compatible, fun u hu => (had'.long u hu).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))⟩
  have hsteps (u : ℕ) (hu : u < s.N) : (K.grid u).IsRegular Ag ∧ 0 < b u := by
    refine ⟨by rw [hr.2.1]; exact hr.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (Tools.stiffGamma_nonneg hn (by omega : 1 ≤ L)) hH (hs.2.2.2 u hu.le).1)
  have hregular (u : ℕ) (hu : u < J) := hsteps u (hu.trans_le had.le)
  have hregular' (u : ℕ) (hu : u < J') := hsteps u (hu.trans_le had'₀.le)
  let μ := X'.locHistoryLaw (n := n) K.grid b β J'
  let : IsProbabilityMeasure μ :=
    (LocHistoryMarginals.proof n hn K.grid Ag b β J' X' had'₀.compatible hregular').1
  have hlag' := hlag i hi.le
  have hi' : i < J' := by omega
  have hBi : B k ≤ B i := SpinPredictionBounds.remaining_anti hn hL₂
    (hs.2.2.2 i (hi.le.trans (hk.trans had.le))).2.1
    (hs.2.2.2 k (hk.trans had.le)).2.1 hi.le
  have hdiff := abs_le.mp (hs.2.2.2 i (hi.le.trans (hk.trans had.le))).2.2
  have hbig : M₀ + max b₀ (Real.exp (p + 2)) ≤ B k :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hBk)
  have hbexp : Real.exp (p + 2) ≤ b i := by
    linarith [le_max_right b₀ (Real.exp (p + 2))]
  have hb₀' : b₀ ≤ b i := by linarith [le_max_left b₀ (Real.exp (p + 2))]
  have hbi : 0 < b i := (Real.exp_pos _).trans_le hbexp
  have hlog : (p : ℝ) + 2 ≤ Real.log (b i) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hbexp
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 1 ≤ locLag C₁ (b i) := by
    unfold locLag
    exact Nat.one_le_ceil_iff.mpr (mul_pos hC₁p (Real.log_pos (by linarith)))
  have hq : (p : ℝ) ≤ Real.log (b i) ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ Real.log (b i) := by linarith
      _ = Real.log (b i) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hmoment := hc H hH s β b B Y J' t' w' hs had'₀
    ((hprefix J' had'₀.le).2 X' had'₀) ⟨i, hi'⟩ hb₀' hl (by
      change i + locLag C₁ (b i) ≤ J'; unfold locLag; omega)
    (fun u hu₁ hu₂ => hside u (by
      change u ≤ i + locLag C₁ (b i) at hu₂
      unfold locLag at hu₂
      omega))
    (fun _ => (1 : ℝ)) ⟨measurable_const, fun _ _ _ => rfl⟩ (memLp_const 1)
    (.of_forall fun _ => zero_le_one) p he hp hq
    (.inr ((X'.per i).proj x))
  let f : X'.LocHistory J' n → Amb n := fun q =>
    (q ⟨i, by omega⟩ ((X'.per i).proj x) : Amb n) -
      q ⟨i + 1, by omega⟩ ((X'.per i).blockOf (K.grid i) (X'.per (i + 1))
        ((X'.per i).proj x))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hnorm := unscale_chord μ (p := (p : ℝ)) (b := b i) (C := Kc) (c := c)
    (by linarith) hbi (by linarith) hcp.le f hf.stronglyMeasurable hmoment
  clear hc ext hmoment hlong hlag hprefix
  have hcomp : (rectChain t w).IsCompatible (fun _ => ordinaryGrid φ L) J := by
    rw [← hr.2.1]
    exact had.compatible
  have hsides := rectChain_sides φ L t w J hcomp
  have heq := parent_norm_congr hn K.grid b β Ag t w t' w' had.compatible
    had'₀.compatible hregular hregular' i (hi.trans_le hk) hi'
    (fun u hu => ⟨(extendSide_congr (by omega) (fun v hv => (hsides v hv).1)
      (by omega : u ≤ J)).symm,
      (extendSide_congr (by omega) (fun v hv => (hsides v hv).2)
        (by omega : u ≤ J)).symm⟩) x (ENNReal.ofReal p)
  refine heq.trans_le (hnorm.trans (ENNReal.ofReal_le_ofReal ?_))
  have hB₂ : 2 * M₀ + 2 ≤ B k :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hBk)
  have hB : 0 < B k := by linarith only [hM, hB₂]
  have hbB : B k / 4 ≤ b i := by linarith only [hM, hB₂, hBi, hdiff.1]
  have hroot : Real.sqrt (B k) ≤ 2 * Real.sqrt (b i) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hB.le, mul_pow, Real.sq_sqrt hbi.le]
    linarith only [hbB]
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hbi) (Real.sqrt_pos.mpr hB)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ Kc * (Real.sqrt p + 1) by positivity)]

end SigmaModel.CostAngleChord
