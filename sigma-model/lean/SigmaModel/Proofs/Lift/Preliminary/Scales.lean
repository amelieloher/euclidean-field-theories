module

public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Tools.Chain.Scales
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales
public import SigmaModel.Proofs.Spin.Smoothing.Scales

/-! Strength and period inputs for the one-step bound and logarithmic budget,
L3809, L4044–L4048 and L4260. -/

public section

namespace SigmaModel.LiftPreliminary

open Filter SpinPredictionBounds

/-- Scale consequences needed by the preliminary product proof. -/
structure ScaleData (n L : ℕ) (X : TorusChain) (β M₀ T : ℝ)
    (b B : ℕ → ℝ) (J m : ℕ) : Prop where
  pos : ∀ i ≤ J, 0 < b i
  large : ∀ i ≤ m, T ≤ b i
  remaining : ∀ i ≤ m, IsRemaining n β ((L : ℝ)^i) (B i) ∧ |b i - B i| ≤ M₀
  Blarge : ∀ i ≤ m, T ≤ B i
  Bpos : ∀ i ≤ m, 1 < B i
  increment : ∀ i < m, |b (i+1) - b i| ≤ 2*stiffGamma n L + 2*M₀
  ratio : ∀ i < m, b i / 2 ≤ b (i+1) ∧ b (i+1) ≤ 2*b i
  log_le : ∀ i ≤ m, Real.log (b i) ≤ 2 * (1 + Real.log (B i))
  long : ∀ i ≤ m, (X.per i).Long (Real.log (b i)^30)

/-- A terminal margin and large terminal stiffness give the required patch period
and strength comparisons on every earlier level. -/
theorem scale_data {n L : ℕ} (hn : 3 ≤ n) (hL : 3 ≤ L)
    {φ : ℝ → ℝ} {M₀ Pper : ℝ} (hM : 0 < M₀) (hPper : 2 ≤ Pper)
    (T : ℝ) :
    ∃ B₀ : ℝ, 1 < B₀ ∧
      ∀ {β P Dlog H : ℝ} {s : StepScales n} {b B : ℕ → ℝ} {J m j : ℕ}
        {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)],
        2 ≤ H → J ≤ s.N → m < J →
        LocChordScales s L P Dlog H M₀ β b B →
        (rectChain t w).IsCompatible (fun _ => ordinaryGrid φ L) J →
        LocMarginAt L s.N m j (t 0) (w 0) (B m) Pper →
        B₀ ≤ B m → ScaleData n L (rectChain t w) β M₀ T b B J m := by
  have hL₂ : 2 ≤ L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL₂
  have hγ := gamma_pos hn hL₂
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  obtain ⟨Tlog, htlog⟩ := eventually_atTop.mp
    (Tools.eventually_log_rpow_le 30 (a := 1) (ε := 1) zero_lt_one zero_lt_one)
  let C := 2*stiffGamma n L+2*M₀
  let B₀ := max (2*M₀+4)
    (max (2*max Tlog (max T 2)) (max (4*C) (2*stiffGamma n L*Pper / Real.log L)))
  have hB₀ : 2*M₀+4 ≤ B₀ := le_max_left _ _
  refine ⟨B₀, by linarith, ?_⟩
  intro β P Dlog H s b B J m j t w _ _ hH hJ hm hsc hcomp hmargin hbig
  have hbdata : 2*M₀+4 ≤ B m ∧ 2*max Tlog (max T 2) ≤ B m ∧
      4*C ≤ B m ∧ 2*stiffGamma n L*Pper / Real.log L ≤ B m := by
    simpa only [B₀, max_le_iff] using hbig
  have hmN := hm.le.trans hJ
  have hrem i (hi : i ≤ s.N) := (hsc.2.2.2 i hi).2
  obtain ⟨hscale, hinc, hmar⟩ := period_scales hn hL₂ hM.le (by linarith : 0 ≤ Pper)
    b B hrem hmN hbdata.1 ((div_le_iff₀ hlogL).mp hbdata.2.2.2)
  have hBi (i : ℕ) (hi : i ≤ m) : B m ≤ B i :=
    remaining_anti hn hL₂ (hrem i (hi.trans hmN)).1 (hrem m hmN).1 hi
  have hlarge (i : ℕ) (hi : i ≤ m) : 2*max Tlog (max T 2) ≤ B i :=
    hbdata.2.1.trans (hBi i hi)
  have hbT (i : ℕ) (hi : i ≤ m) : max Tlog (max T 2) ≤ b i := by
    linarith [hlarge i hi, (hscale i hi).2.2.2.1]
  have hBB (i : ℕ) (hi : i ≤ m) : 2 ≤ B i := by
    linarith [hbdata.1, hBi i hi]
  have hblog (i : ℕ) (hi : i ≤ m) :
      Real.log (b i) ≤ 2*(1+Real.log (B i)) := by
    have h := log_comparison hM.le (hbdata.1.trans (hBi i hi)) (hrem i (hi.trans hmN)).2
    linarith [h.2.2.2.2.2.2]
  have hside := rectChain_sides φ L t w J hcomp
  refine ⟨?_, fun i hi => (le_max_left T 2).trans ((le_max_right _ _).trans (hbT i hi)),
    fun i hi => hrem i (hi.trans hmN), ?_, fun i hi => (hscale i hi).2.2.1, hinc,
    ?_, hblog, ?_⟩
  · intro i hi
    have hsL : s.L = L := congrArg StepScales.L hsc.1
    have hsH : s.H = H := congrArg StepScales.H hsc.1
    exact zero_lt_one.trans_le (Tools.one_le_strength (by rw [hsL]; exact hγ.le)
      (by rwa [hsH]) (hsc.2.2.2 i (hi.trans hJ)).1)
  · intro i hi
    have h := hlarge i hi
    have hT : T ≤ max Tlog (max T 2) := (le_max_left T 2).trans (le_max_right _ _)
    have hT' : 2 ≤ max Tlog (max T 2) := (le_max_right T 2).trans (le_max_right _ _)
    linarith
  · intro i hi
    have hb : 2*C ≤ b i := by
      linarith [hbdata.2.2.1, hBi i hi.le, (hscale i hi.le).2.2.2.1]
    obtain ⟨hl, hu⟩ := abs_le.mp (hinc i hi)
    dsimp [C] at hb
    constructor <;> linarith
  · intro i hi
    have hlog : Real.log (b i)^30 ≤ b i := by
      have h := htlog (b i) ((le_max_left _ _).trans (hbT i hi))
      rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.rpow_one, one_mul] at h
      exact h
    have hsq : b i ≤ B i ^ 2 := by
      have hu := (abs_le.mp (hrem i (hi.trans hmN)).2).2
      nlinarith [hBB i hi, hBi i hi, hbdata.1, sq_nonneg (B i - 2)]
    obtain ⟨ht, hw⟩ := SpinSmoothing.margin_patch_sides hL hPper (hBB i hi) hsq
      (fun k hk => hside k (hk.trans_le (hi.trans hm.le)))
      (hmar (t 0) (w 0) ⟨j, hmargin⟩ i hi)
    exact Periods.long_square (t i) (w i) _ (hlog.trans ht) (hlog.trans hw)

/-- The logarithmic weight budget on the admitted prefix, L4260. Constants are
chosen from the numerical scale estimate before the period and inverse order. -/
theorem log_weight_budget {n L : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    (M₀ : ℝ) (hM : 0 ≤ M₀) :
    ∃ Dsum Tsum : ℝ, 0 < Dsum ∧ 1 < Tsum ∧
      ∀ {X : TorusChain} {β T : ℝ} {b B : ℕ → ℝ} {J m : ℕ},
        Tsum ≤ T → m ≤ J → ScaleData n L X β M₀ T b B J m →
        ∀ k ≤ m, ∀ i ≤ k, (∑ j ∈ Finset.Ico i k, |(b j)⁻¹| * (1+Real.log (B j))^2) ≤
          Dsum*(1+Real.log (B i))^3 := by
  let K := 2*stiffGamma n L+2*M₀
  have hK : M₀ ≤ K := by dsimp [K]; linarith [gamma_pos hn hL]
  obtain ⟨Dsum, Tsum, hDsum, hTsum, hbudget⟩ :=
    DriftLogWeightedSums.proof n L hn hL K (hM.trans hK)
  refine ⟨Dsum, Tsum, hDsum, hTsum, ?_⟩
  intro X β T b B J m hT hm hsc k hk i hi
  rcases eq_or_lt_of_le hi with rfl | hi'
  · simp only [Finset.Ico_self, Finset.sum_empty]
    have := Real.log_nonneg (hsc.Bpos i hk).le
    positivity
  have h := hbudget β i k b B hi' (hT.trans (hsc.Blarge k hk))
    (fun j hj => ⟨(hsc.remaining j ((Finset.mem_Icc.mp hj).2.trans hk)).1,
      hsc.pos j (((Finset.mem_Icc.mp hj).2.trans hk).trans hm),
      ((hsc.remaining j ((Finset.mem_Icc.mp hj).2.trans hk)).2).trans hK⟩)
    (fun j hj => hsc.increment j ((Finset.mem_Ico.mp hj).2.trans_le hk))
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j hj
  rw [abs_of_nonneg (inv_nonneg.mpr
    (hsc.pos j (((Finset.mem_Ico.mp hj).2.le.trans hk).trans hm)).le),
    div_eq_mul_inv, mul_comm]

end SigmaModel.LiftPreliminary
