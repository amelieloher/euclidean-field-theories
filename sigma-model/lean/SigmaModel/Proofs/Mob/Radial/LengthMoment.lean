module

public import SigmaModel.Proofs.Mob.Radial.LengthHistory
public import SigmaModel.Proofs.Mob.Radial.Admitted
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Statements.Spin.Setup

/-! Length estimates on the periods used at calibration, L5263. -/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinPredictionBounds
open scoped ENNReal NNReal

theorem length_moments (hSpin : SpinMeanCloseness.Stmt) :
    ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass),
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (σ : ℕ → ℕ → ℝ) (A P D H M₀ : ℝ),
      0 < A → LocRegularRules K φ L Ag A σ → 2 ≤ H → 0 ≤ M₀ →
    ∀ p : ℝ≥0, 1 ≤ p →
    ∃ C Pmin : ℝ, 0 ≤ C ∧ 0 < Pmin ∧ ∀ Pper ≥ Pmin, ∃ Bmin : ℝ, 1 < Bmin ∧
    ∀ (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ),
    let s : StepScales n := ⟨L,H,P,D,gridTop n L H β⟩
    SpinMeanSetup φ K s A F σ β M₀ b B Y κ C₀ →
    ∀ j ≤ s.N, Bmin ≤ B j → ∀ (t w : ℕ) [NeZero t] [NeZero w],
      MobRectWindow L s.N j t w (B j) Pper →
      ∀ a : Site t w, SpinLpLe (torusLaw β t w n) p
        (fun q => ‖mobMean (mobAmplitude n β (B j)) (square a (L^j)) q‖-1) (C/B j) := by
  intro n hn φ hφ Ag F
  obtain ⟨L₀,hL₀,Hs⟩ := hSpin n hn φ hφ F
  refine ⟨L₀,hL₀,?_⟩
  intro L _ hL hdy K σ A P D H M₀ hA hK hH hM₀ p hp
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨C,P₀,hC,hP₀,Hs⟩ := Hs L hL hdy K σ A P D H M₀ hA 1 p le_rfl hp
  let Pmin := max 5 P₀
  refine ⟨2*C,Pmin,by positivity,by dsimp [Pmin]; positivity,?_⟩
  intro Pper hPper
  obtain ⟨B₀,hB₀,Hs⟩ := Hs Pper ((le_max_right _ _).trans hPper)
  obtain ⟨Ba,hBa,Ha⟩ := history_window_admission hn hL₂ A P D M₀ H Pper hM₀ hH
    ((le_max_left _ _).trans hPper)
  let Bmin := max (max Ba B₀) (2*M₀+4)
  refine ⟨Bmin,hB₀.trans_le ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  intro β b B Y κ C₀ s setup j hj hBj t w _ _ win a
  have hs := setup.2.2.2.2.2.2.2.2.2.2
  have hsc r (hr : r ≤ s.N) := (hs.2.2.2 r hr).2
  have hβ : H ≤ β := hs.2.1
  have hanti r (hr : r ≤ j) : B j ≤ B r :=
    remaining_anti hn hL₂ (hsc r (hr.trans hj)).1 (hsc j hj).1 hr
  have hlog r (hr : r ≤ j) := SpinPredictionBounds.log_comparison hM₀
    ((le_max_right _ _).trans (hBj.trans (hanti r hr))) (hsc r (hr.trans hj)).2
  have hB0 : B 0 = β := by
    have hh := (hsc 0 (Nat.zero_le _)).1
    rw [pow_zero] at hh
    exact isRemaining_unique hn hh (isRemaining_one hh.2.1)
  obtain ⟨r,hr⟩ := win.2.2.2.2.2
  have htd : L^j ∣ t := (pow_dvd_pow L hr.1.le).trans hr.2.2.1
  have hwd : L^j ∣ w := (pow_dvd_pow L hr.1.le).trans hr.2.2.2.1
  obtain ⟨t',rfl⟩ := htd
  obtain ⟨w',rfl⟩ := hwd
  let : NeZero t' := ⟨fun he => (NeZero.ne (L^j*t')) (by rw [he,mul_zero])⟩
  let : NeZero w' := ⟨fun he => (NeZero.ne (L^j*w')) (by rw [he,mul_zero])⟩
  let S := towerSide L t' j
  let W := towerSide L w' j
  have hS : S 0 = L^j*t' := by simp [S,towerSide]
  have hW : W 0 = L^j*w' := by simp [W,towerSide]
  have hwin : MobRectWindow L s.N j (S 0) (W 0) (B j) Pper := by rw [hS,hW]; exact win
  have had : (rectChain S W).IsAdmitted K.grid s A j := by
    rw [setup.1]
    exact Ha β b B hβ hsc j ((le_max_left _ _).trans ((le_max_left _ _).trans hBj))
      t' w' hwin φ
  have hreg r (hr : r < j) : (K.grid r).IsRegular Ag ∧ 0 < b r :=
    ⟨by rw [setup.1]; exact hK.1,zero_lt_one.trans (hlog r hr.le).1⟩
  have hlen := Hs s.N β b B Y κ C₀ setup 0 j (by simpa using hj)
    (by simpa using (le_max_right _ _).trans ((le_max_left _ _).trans hBj)) t' w'
    (by simpa using had) (by simpa using hwin.2.2.2.2.2)
  simp only [Bool.false_eq_true,ite_false,Nat.zero_add] at hlen
  have hlength := hlen.2
  have hht : L^j ≤ S 0 := by linarith [hwin.2.2.2.1]
  have hhw : L^j ≤ W 0 := hwin.2.2.2.2.1
  let G (m : ℕ) : Prop := ∀ z : Lattice,
    SpinLpLe ((rectChain (towerSide L t' m) (towerSide L w' m)).locHistoryLaw
      (n := n) K.grid b β m) p
      (fun q => ‖spinMeanHarmonic 1 0 (L^j) (spinAmplitude n 1 (B 0) (B j))
        (rectChain (towerSide L t' m) (towerSide L w' m)) z none (q 0)‖-1)
      (C*spinNoise (b j)^2)
  have hh₀ : G (0+j) := fun z => hlength z none
  have hh₁ : G j := by simpa only [Nat.zero_add] using hh₀
  have hh := length_history_torus (p := p) (C := C*spinNoise (b j)^2) hn hht hhw
    hB0 had.compatible hreg hh₁
  have hnorm : C*spinNoise (b j)^2 ≤ 2*C/B j := by
    have hb := (hlog j le_rfl).1
    have hB := (hlog j le_rfl).2.1
    rw [noise_sq (zero_lt_one.trans hb)]
    have hh := (hlog j le_rfl).2.2.2.1
    have hInv : (b j)⁻¹ ≤ 2/B j := by
      rw [← one_div]
      exact (div_le_div_iff₀ (zero_lt_one.trans hb) (zero_lt_one.trans hB)).2 (by linarith)
    exact (mul_le_mul_of_nonneg_left hInv hC.le).trans_eq (by ring)
  exact ⟨(hh a).1,(hh a).2.trans (ENNReal.ofReal_le_ofReal hnorm)⟩

end SigmaModel.MobRadialBounds

