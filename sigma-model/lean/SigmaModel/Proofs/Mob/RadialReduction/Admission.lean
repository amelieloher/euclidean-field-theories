module

public import SigmaModel.Statements.Mob.Radial
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Spin.ActionExpansion.Scales
public import SigmaModel.Proofs.Spin.Prediction.PeriodScales

/-! L5149–L5150 and L5237. Admission and margins for every prefix of the final rectangle. -/

public section

namespace SigmaModel.MobRadialReduction

private theorem prefix_side_div {L : ℕ} [NeZero L] (t k i : ℕ) (hi : i ≤ k) :
    (towerSide L t k 0 : ℝ) / (L : ℝ)^i = (L : ℝ)^(k-i)*t := by
  rw [towerSide,Nat.sub_zero,Nat.cast_mul,Nat.cast_pow]
  have hL : (L:ℝ)^i ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  apply (div_eq_iff hL).mpr
  rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hi]

/-- The rectangular margin permits all the prefixes used by the reduction. -/
theorem reduction_admission {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (A P D M₀ H Pper : ℝ) (hM₀ : 0 < M₀) (hH : 2 ≤ H) (hPper : 5 ≤ Pper) :
    ∃ Bmin > (1:ℝ), ∀ (β : ℝ) (b B : ℕ → ℝ) (k : ℕ)
      (_hβ : H ≤ β)
      (_hsc : ∀ i ≤ gridTop n L H β, IsRemaining n β ((L:ℝ)^i) (B i) ∧ |b i-B i| ≤ M₀),
      Bmin ≤ B k → ∀ (t w : ℕ) [NeZero t] [NeZero w] (φ : ℝ → ℝ),
      MobRectWindow L (gridTop n L H β) k (towerSide L t k 0) (towerSide L w k 0)
        (B k) Pper →
      let s : StepScales n := ⟨L,H,P,D,gridTop n L H β⟩
      let X := rectChain (towerSide L t k) (towerSide L w k)
      X.IsAdmitted (fun _ => ordinaryGrid φ L) s A k ∧
      ∀ i ≤ k, X.IsAdmitted (fun _ => ordinaryGrid φ L) s A i ∧
        LocMargin L s.N i (towerSide L t k 0) (towerSide L w k 0) (B i) Pper := by
  obtain ⟨be,hbe,hext⟩ := LocPrefixExtension.proof n L hn hL (max 3 A)
    (le_max_left _ _) P D M₀ H hM₀.le hH 1 1 zero_lt_one zero_lt_one Pper (by linarith)
  let Bmin := max be (max (2*M₀+4) (2*stiffGamma n L*Pper/Real.log L))
  refine ⟨Bmin,hbe.trans_le (le_max_left _ _),?_⟩
  intro β b B k hβ hsc hBk t w _ _ φ hwindow s X
  have hk := hwindow.1
  obtain ⟨j,hj⟩ := hwindow.2.2.2.2.2
  obtain ⟨J,hJ,hlag,hlong⟩ := hext β hβ B b hsc k j _ _
    hwindow.2.1 hwindow.2.2.1 ((le_max_left _ _).trans hBk) hj
  have hkJ : k ≤ J := by have := hlag k le_rfl; omega
  have had : X.IsAdmitted (fun _ => ordinaryGrid φ L) s A k := by
    apply rectChain_isAdmitted φ L t w k s A hk
    intro i hi
    have hh := hlong i (hi.trans hkJ)
    have hside := mul_le_mul_of_nonneg_right (le_max_right 3 A)
      (Nat.cast_nonneg (α := ℝ) (s.M i))
    refine ⟨hside.trans ?_,hside.trans ?_⟩
    · simpa only [prefix_side_div t k i hi] using hh.2.2.2.1
    · simpa only [prefix_side_div w k i hi] using hh.2.2.2.2
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hgap : 2*stiffGamma n L*Pper ≤ B k*Real.log L := (div_le_iff₀ hlog).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hBk))
  have hbig : 2*M₀+4 ≤ B k := (le_max_left _ _).trans ((le_max_right _ _).trans hBk)
  have hmargin := (SpinPredictionBounds.period_scales hn hL hM₀.le (by linarith : 0 ≤ Pper)
    b B hsc hk hbig hgap).2.2 _ _ ⟨j,hj⟩
  refine ⟨had,fun i hi => ⟨?_,hmargin i hi⟩⟩
  exact had.mono hi

/-- The same sides satisfy the Mob rectangular window condition at every earlier
depth with its inherited margin. -/
theorem MobRectWindow.prefix {L N i k t w : ℕ} {B B' Pper : ℝ}
    (hL : 1 ≤ L) (hi : i ≤ k)
    (h : MobRectWindow L N k t w B Pper)
    (hm : LocMargin L N i t w B' Pper) :
    MobRectWindow L N i t w B' Pper := by
  refine ⟨hi.trans h.1,h.2.1,h.2.2.1,?_,?_,hm⟩
  · exact (Nat.mul_le_mul_left 2 (pow_le_pow_right₀ hL hi)).trans h.2.2.2.1
  · exact (pow_le_pow_right₀ hL hi).trans h.2.2.2.2.1

end SigmaModel.MobRadialReduction
