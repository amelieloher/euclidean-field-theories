module

public import SigmaModel.Statements.Mob.Radial
public import SigmaModel.Proofs.Loc.PrefixExtension.Margin
public import SigmaModel.Proofs.Tools.Chain.Setup

/-! Admitted histories for the terminal window in L5149–L5150 and L5173. -/

public section

namespace SigmaModel.MobRadialBounds

theorem tower_div {L : ℕ} [NeZero L] (t k i : ℕ) (hi : i ≤ k) :
    (towerSide L t k 0 : ℝ) / (L : ℝ)^i = (L : ℝ)^(k-i)*t := by
  rw [towerSide, Nat.sub_zero]
  push_cast
  have hL : (L : ℝ)^i ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  rw [div_eq_iff hL, mul_right_comm, ← pow_add, Nat.sub_add_cancel hi]

/-- The advertised margin gives admission of each level in the finite ordinary history. -/
theorem history_window_admission {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (A P D M₀ H Pper : ℝ) (hM₀ : 0 ≤ M₀) (hH : 2 ≤ H) (hPper : 5 ≤ Pper) :
    ∃ T : ℝ, 1 < T ∧ ∀ (β : ℝ) (b B : ℕ → ℝ),
      H ≤ β → (∀ i ≤ gridTop n L H β, IsRemaining n β ((L:ℝ)^i) (B i) ∧
        |b i-B i| ≤ M₀) →
      ∀ k, T ≤ B k → ∀ (t w : ℕ) [NeZero t] [NeZero w],
        let s : StepScales n := ⟨L,H,P,D,gridTop n L H β⟩
        MobRectWindow L s.N k (towerSide L t k 0) (towerSide L w k 0) (B k) Pper →
        ∀ φ : ℝ → ℝ, (rectChain (towerSide L t k) (towerSide L w k)).IsAdmitted
          (fun _ => ordinaryGrid φ L) s A k := by
  obtain ⟨be,hbe,Hext⟩ := LocPrefixExtension.proof n L hn hL (max 3 A)
    (le_max_left _ _) P D M₀ H hM₀ hH 1 1 zero_lt_one zero_lt_one Pper (by linarith)
  refine ⟨be,hbe,?_⟩
  intro β b B hβ hsc k hBk t w _ _ s hw φ
  obtain ⟨j,hj⟩ := hw.2.2.2.2.2
  obtain ⟨J,hJ,hlag,hlong⟩ := Hext β hβ B b hsc k j
    (towerSide L t k 0) (towerSide L w k 0) hw.2.1 hw.2.2.1 hBk hj
  have hkJ : k ≤ J := by have := hlag k le_rfl; omega
  apply rectChain_isAdmitted φ L t w k s A hw.1
  intro i hi
  have hh := hlong i (hi.trans hkJ)
  have hside := mul_le_mul_of_nonneg_right (le_max_right 3 A)
    (Nat.cast_nonneg (α := ℝ) (s.M i))
  exact ⟨hside.trans (by simpa only [tower_div t k i hi] using hh.2.2.2.1),
    hside.trans (by simpa only [tower_div w k i hi] using hh.2.2.2.2)⟩

end SigmaModel.MobRadialBounds
