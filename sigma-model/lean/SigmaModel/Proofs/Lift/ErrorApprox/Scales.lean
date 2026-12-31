module

public import SigmaModel.Proofs.Lift.Chords.Scales
public import SigmaModel.Proofs.Spin.Linear.Window
public import SigmaModel.Proofs.Loc.Near.Scales
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Statements.Lift.Error

/-! Thresholds common to every moment, L3995 and L4064–L4068. -/

public section

open Filter
namespace SigmaModel.LiftErrorApproxProof

theorem chart_threshold (n : ℕ) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀,
      (n+1:ℝ) ≤ Real.log b ∧ 2 ≤ Real.log b ∧
      spinNoise b * (2*Real.log b^60) < 1 ∧
      Real.log b^36 ≤ b ∧ Real.log b^30 ≤ b := by
  obtain ⟨bn,hbn,hn⟩ := SpinLinearBounds.eventual_noise_log_pow_small 60
    (by norm_num : 0 < (1/4:ℝ))
  obtain ⟨bl,hbl⟩ := eventually_atTop.mp (LocNear.log_bounded_by_strength 36
    (by norm_num : 0 < (1:ℝ)))
  let b₀ := max bn (max bl (Real.exp (n+2)))
  refine ⟨b₀,hbn.trans_le (le_max_left ..),?_⟩
  intro b hb
  have hb0 := (Real.exp_pos _).trans_le ((le_max_right ..).trans ((le_max_right ..).trans hb))
  have hl := Real.log_le_log (Real.exp_pos _) ((le_max_right ..).trans ((le_max_right ..).trans hb))
  rw [Real.log_exp] at hl
  have hn' := (hn b ((le_max_left ..).trans hb)).2
  have h36 := hbl b ((le_max_left ..).trans ((le_max_right ..).trans hb))
  rw [one_mul] at h36
  refine ⟨by linarith,by linarith [Nat.cast_nonneg (α := ℝ) n],by nlinarith,
    h36,?_⟩
  exact (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log b) (by decide : 30 ≤ 36)).trans h36

theorem strength_upper_ratio {n L : ℕ} {s : StepScales n} (hsL : s.L = L)
    (hγ : 0 ≤ stiffGamma n L) {b : ℕ → ℝ} {J : ℕ} (hJ : J ≤ s.N)
    (hr : ∀ k ≤ J, s.InRange k (b k)) :
    ∀ i < J, b (i+1) ≤ 4*b i := by
  intro i hi
  have hn : s.N - i = s.N - (i+1)+1 := by omega
  have h : s.h i = s.h (i+1)+stiffGamma n L := by
    simp only [StepScales.h,stepH,hsL]
    rw [hn,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_assoc]
  linarith [(hr i hi.le).1,(hr (i+1) (by omega)).2]

theorem local_budget_mono {n L : ℕ} {D : LiftStepData n L}
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σ : ℕ → ℕ → ℝ}
    {B B' : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ}
    (h : D.IsLocal φ A F σ B d Cjet) (hBB : B ≤ B') :
    D.IsLocal φ A F σ B' d Cjet := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,fun k hk => ⟨(h₅ k hk).1,
    fun p => ((h₅ k hk).2 p).trans hBB⟩,h₆,h₇,h₈,h₉⟩

end SigmaModel.LiftErrorApproxProof
