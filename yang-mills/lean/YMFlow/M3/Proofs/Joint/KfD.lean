module

public import YMFlow.M3.Proofs.Joint.Fr
public import YMFlow.Lib.Taylor.Taylor40
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Resolvent.RJ2
public import YMFlow.Lib.SUChart.PJ1
public import YMFlow.Lib.Resolvent.XQ2

/-!
# x.joint, helper: the second derivative `𝒦` in transport frames

`Υ(m',m)𝒦(t)(e,e') = H(t)(e,e')exp((ρ+θ'-θ)t ad_X)` (`Kker_ofFrame`), so `𝒦` commutes with the magnetic translations,
with `ad_X` and with the inversion; it decays exponentially in transport frames, since `H(e,e')` does (from
`Σ_X exp(c d(X))‖a_X‖ < ∞`) at the four links `e` which start at `0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Taylor YMFlow.Lib.SUChart

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem smM_frK (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (e e' : Link ℤ) :
    SmM fun t => Lib.Resolvent.Psi W X t e e' := (HH_smooth W hX e e').mul (smoothM_Ex X _)

theorem Kt_eq_frK (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (t : ℝ) (e e' : Link ℤ) :
    Kt W X t e e' = Upsilon X t (midpt e) (midpt e') * Lib.Resolvent.Psi W X t e e' := by
  unfold Kt Lib.Resolvent.Psi
  rw [Th_eq, Th_eq, Ex_transpose, Upsilon_eq_Ex, HH_commute W hX, ← Matrix.mul_assoc, HH_commute W hX,
    Matrix.mul_assoc, Matrix.mul_assoc, ← Ex_add, ← Ex_add]
  congr 2
  unfold aE YMFlow.Lib.Taylor.rho
  ring

theorem Kker_col (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : (Kker W X).CommColourX X := by
  rw [Lib.Resolvent.K_ofFrame W hX]
  exact YMFlow.Lib.Torus.commColourX_ofFrame _ _ (smM_frK W hX) (Lib.Resolvent.psi_comm W hX)

/-! ## Decay -/

/-- The decay on the fine lattice, in coarse units. -/
theorem expDecay_fine {S S' : Type} {b : ℕ} {dS dSf : SiteData S} {dS' dS'f : SiteData S'} (hb : 1 ≤ b)
    (hf : YMFlow.Lib.Resolvent.IsFine b dS dSf) (hf' : YMFlow.Lib.Resolvent.IsFine b dS' dS'f) {X : Lie N}
    {F : TKer N S S'} (h : F.ExpDecay X dS dS') : (F.fluxScale b).ExpDecay X dSf dS'f := by
  obtain ⟨C, a, hC, ha, h⟩ := expDecay_iff.1 h
  refine expDecay_iff.2 ⟨C, a, hC, ha, fun j s s' => ?_⟩
  have e1 : fc X dSf dS'f (F.fluxScale b) j s s' = YMFlow.Lib.Gaussian.cb b ^ (j : ℕ) • fc X dS dS' F j s s' :=
    YMFlow.Lib.Resolvent.tcM_frame_fine hf hf' X F j s s'
  have hcb := YMFlow.Lib.Gaussian.cb_pos hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hi : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hu := YMFlow.Lib.Misc.enorm4_nonneg (dS.pos s - dS'.pos s')
  have e2 : enorm4 (dSf.pos s - dS'f.pos s') ≤ enorm4 (dS.pos s - dS'.pos s') := by
    rw [hf.pos, hf'.pos, ← smul_sub, YMFlow.Lib.Misc.enorm4_smul (by positivity)]
    exact mul_le_of_le_one_left hu hi
  rw [e1, YMFlow.Lib.Taylor.mx_smul, abs_of_nonneg (by positivity)]
  have h1 : YMFlow.Lib.Gaussian.cb b ^ (j : ℕ) ≤ 1 := pow_le_one₀ hcb.le (YMFlow.Lib.Gaussian.cb_le_one hb)
  refine (mul_le_of_le_one_left (YMFlow.Lib.Taylor.mx_nonneg _) h1).trans ((h j s s').trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC

/-- **`𝒦_f` is in the class.** -/
theorem gd_Kf (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {b : ℕ} (hb : 1 ≤ b) :
    YMFlow.Lib.Resolvent.Gd X b .fineL .fineL (Kker W (fineX b X)) := by
  rw [YMFlow.Lib.Gaussian.Kker_fineX]
  have hf := YMFlow.Lib.Resolvent.isFine_link b
  exact ⟨YMFlow.Lib.Resolvent.commMagnetic_fine hb hf hf (Lib.Resolvent.K_mag W hX),
    YMFlow.Lib.Resolvent.commColourX_fluxScale (Kker_col W hX) b, expDecay_fine hb hf hf (Lib.Resolvent.K_exp W hX)⟩

theorem gd_Kc (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {b : ℕ} :
    YMFlow.Lib.Resolvent.Gd X b .coarseL .coarseL (Kker W X) :=
  ⟨Lib.Resolvent.K_mag W hX, Kker_col W hX, Lib.Resolvent.K_exp W hX⟩

theorem Upsilon_neg_neg (X : Lie N) (t : ℝ) (x y : Dir → ℝ) : Upsilon X t (-x) (-y) = Upsilon X t x y := by
  have h : (1 / 2 : ℝ) * ((-x) 0 + (-y) 0) * ((-y) 1 - (-x) 1) = 1 / 2 * (x 0 + y 0) * (y 1 - x 1) := by
    simp only [Pi.neg_apply]; ring
  simp only [Upsilon, h]

theorem Kf_inv (W : LocalAction N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (b : ℕ) :
    (Kker W.toLocalTerms (fineX b X)).CommInversion (fineLinkSites b) (fineLinkSites b) := by
  rw [YMFlow.Lib.Gaussian.Kker_fineX]
  exact YMFlow.Lib.Gaussian.CommInversion.fluxScale b (Lib.Resolvent.K_inv W hX)

end YMFlow.M3.Proofs.Joint
