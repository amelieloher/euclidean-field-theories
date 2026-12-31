module

public import Phi44Eps.Statements.S16.Mobility
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Moments
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.Windows.Bounds

/-!
# Lemma 16.1: the bounds of the kernel and `(K_s Σ_s⁻¹)(0) ≤ C s⁻³`

Paper `paper/phi44eps.tex`, lines 6045, 6049 and 6064. The first bound follows from `Σ_R ≤ K_{s₀}` as quadratic forms. For the last one, `Σ_s ≥ Σ_{s/√2} ≥ (1 - (s₀√2/s)^α) K_s^{1/2} ≥ ¼ K_s^{1/2}`, so
`K_s Σ_s⁻¹ ≤ 4 K_s^{1/2}`; the paper has the better constant `5/2`.
-/

public section

open Finset
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs

namespace MobilityBounds

variable {M : ObsModel}

theorem one_le_α (hM : M.IsAdmissible) : 1 ≤ M.α := by
  change 1 ≤ (3 + M.ε) / 2
  linarith [hM.ε_nonneg]

/-- An inequality of quadratic forms gives one of the diagonals. -/
private theorem apply_le_of_le {X : Type*} [Fintype X] [DecidableEq X] {A B : Matrix X X ℝ} (h : A ≤ B) (x : X) : A x x ≤ B x x := by
  have := (Matrix.le_iff.1 h).diag_nonneg (i := x)
  rwa [Matrix.sub_apply, sub_nonneg] at this

private theorem mobility_le_smoothMatrix (hM : M.IsAdmissible) {R : ℝ≥0∞} (hR : .ofReal M.s₀ < R) : M.mobility R ≤ smoothMatrix M.N M.s₀ := by
  have h0 := hM.s₀_pos
  have hθ := ObsLaws.θ_pos hM
  have h1 : M.window M.s₀ R ≤ M.θ • smoothMatrix M.N M.s₀ := (obsWindowBounds M hM (M.s₀ / 2) M.s₀ R (by linarith) (by linarith) hR.le).2.1
  have h2 := (Matrix.le_iff.1 h1).smul (inv_nonneg.2 hθ.le)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hθ.ne', one_smul] at h2
  exact Matrix.le_iff.2 h2

/-- `K_s^{1/2} ≤ 4 Σ_s` for `s ≥ 2s₀`. -/
private theorem smooth_le_mobility (hM : M.IsAdmissible) {s : ℝ} (hs : 2 * M.s₀ ≤ s) : M.smooth s ≤ (4 : ℝ) • M.mobility (.ofReal s) := by
  have h0 := hM.s₀_pos
  have hs0 : 0 < s := by linarith
  have hθ := ObsLaws.θ_pos hM
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have h2' : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  set u := s / √2 with hu
  have hu0 : 0 < u := by positivity
  have hu2 : u ^ 2 = s ^ 2 / 2 := by rw [hu, div_pow, h2']
  have hsu : M.s₀ / u ≤ 3 / 4 := by
    rw [hu, div_div_eq_mul_div, div_le_iff₀ hs0]
    nlinarith
  have hlt : M.s₀ < u := by
    rw [div_le_iff₀ hu0] at hsu
    linarith
  have hus : u ≤ s := by
    rw [hu]
    exact div_le_self hs0.le (Real.one_le_sqrt.2 one_le_two)
  have hq : (M.s₀ / u) ^ M.α ≤ 3 / 4 :=
    (Real.rpow_le_rpow_of_exponent_ge (div_pos h0 hu0) (hsu.trans (by norm_num)) (one_le_α hM)).trans (by rwa [Real.rpow_one])
  have h4 : (M.θ - M.d u) • smoothMatrix M.N u ≤ M.window M.s₀ (.ofReal u) := Mobility.sub_smul_smoothMatrix_le_window hM.ε_nonneg hM.ε_le h0 hlt.le
  have h5 := ((Matrix.le_iff.1 h4).smul (inv_nonneg.2 hθ.le)).smul (show (0 : ℝ) ≤ 4 by norm_num)
  have h6 := h5.add ((Mobility.smoothMatrix_posSemidef (N := M.N) u).smul (show (0 : ℝ) ≤ 3 - 4 * (M.s₀ / u) ^ M.α by linarith))
  have h7 : smoothMatrix M.N u ≤ (4 : ℝ) • M.mobility (.ofReal u) := by
    rw [Matrix.le_iff]
    convert h6 using 1
    rw [Mobility.d_eq h0 hu0, ObsModel.mobility]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h8 := (Matrix.le_iff.1 (Mobility.mobility_mono hM ((ENNReal.ofReal_lt_ofReal_iff hu0).2 hlt) (ENNReal.ofReal_le_ofReal hus))).smul (show (0 : ℝ) ≤ 4 by norm_num)
  rw [smul_sub, ← Matrix.le_iff] at h8
  rw [← heat_half, ← hu2, heat_sq]
  exact h7.trans h8

/-- `K_s Σ_s⁻¹ ≤ 4 K_s^{1/2}` for `s ≥ 2s₀` (line 6064). -/
private theorem smoothMatrix_mul_inv_le (hM : M.IsAdmissible) {s : ℝ} (hs : 2 * M.s₀ ≤ s) : smoothMatrix M.N s * (M.mobility (.ofReal s))⁻¹ ≤ (4 : ℝ) • M.smooth s := by
  have h0 := hM.s₀_pos
  have hlt : ENNReal.ofReal M.s₀ < ENNReal.ofReal s := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hS := (obsMobilityKernel M hM _ hlt).1
  have hu := ObsLaws.isUnit_det hS
  have hH : (M.smooth s).PosSemidef := posSemidef_heat (by positivity)
  have c1 : Commute (M.mobility (.ofReal s)) (M.smooth s) := (isConv_mobility M _).commute (isConv_heat (s ^ 2 / 2))
  have c2 := ObsLaws.commute_inv hu c1
  have c3 : Commute (M.mobility (.ofReal s)) (M.smooth s * (M.mobility (.ofReal s))⁻¹) :=
    c1.mul_right (ObsLaws.commute_inv hu (Commute.refl _)).symm
  have c4 : Commute (M.smooth s) (M.smooth s * (M.mobility (.ofReal s))⁻¹) := (Commute.refl _).mul_right c2.symm
  have h1 : (M.smooth s * (M.mobility (.ofReal s))⁻¹).PosSemidef := ObsLaws.posSemidef_mul_of_commute hH hS.inv.posSemidef c2.symm
  have h2 := ObsLaws.posSemidef_mul_of_commute (Matrix.le_iff.1 (smooth_le_mobility hM hs)) h1 ((c3.smul_left (4 : ℝ)).sub_left c4)
  rw [Matrix.le_iff]
  convert h2 using 1
  have h3 : M.smooth s * M.smooth s = smoothMatrix M.N s := by
    rw [← heat_half, heat_mul, add_halves, heat_sq]
  rw [Matrix.sub_mul, Matrix.smul_mul, c3.eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, ← Matrix.mul_assoc, h3]

end MobilityBounds

open MobilityBounds

/-- **Lemma 16.1, bounds of the kernel, and the last bound of (i)** (`Phi44Eps.ObsMobility.partBounds.Stmt`, lines 6045 and 6049). -/
theorem obsMobilityBounds : Phi44Eps.ObsMobility.partBounds.Stmt := by
  refine forObsSettings_of obsHeatDecay obsHeatDecay fun c₁ C _ hc hc1 hC _ => ⟨4 * C + momentConst, by have := momentConst_pos; positivity, fun M _ Rmax hM hs2 hmax h _ => ?_⟩
  have h0 := hM.s₀_pos
  have hC0 := momentConst_pos
  have hdiag (r : ℝ) (h1 : M.s₀ ≤ r) (h2 : r ≤ Rmax) : M.smooth r 0 0 ≤ C * r ^ (-3 : ℝ) ∧ smoothMatrix M.N r 0 0 ≤ C * r ^ (-3 : ℝ) := by
    obtain ⟨a1, a2, a3, a4⟩ := h r h1 h2 0
    have a5 : decayWeight (4 * c₁) r (0 : TorusSite M.N) = 1 := by
      simp [decayWeight, torusNorm, siteNorm_eq, torusRep]
    have a6 := mul_nonneg (Real.rpow_nonneg (h0.le.trans h1) (-M.α)) a3
    rw [a5, mul_one] at a4
    constructor <;> linarith
  refine ⟨fun R hR => ?_, fun R hR => ⟨fun x => mobility_nonneg hM ((ENNReal.ofReal_lt_ofReal_iff (h0.trans hR)).2 hR) x 0, ?_⟩, fun s hs hsR => ?_⟩
  · refine (apply_le_of_le (mobility_le_smoothMatrix hM hR) 0).trans ((hdiag _ le_rfl (by linarith)).2.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h0.le _)
  · have hR0 := h0.trans hR
    have h1 := mass_mobility_le hM (by linarith) hR.le (a := 2 * c₁ / R) (by positivity) (by rw [div_mul_cancel₀ _ hR0.ne']; linarith)
    refine le_trans (le_of_eq ?_) (h1.trans (by linarith))
    exact sum_congr rfl fun x _ => by rw [mul_comm, mul_div_right_comm]
  · have hs0 : 0 < s := by linarith
    refine (apply_le_of_le (smoothMatrix_mul_inv_le hM hs) 0).trans ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    have h1 := (hdiag s (by linarith) hsR).1
    have h2 := mul_nonneg hC0.le (Real.rpow_nonneg hs0.le (-3))
    linarith

end Phi44Eps.Proofs
