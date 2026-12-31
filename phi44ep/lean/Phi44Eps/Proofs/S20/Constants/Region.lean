module

public import Phi44Eps.Proofs.S20.Constants.Scaled
public import Phi44Eps.Proofs.S20.Constants.Weights
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.S20.Constants.Symbols
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol

/-!
# From the Brillouin zone to scaled momenta (Lemma 20.12)

Paper `paper/phi44eps.tex`, lines 9148 and 9155: on the support of `f_t` the momenta are at most `C/r_t`. So the integral over two momenta in the Brillouin zone, in which the third factor is periodic, is an integral over all `p₁, p₂` in
`ℝ³`, and with `q = M p`, `M = Ξ r_t`, it is `M⁻⁶` times the integral of the functions `lift`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerConst

open LowerKernel

private theorem lift_smul {M : ℝ} (hM : 0 < M) (c : ℝ) (S : ℝ → ℝ) (p : Space) : lift M c S (M • p) = if ‖p‖ ≤ 1 then c * S (lapSymbol p) else 0 := by
  have h1 : ‖M • p‖ ≤ M ↔ ‖p‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg hM.le, mul_le_iff_le_one_right hM]
  simp only [lift, h1, inv_smul_smul₀ hM.ne']

/-- The change of variables. -/
theorem zone_integral {B : LowerBlock} (hB : Valid B) (hΞ4 : 4 ≤ B.Ξ) {t : ℝ} (hr : B.Ξ ≤ B.len t) (c₁ c₂ c₃ : ℝ) (S₁ S₂ S₃ : ℝ → ℝ)
    (h₁ : ∀ X, B.symF t X = 0 → S₁ X = 0) (h₂ : ∀ X, B.symF t X = 0 → S₂ X = 0) :
    c₁ * c₂ * c₃ * ∫ p in brillouinZone ×ˢ brillouinZone, S₁ (lapSymbol p.1) * S₂ (lapSymbol p.2) * S₃ (lapSymbol (p.1 + p.2)) =
      ((B.Ξ * B.len t) ^ 6)⁻¹ * ∫ q : Space × Space, lift (B.Ξ * B.len t) c₁ S₁ q.1 * lift (B.Ξ * B.len t) c₂ S₂ q.2 * lift (B.Ξ * B.len t) c₃ S₃ (q.1 + q.2) := by
  have hΞ : 0 < B.Ξ := by linarith
  have hl := B.len_pos hB.r_pos t
  have hM : 0 < B.Ξ * B.len t := by positivity
  have hz : MeasurableSet (brillouinZone ×ˢ brillouinZone) := Fourier.isCompact_brillouinZone.measurableSet.prod Fourier.isCompact_brillouinZone.measurableSet
  have small {p : Space} (hp : p ∈ brillouinZone) (hF : B.symF t (lapSymbol p) ≠ 0) : ‖p‖ ≤ 1 / 2 := by
    have h3 := (support_symF hB hF).2
    have h4 := ResponseWave.norm_sq_le hp
    have h5 := Fourier.lapSymbol_nonneg p
    have h6 : 16 ≤ B.Ξ ^ 2 := by nlinarith
    have h7 : 4 * (16 * lapSymbol p) ≤ B.Ξ * (B.len t ^ 2 * lapSymbol p) := by
      have : 16 * lapSymbol p ≤ B.len t ^ 2 * lapSymbol p := mul_le_mul_of_nonneg_right (h6.trans (pow_le_pow_left₀ hΞ.le hr 2)) h5
      exact mul_le_mul hΞ4 this (by positivity) hΞ.le
    refine abs_le_of_sq_le_sq' (a := ‖p‖) ?_ (by norm_num) |>.2
    linarith
  rw [← integral_pair_smul _ hM, ← integral_const_mul, ← integral_indicator hz]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add, lift_smul hM]
  by_cases hp : p ∈ brillouinZone ×ˢ brillouinZone
  · rw [indicator_of_mem hp]
    by_cases f1 : B.symF t (lapSymbol p.1) = 0
    · simp [h₁ _ f1]
    by_cases f2 : B.symF t (lapSymbol p.2) = 0
    · simp [h₂ _ f2]
    have n1 := small hp.1 f1
    have n2 := small hp.2 f2
    have n3 : ‖p.1 + p.2‖ ≤ 1 := (norm_add_le _ _).trans (by linarith)
    rw [ite_eq_left (n1.trans (by norm_num)), ite_eq_left (n2.trans (by norm_num)), ite_eq_left n3]
    ring
  · rw [indicator_of_notMem hp]
    rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [ite_eq_right fun h => hp (mem_zone_of_norm_le h)]; ring
    · rw [ite_eq_right (t := c₂ * _) fun h => hp (mem_zone_of_norm_le h)]; ring

end Phi44Eps.Proofs.LowerConst
