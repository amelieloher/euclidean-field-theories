module

public import SigmaModel.Proofs.Spin.WeakDivergence.Test
public import SigmaModel.Proofs.Spin.WeakDivergence.Site

/-!
# Testing the scalar conditional divergence (L3597–L3600)
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.SpinWeakDivergenceProof

open Classical in
theorem conditional_test {G : Type} [Fintype G] {n : ℕ}
    (μ : Measure (Config G n)) (p : ℝ) (hp : 2 ≤ p)
    (F : (G → Amb n) → ℝ) (U : Config G n → G → Amb n) (err : Config G n → ℝ)
    (hc : SpinCOne F)
    (hw : SpinWeakDivergence μ U (fun q => F (Bg.ambientConfig q) - err q)) :
    let f := fun q : Config G n => F (Bg.ambientConfig q)
    let L := fun q => |f q| ^ p
    let R := fun q => (p - 1) * (∑ y, |f q| ^ (p - 2) *
      (‖U q y‖ * (spinSiteDeriv F q y).toReal)) + |f q| ^ (p - 1) * |err q|
    Integrable L μ → Integrable R μ → (∫ q, L q ∂μ) ≤ ∫ q, R q ∂μ := by
  classical
  dsimp only
  intro hL hR
  let ψ := fun v : G → Amb n => F v * |F v| ^ (p - 2)
  obtain ⟨S, hS, hFS, hqS⟩ := hc
  have hψ : SpinCOne ψ :=
    ⟨S, hS, (signed_power_contDiff hp).comp_contDiffOn hFS, hqS⟩
  let d := fun q : Config G n => fderiv ℝ ψ (Bg.ambientConfig q) (U q)
  let t := fun q : Config G n => (F (Bg.ambientConfig q) - err q) *
    ψ (Bg.ambientConfig q)
  have hweak : Integrable d μ ∧ Integrable t μ ∧
      (∫ q, d q ∂μ) = ∫ q, t q ∂μ := hw.2.2.2 ψ hψ
  have hpoint (q : Config G n) :
      |F (Bg.ambientConfig q)| ^ p - t q + d q ≤
      (p - 1) * (∑ y, |F (Bg.ambientConfig q)| ^ (p - 2) *
        (‖U q y‖ * (spinSiteDeriv F q y).toReal)) +
      |F (Bg.ambientConfig q)| ^ (p - 1) * |err q| := by
    let x := F (Bg.ambientConfig q)
    have hD : HasFDerivAt F (fderiv ℝ F (Bg.ambientConfig q)) (Bg.ambientConfig q) :=
      ((hFS.contDiffAt (hS.mem_nhds (hqS q))).differentiableAt (by norm_num)).hasFDerivAt
    have hd := ((signed_power_derivative hp x).comp_hasFDerivAt _ hD).fderiv
    have hd' : d q = ((p - 1) * |x| ^ (p - 2)) *
        fderiv ℝ F (Bg.ambientConfig q) (U q) := by
      change fderiv ℝ ψ (Bg.ambientConfig q) (U q) = _
      rw [show fderiv ℝ ψ (Bg.ambientConfig q) = _ from hd]
      rfl
    have hsite := tangent_differential_le F q (U q) (hw.2.2.1 q)
    have hbound : d q ≤ (p - 1) * (∑ y, |x| ^ (p - 2) *
        (‖U q y‖ * (spinSiteDeriv F q y).toReal)) := by
      rw [hd', ← Finset.mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsite)
        (mul_nonneg (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
    have hx2 : |x| ^ p = x * x * |x| ^ (p - 2) := by
      nth_rw 1 [show p = 2 + (p - 2) by ring]
      rw [ Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num)
        (sub_nonneg.mpr hp), Real.rpow_two, sq_abs, pow_two]
    have hx1 : |x| ^ (p - 1) = |x| * |x| ^ (p - 2) := by
      rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add_of_nonneg (abs_nonneg _) zero_le_one
        (sub_nonneg.mpr hp), Real.rpow_one]
    change |x| ^ p - (x - err q) * (x * |x| ^ (p - 2)) + d q ≤ _
    rw [hx2, show x*x*|x|^(p-2) - (x-err q)*(x*|x|^(p-2)) =
      err q * x * |x|^(p-2) by ring]
    have herr : err q * x * |x| ^ (p - 2) ≤ |x| ^ (p - 1) * |err q| := by
      rw [hx1]
      calc
        _ ≤ |err q * x| * |x| ^ (p - 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (abs_nonneg _) _)
        _ = _ := by rw [abs_mul]; ring
    exact (add_le_add herr hbound).trans_eq (add_comm _ _)
  have hi := integral_mono ((hL.sub hweak.2.1).add hweak.1) hR hpoint
  have hLt : Integrable (fun q => |F (Bg.ambientConfig q)| ^ p - t q) μ :=
    hL.sub hweak.2.1
  change (∫ q, (|F (Bg.ambientConfig q)| ^ p - t q) + d q ∂μ) ≤ _ at hi
  rw [integral_add hLt hweak.1, integral_sub hL hweak.2.1,
    hweak.2.2, sub_add_cancel] at hi
  exact hi

end SigmaModel.SpinWeakDivergenceProof
