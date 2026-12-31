module

public import Phi44.Defs.S7b.ModeShift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Fifth derivatives under the mode shift

The affine terms of the shift in paper lines 1417–1420 have zero fifth
derivative. Taking the two combinations of the shifted images gives the
left sides of (e.five), lines 1432–1434.
-/

open scoped ContDiff Matrix

namespace Phi44.Proofs

private theorem ordFive_linear_vanish {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) :
    ∀ k, iteratedFDeriv ℝ (k + 2) L = 0 := by
  have hconst : iteratedFDeriv ℝ 1 L = fun _ =>
      (continuousMultilinearCurryFin1 ℝ E ℝ).symm L := by
    funext x
    ext v
    simp [iteratedFDeriv_one_apply]
  have next {k : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
      (h : iteratedFDeriv ℝ k L = fun _ => A) : iteratedFDeriv ℝ (k + 1) L = 0 := by
    have hz : fderiv ℝ (fun _ : E => A) = 0 := fderiv_const A
    rw [iteratedFDeriv_succ_eq_comp_left, h, hz]
    funext x
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).symm.toLinearEquiv.map_zero
  intro k
  induction k with
  | zero => exact next _ hconst
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega]
    exact next 0 ih

private theorem ordFive_average {N : ℕ} [NeZero N] {F G : TorusField N → ℝ}
    (hF : ContDiff ℝ 5 F) (hG : ContDiff ℝ 5 G) (z : TorusField N) (ys : Fin 5 → TorusSite N) :
    derivEntry 5 (fun x => (F x + G x) / 2) z ys =
      (derivEntry 5 F z ys + derivEntry 5 G z ys) / 2 := by
  simp only [derivEntry, div_eq_inv_mul]
  rw [show (fun x => (2 : ℝ)⁻¹ * (F x + G x)) = (fun x => (2 : ℝ)⁻¹ • (F x + G x)) from rfl,
    iteratedFDeriv_const_smul_apply' (hF.add hG).contDiffAt,
    fun_iteratedFDeriv_add_apply hF.contDiffAt hG.contDiffAt,
    smul_apply, add_apply, smul_eq_mul]

/-- At order five the two increment derivatives are the difference and the
mean of the shifted-image derivatives, with the original image subtracted
in the even case. -/
public theorem ordFive_mode_increment_entries {N : ℕ} [NeZero N] {G P M : TorusField N → ℝ}
    (hG : ContDiff ℝ 5 G) (hP : ContDiff ℝ 5 P) (hM : ContDiff ℝ 5 M)
    (φ : TorusField N) (L : TorusField N →L[ℝ] ℝ) (a : ℝ)
    (hshift : ∀ z, G (φ + z) = -L z + P z + a ∧ G (φ - z) = L z + M z + a)
    (z : TorusField N) (ys : Fin 5 → TorusSite N) :
    derivEntry 5 (oddIncrement G φ) z ys = (derivEntry 5 P z ys - derivEntry 5 M z ys) / 2 ∧
      derivEntry 5 (evenIncrement G φ) z ys =
        (derivEntry 5 P z ys + derivEntry 5 M z ys) / 2 - derivEntry 5 G z ys := by
  have hodd : oddIncrement G φ =
      fun x => (P x + (-M x)) / 2 - (L + fderiv ℝ G φ) x := by
    funext x
    rw [oddIncrement, (hshift x).1, (hshift x).2, add_apply]
    ring
  have heven : evenIncrement G φ =
      fun x => ((P x + M x) / 2 - G x) + (a - G φ + G 0) := by
    funext x
    rw [evenIncrement, (hshift x).1, (hshift x).2]
    ring
  constructor
  · rw [hodd]
    have hm : ContDiff ℝ 5 (fun x => -M x) := hM.neg
    have hs : ContDiff ℝ 5 (fun x => (P x + -M x) / 2) :=
      (hP.add hm).div_const 2
    have hl : ContDiff ℝ 5 (L + fderiv ℝ G φ) := ContinuousLinearMap.contDiff _
    have hz : iteratedFDeriv ℝ 5 (L + fderiv ℝ G φ) z = 0 :=
      congrFun (ordFive_linear_vanish (L + fderiv ℝ G φ) 3) z
    have hsplit :
        derivEntry 5 (fun x => (P x + -M x) / 2 - (L + fderiv ℝ G φ) x) z ys =
          derivEntry 5 (fun x => (P x + -M x) / 2) z ys := by
      simp only [derivEntry, fun_iteratedFDeriv_sub_apply hs.contDiffAt hl.contDiffAt, hz,
        sub_zero]
    rw [hsplit, ordFive_average hP hm]
    change (derivEntry 5 P z ys + derivEntry 5 (-M) z ys) / 2 = _
    simp only [derivEntry, iteratedFDeriv_neg_apply, neg_apply, sub_eq_add_neg]
  · rw [heven]
    have hs : ContDiff ℝ 5 (fun x => (P x + M x) / 2) := (hP.add hM).div_const 2
    have hsplit : derivEntry 5 (fun x => ((P x + M x) / 2 - G x) + (a - G φ + G 0)) z ys =
        derivEntry 5 (fun x => (P x + M x) / 2) z ys - derivEntry 5 G z ys := by
      simp only [derivEntry,
        fun_iteratedFDeriv_add_apply (hs.sub hG).contDiffAt contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, add_zero,
        fun_iteratedFDeriv_sub_apply hs.contDiffAt hG.contDiffAt, sub_apply]
    rw [hsplit, ordFive_average hP hM]

end Phi44.Proofs
