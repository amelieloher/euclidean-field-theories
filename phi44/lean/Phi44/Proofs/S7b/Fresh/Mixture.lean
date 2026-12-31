module

public import Phi44.Defs.S7b.ModeShift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The third derivative along the mode path

The shifted energy at paper lines 1412–1414 has the third derivative
of a convex combination of the base energy and two translates.
Clause (iii) implies the uniform third-derivative envelope of (S2)
used at line 1588.
-/

open Filter
open scoped Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {b N m : ℕ} [NeZero b] [NeZero N]
  {K : AdmConstants} {H : TorusField N → ℝ} {ε : ℝ}

/-- The weight bound in clause (iii) gives (S2) at order three. -/
public theorem third_bound (hH : IsAdmissible K b m N ε H) (z : TorusField N) (xs : Fin 3 → TorusSite N) :
    |derivEntry 3 H z xs| ≤ ε * env K.ϱ' 1 xs := by
  obtain ⟨w, hw, hAt⟩ := hH.2.2.2 z
  refine (hAt.2.1 xs).trans (mul_le_mul_of_nonneg_left ?_ hH.1.1.le)
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr (hw x).2) (Real.exp_nonneg _)

private theorem affine_third {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (a : ℝ) (x : E) :
    iteratedFDeriv ℝ 3 (fun z => L z + a) x = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right]
  have h : (fun y => fderiv ℝ (fun z => L z + a) y) = fun _ => L :=
    funext fun y => by rw [fderiv_add_const, ContinuousLinearMap.fderiv]
  simp only [Function.comp_apply, h, iteratedFDeriv_succ_const, Pi.zero_apply]
  exact LinearIsometryEquiv.map_zero _

private theorem translated_third (hH : ContDiff ℝ ∞ H) (p z : TorusField N)
    (L : TorusField N →L[ℝ] ℝ) (a : ℝ) :
    derivEntry 3 (fun ψ => H (ψ + p) + (L ψ + a)) z =
      derivEntry 3 H (z + p) := by
  have hp : ContDiff ℝ 3 (fun ψ => H (ψ + p)) :=
    (hH.of_le (by decide)).comp (contDiff_id.add contDiff_const)
  have hl : ContDiff ℝ 3 (fun ψ => L ψ + a) := L.contDiff.add contDiff_const
  funext I
  simp only [derivEntry, fun_iteratedFDeriv_add_apply hp.contDiffAt hl.contDiffAt,
    iteratedFDeriv_comp_add_right, affine_third, add_zero]

private theorem abs_convex_three {a b d x y z C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : a + b + d = 1)
    (hx : |x| ≤ C) (hy : |y| ≤ C) (hz : |z| ≤ C) :
    |a * x + b * y + d * z| ≤ C := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg hd]
  refine (add_le_add (abs_add_le ..) (mul_le_mul_of_nonneg_left hz hd)).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    _ ≤ a * C + b * C + d * C :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)) le_rfl
    _ = _ := by rw [← add_mul, ← add_mul, hs, one_mul]

/-- The order-three bound is preserved everywhere on the mixture
triangle used by the fresh difference. -/
public theorem shifted_third_bound (hH : IsAdmissible K b m N ε H)
    (φ : TorusField N) {s u : ℝ} (hs : |s| ≤ u) (hu : u ≤ 1) (z : TorusField N)
    (I : Fin 3 → TorusSite N) :
    |derivEntry 3 (shiftedEnergy H φ s u) z I| ≤ ε * env K.ϱ' 1 I := by
  let L := fderiv ℝ H φ
  let A (ψ : TorusField N) := H (ψ + φ) + ((-L) ψ + (H 0 - H φ))
  let B (ψ : TorusField N) := H (ψ + -φ) + (L ψ + (H 0 - H φ))
  let a := 1 - u
  let d := (u + s) / 2
  let e := (u - s) / 2
  have hHe := hH.2.1.2.1
  have hHd := hH.2.1.1
  have hAs : ContDiff ℝ 3 A :=
    ((hHd.of_le (by decide)).comp (contDiff_id.add contDiff_const)).add
      ((-L).contDiff.add contDiff_const)
  have hBs : ContDiff ℝ 3 B :=
    ((hHd.of_le (by decide)).comp (contDiff_id.add contDiff_const)).add
      (L.contDiff.add contDiff_const)
  have hHs : ContDiff ℝ 3 H := hHd.of_le (by decide)
  have heq : shiftedEnergy H φ s u = fun ψ => (a • H ψ + d • A ψ) + e • B ψ := by
    funext ψ
    have hh : H (ψ + -φ) = H (φ - ψ) := by
      rw [← hHe (ψ + -φ), neg_add, neg_neg, add_comm, sub_eq_add_neg]
    simp only [a, d, e, A, B, hh, shiftedEnergy, evenIncrement, oddIncrement, neg_apply, L,
      smul_eq_mul]
    rw [add_comm ψ φ]
    ring
  have hder : derivEntry 3 (shiftedEnergy H φ s u) z I =
      a * derivEntry 3 H z I + d * derivEntry 3 A z I + e * derivEntry 3 B z I := by
    unfold derivEntry
    rw [heq, fun_iteratedFDeriv_add_apply
      ((hHs.const_smul a).add (hAs.const_smul d)).contDiffAt (hBs.const_smul e).contDiffAt,
      fun_iteratedFDeriv_add_apply (hHs.const_smul a).contDiffAt (hAs.const_smul d).contDiffAt,
      iteratedFDeriv_const_smul_apply' hHs.contDiffAt, iteratedFDeriv_const_smul_apply' hAs.contDiffAt,
      iteratedFDeriv_const_smul_apply' hBs.contDiffAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hjA : derivEntry 3 A z = derivEntry 3 H (z + φ) := translated_third hHd _ _ _ _
  have hjB : derivEntry 3 B z = derivEntry 3 H (z + -φ) := translated_third hHd _ _ _ _
  rw [hder, hjA, hjB]
  apply abs_convex_three _ _ _ _ (third_bound hH _ _) (third_bound hH _ _) (third_bound hH _ _)
  · exact sub_nonneg.mpr hu
  · dsimp [d]; linarith only [(abs_le.mp hs).1]
  · dsimp [e]; linarith only [(abs_le.mp hs).2]
  · dsimp [a, d, e]; ring

end Phi44.Proofs.Fresh
