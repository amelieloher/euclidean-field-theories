module

public import SigmaModel.Defs.Exp.Place
import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Folded truncation tails for FarResidual (L1378–L1389)

The row norm of a periodized tail is bounded by the row norm of its plane lift.
Only absolute summability of the plane row is required.
-/

public section

namespace SigmaModel.FarResidual

theorem fold_row_bound {I J : Type} (p : I → J) {f : I → ℝ}
    (hf : Summable fun i => |f i|) :
    Summable (fun j => |∑' i : {i // p i = j}, f i|) ∧
      (∑' j, |∑' i : {i // p i = j}, f i|) ≤ ∑' i, |f i| := by
  let e := Equiv.sigmaFiberEquiv p
  have h : Summable (fun q : (j : J) × {i // p i = j} => |f q.2|) :=
    e.summable_iff.mpr hf
  have hm : Summable (fun j => ∑' i : {i // p i = j}, |f i|) := h.sigma
  have hb (j : J) : |∑' i : {i // p i = j}, f i| ≤ ∑' i : {i // p i = j}, |f i| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (show Summable fun i : {i // p i = j} => ‖f i‖ from by
        simpa only [Real.norm_eq_abs, Function.comp_def] using hf.subtype (fun i => p i = j))
  have hs := hm.of_nonneg_of_le (fun _ => abs_nonneg _) hb
  refine ⟨hs, (hs.tsum_le_tsum hb hm).trans_eq ?_⟩
  exact h.tsum_sigma.symm.trans (e.tsum_eq (fun i => |f i|))

theorem row_tail {I : Type} {a B R : ℝ} (ha : 0 ≤ a)
    (d : I → ℝ) (f : I → ℝ)
    (h : Summable (fun i => Real.exp (a * d i) * |f i|))
    (hB : (∑' i, Real.exp (a * d i) * |f i|) ≤ B) :
    Summable (fun i => |if R < d i then f i else 0|) ∧
      (∑' i, |if R < d i then f i else 0|) ≤ Real.exp (-a * R) * B := by
  classical
  have hb (i : I) : |if R < d i then f i else 0| ≤
      Real.exp (-a * R) * (Real.exp (a * d i) * |f i|) := by
    split_ifs with hi
    · rw [← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by nlinarith))
    · simp only [abs_zero]
      positivity
  have hs := (h.mul_left (Real.exp (-a * R))).of_nonneg_of_le (fun _ => abs_nonneg _) hb
  refine ⟨hs, (hs.tsum_le_tsum hb (h.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le

open Classical in
theorem folded_cut_error {I J : Type} (p : I → J) {a B R s : ℝ} (ha : 0 ≤ a)
    (d cut : I → ℝ) (f : I → ℝ) (hd : ∀ i, 0 ≤ d i)
    (h : Summable (fun i => Real.exp (a * d i) * |f i|))
    (hB : (∑' i, Real.exp (a * d i) * |f i|) ≤ B)
    (hcut : ∀ i, s < cut i → R < d i) :
    let F (j : J) := ∑' i : {i // p i = j}, f i
    let Fcut (j : J) := ∑' i : {i // p i = j}, if cut i ≤ s then f i else 0
    Summable (fun j => |F j - Fcut j|) ∧
      (∑' j, |F j - Fcut j|) ≤ Real.exp (-a * R) * B := by
  dsimp only
  have hf : Summable fun i => |f i| := h.of_nonneg_of_le (fun _ => abs_nonneg _) fun i =>
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i)))
  let g := fun i => if cut i ≤ s then 0 else f i
  obtain ⟨hs, hb⟩ := row_tail ha d f h hB
  have hle (i : I) : |g i| ≤ |if R < d i then f i else 0| := by
    by_cases hi : cut i ≤ s
    · simp [g, hi]
    · simp [g, hi, hcut i (lt_of_not_ge hi)]
  have hg := hs.of_nonneg_of_le (fun _ => abs_nonneg _) hle
  have hgB := (hg.tsum_le_tsum hle hs).trans hb
  have he (j : J) :
      (∑' i : {i // p i = j}, f i) -
        (∑' i : {i // p i = j}, if cut i ≤ s then f i else 0) =
      ∑' i : {i // p i = j}, g i := by
    have hfi : Summable (fun i : {i // p i = j} => |f i|) :=
      hf.subtype (fun i => p i = j)
    have hci : Summable (fun i : {i // p i = j} => |if cut i ≤ s then f i else 0|) :=
      hfi.of_nonneg_of_le (fun _ => abs_nonneg _) fun i => by split_ifs <;> simp
    rw [← (hfi.of_abs).tsum_sub hci.of_abs]
    apply tsum_congr
    intro i
    by_cases hi : cut i ≤ s <;> simp [g, hi]
  simp only [he]
  exact ⟨(fold_row_bound p hg).1, (fold_row_bound p hg).2.trans hgB⟩

end SigmaModel.FarResidual
