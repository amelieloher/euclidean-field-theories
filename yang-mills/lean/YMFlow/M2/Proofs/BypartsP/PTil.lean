module

public import YMFlow.M2.Proofs.BypartsP.NearG
import YMFlow.Lib.Misc.Misc16
public import YMFlow.Lib.Taylor.Taylor16
import YMFlow.Lib.Taylor.Taylor28
import YMFlow.Lib.Taylor.Taylor38

/-!
# BypartsP, helper: the a priori bound of `∂_{e'}(Σ_{j≥1} s^jY_j + 𝓡)` and of `P̃`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BypartsP

open YMFlow Metric
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
  {χ₀ : ℝ → ℝ} {D : ℝ} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ}

theorem norm_coordGrad_Yfun_le (hc : 0 < c) (H : HaarChart N) (n : ℕ)
    (W : Fin (q + 1) → LocalAction N c Cj) (hm1 : F.Def (m + 1)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {CY : ℝ} (hCY0 : 0 ≤ CY)
    (hCY : ∀ (e' : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N))
      (B : Field (Torus (F.side (m + 1))) (Lie N)) (j : ℕ), j ≤ n → ∀ L : Lie N →L[ℝ] ℝ,
      HasFDerivAt (fun X => torusYj K W H j (A + atLink e' X) B) L 0 →
      ∀ Z, |L Z| ≤ CY * (1 + ‖((A, B) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖) ^ (n + 2) * ‖Z‖)
    (hRs : ContDiff ℝ 1 (remainderR F m hm1.prev W)) (A : Field (Torus (F.side m)) (Lie N))
    (e' : Link (Torus (F.side m))) {MR : ℝ} (hMR0 : 0 ≤ MR)
    (hR : ∀ Z, |fderiv ℝ (fun Y => remainderR F m hm1.prev W (A + atLink e' Y)) 0 Z| ≤ MR * ‖Z‖)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    ‖coordGrad (Yfun W H n s hm1.prev B) A e'‖ ≤
      n * (CY * (1 + ‖((A, B) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖) ^ (n + 2)) + MR := by
  set LY := fun j => fderiv ℝ (fun Y => torusYj K W H j (A + atLink e' Y) B) 0 with hLY
  have hLYd : ∀ j, HasFDerivAt (fun Y => torusYj K W H j (A + atLink e' Y) B) (LY j) 0 := fun j =>
    (((Lib.Taylor.contDiff_Yj K H hc W (F.side_succ hm1) j B).of_le le_top).comp
      (Lib.Taylor.contDiff_add_atLink A e')).differentiable (by norm_num) 0 |>.hasFDerivAt
  set LRm := fderiv ℝ (fun Y => remainderR F m hm1.prev W (A + atLink e' Y)) 0 with hLRm
  have hRd : HasFDerivAt (fun Y => remainderR F m hm1.prev W (A + atLink e' Y)) LRm 0 :=
    ((hRs.comp (Lib.Taylor.contDiff_add_atLink A e')).differentiable one_ne_zero 0).hasFDerivAt
  have hYd : HasFDerivAt (fun Y => Yfun W H n s hm1.prev B (A + atLink e' Y))
      (∑ j ∈ Finset.Icc 1 n, s ^ j • LY j + LRm) 0 :=
    (HasFDerivAt.fun_sum (u := Finset.Icc 1 n) fun j _ => (hLYd j).const_mul (s ^ j)).fun_add hRd
  set T := CY * (1 + ‖((A, B) : Lib.Taylor.EF N (F.side m) (F.side (m + 1)))‖) ^ (n + 2) with hT
  have hT0 : 0 ≤ T := by positivity
  refine Lib.Misc.norm_le_of_inner_le (by positivity) fun v => ?_
  rw [inner_coordGrad, hYd.fderiv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  have h1 : ∀ j ∈ Finset.Icc 1 n, s ^ j * LY j v ≤ T * ‖v‖ := fun j hj => by
    have hb := hCY e' A B j (Finset.mem_Icc.1 hj).2 (LY j) (hLYd j) v
    have hsj : s ^ j ≤ 1 := pow_le_one₀ hs0 hs1
    have := abs_le.1 hb
    calc s ^ j * LY j v ≤ s ^ j * |LY j v| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ ≤ 1 * (T * ‖v‖) := mul_le_mul hsj hb (abs_nonneg _) zero_le_one
      _ = T * ‖v‖ := one_mul _
  have h2 := (le_abs_self _).trans (hR v)
  have h3 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h3
  simp only [add_tsub_cancel_right] at h3
  calc ∑ j ∈ Finset.Icc 1 n, s ^ j * LY j v + LRm v ≤ n * (T * ‖v‖) + MR * ‖v‖ := add_le_add h3 h2
    _ = (n * T + MR) * ‖v‖ := by ring

end YMFlow.M2.Proofs.BypartsP
