module

public import YMFlow.M3.Proofs.Insert.Sc
public import YMFlow.M3.Proofs.Insert.Ga

/-!
# l.insert, helper: directional derivatives of the functions of the proof

`∂_v f(z)` is the derivative at `0` of `s ↦ f(z + sv)` (`dd_eq_of_line`). For `φ = χ_R`:
`∂_vφ(z) = χ'(|z|²/R²)·2(z·v)/R²`; the product rule; `∂_v m₁(z) = m₁(v)` (`m₁` is linear) and `∂_v m₂(z)`.
Smoothness of `χ_R`, `m₁`, `m₂`, `χ'`, and `χ' = 0` beyond `4`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3

theorem dd_eq_of_line {f : (Dir → ℝ) → ℝ} {z v : Dir → ℝ} (hf : DifferentiableAt ℝ f z) {c : ℝ}
    (h : HasDerivAt (fun s : ℝ => f (z + s • v)) c 0) : dd f v z = c := by
  have h1 : HasDerivAt (fun s : ℝ => z + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  exact h2.unique h

theorem esq_line (z v : Dir → ℝ) (s : ℝ) : esq (z + s • v) = esq z + s * (2 * Lib.Misc.dot z v) + s ^ 2 * esq v := by
  unfold esq Lib.Misc.dot
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem hasDerivAt_esq_line (z v : Dir → ℝ) : HasDerivAt (fun s : ℝ => esq (z + s • v)) (2 * Lib.Misc.dot z v) 0 := by
  have e : (fun s : ℝ => esq (z + s • v)) = fun s => esq z + s * (2 * Lib.Misc.dot z v) + s ^ 2 * esq v :=
    funext fun s => esq_line z v s
  rw [e]
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (2 * Lib.Misc.dot z v)).const_add (esq z)).fun_add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (esq v))
  simpa using h

theorem contDiff_chiR {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) : ContDiff ℝ ∞ (chiR χ R) :=
  hχ.comp (Lib.Torus.contDiff_esq.div_const _)

theorem dd_chiR {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (z v : Dir → ℝ) :
    dd (chiR χ R) v z = deriv χ (esq z / R ^ 2) * (2 * Lib.Misc.dot z v / R ^ 2) := by
  have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
  refine dd_eq_of_line ((contDiff_chiR hχ R).differentiable (by simp) z) ?_
  have hl : HasDerivAt (fun s : ℝ => esq (z + s • v) / R ^ 2) (2 * Lib.Misc.dot z v / R ^ 2) 0 :=
    (hasDerivAt_esq_line z v).div_const _
  exact (hd _).hasDerivAt.comp_of_eq (0 : ℝ) hl (by simp)

theorem dd_mul {f g : (Dir → ℝ) → ℝ} {z : Dir → ℝ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (v : Dir → ℝ) : dd (fun y => f y * g y) v z = dd f v z * g z + f z * dd g v z := by
  unfold dd
  rw [fderiv_fun_mul hf hg]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem m1_eq (j : Dir) (y : Dir → ℝ) :
    YMFlow.Lib.Critical.m1 j y = YMFlow.Lib.Laplace.kap / 2 * ((if j = 0 then y 1 else 0) - (if j = 1 then y 0 else 0)) := by
  rw [YMFlow.Lib.Critical.m1, YMFlow.Lib.Critical.perpV_apply]
  fin_cases j <;> simp <;> ring

theorem contDiff_m1 (j : Dir) : ContDiff ℝ ∞ (YMFlow.Lib.Critical.m1 j) := by
  have e : YMFlow.Lib.Critical.m1 j = fun y => YMFlow.Lib.Laplace.kap / 2 * ((if j = 0 then y 1 else 0) - (if j = 1 then y 0 else 0)) :=
    funext fun y => m1_eq j y
  rw [e]
  split_ifs <;> fun_prop

theorem m1_add (j : Dir) (y y' : Dir → ℝ) : YMFlow.Lib.Critical.m1 j (y + y') = YMFlow.Lib.Critical.m1 j y + YMFlow.Lib.Critical.m1 j y' := by
  simp only [m1_eq, Pi.add_apply]; split_ifs <;> ring

theorem m1_smul (j : Dir) (r : ℝ) (y : Dir → ℝ) : YMFlow.Lib.Critical.m1 j (r • y) = r * YMFlow.Lib.Critical.m1 j y := by
  simp only [m1_eq, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem m1_sub (j : Dir) (y y' : Dir → ℝ) : YMFlow.Lib.Critical.m1 j (y - y') = YMFlow.Lib.Critical.m1 j y - YMFlow.Lib.Critical.m1 j y' := by
  simp only [m1_eq, Pi.sub_apply]; split_ifs <;> ring

theorem dd_m1 (j : Dir) (z v : Dir → ℝ) : dd (YMFlow.Lib.Critical.m1 j) v z = YMFlow.Lib.Critical.m1 j v := by
  refine dd_eq_of_line ((contDiff_m1 j).differentiable (by simp) z) ?_
  have e : (fun s : ℝ => YMFlow.Lib.Critical.m1 j (z + s • v)) = fun s => YMFlow.Lib.Critical.m1 j z + s * YMFlow.Lib.Critical.m1 j v :=
    funext fun s => by rw [m1_add, m1_smul]
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (YMFlow.Lib.Critical.m1 j v)).const_add (YMFlow.Lib.Critical.m1 j z)

theorem contDiff_m2 (j : Dir) : ContDiff ℝ ∞ (YMFlow.Lib.Critical.m2 j) := by
  have e : YMFlow.Lib.Critical.m2 j = fun y => -(YMFlow.Lib.Laplace.kap * ((esq y / 48 - 1 / 192) * y j)) := rfl
  rw [e]
  exact ((contDiff_const.mul (((Lib.Torus.contDiff_esq.div_const _).sub contDiff_const).mul (contDiff_apply ℝ ℝ j)))).neg

theorem dd_m2 (j : Dir) (z v : Dir → ℝ) :
    dd (YMFlow.Lib.Critical.m2 j) v z = -(YMFlow.Lib.Laplace.kap * ((2 * Lib.Misc.dot z v) / 48 * z j + (esq z / 48 - 1 / 192) * v j)) := by
  refine dd_eq_of_line ((contDiff_m2 j).differentiable (by simp) z) ?_
  have e : (fun s : ℝ => YMFlow.Lib.Critical.m2 j (z + s • v)) =
      fun s => -(YMFlow.Lib.Laplace.kap * ((esq (z + s • v) / 48 - 1 / 192) * (z j + s * v j))) := by
    funext s
    show -(YMFlow.Lib.Laplace.kap * ((esq (z + s • v) / 48 - 1 / 192) * (z + s • v) j)) = _
    rfl
  rw [e]
  have h1 : HasDerivAt (fun s : ℝ => esq (z + s • v) / 48 - 1 / 192) (2 * Lib.Misc.dot z v / 48) 0 :=
    ((hasDerivAt_esq_line z v).div_const 48).sub_const _
  have h2 : HasDerivAt (fun s : ℝ => z j + s * v j) (v j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (z j)
  have h := (h1.fun_mul h2).const_mul (-YMFlow.Lib.Laplace.kap)
  have e2 : (fun s : ℝ => -(YMFlow.Lib.Laplace.kap * ((esq (z + s • v) / 48 - 1 / 192) * (z j + s * v j)))) =
      fun y => -YMFlow.Lib.Laplace.kap * ((esq (z + y • v) / 48 - 1 / 192) * (z j + y * v j)) := funext fun s => by ring
  rw [e2]
  refine h.congr_deriv ?_
  simp only [zero_mul, add_zero, zero_smul]
  ring

/-- `χ'` is smooth. -/
theorem contDiff_deriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (deriv χ) :=
  (contDiff_infty_iff_deriv.1 hχ).2

/-- `χ' = 0` on `(4, ∞)`. -/
theorem deriv_chi_zero {χ : ℝ → ℝ} (hχ : IsCutoff χ) {s : ℝ} (hs : 5 ≤ s) : deriv χ s = 0 := by
  have h : χ =ᶠ[nhds s] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (show (4 : ℝ) < s by linarith)] with u hu using hχ.2.2.2 u hu.le
  rw [h.deriv_eq]
  simp

end YMFlow.M3.Proofs.Insert
