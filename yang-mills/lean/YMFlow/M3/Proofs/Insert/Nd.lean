module

public import YMFlow.M3.Proofs.Insert.Nc

/-!
# l.insert, helper: the continuum identities for `𝒩^χ`

With `F_i = χ_Rm₁(i,·)`, `H_{i,a} = χ_R B_a m₁(i,·)` (`B_a(y) = ½(δ_{a0}y₁ - y₀δ_{a1})`, so that the flux is
`φ = Σ_a d_aB_a(z + d)`) and `K_i = χ_Rm₂(i,·)`, the moment terms of the coefficients of `t` and `t²` are
`Q₁ = Σ_i(-2[i = i'']Σ_a a(a,a) + a(i'',i) + a(i,i''))` with `a(a,b) = ½∂_a∂_bF_i`, and the same with
`a(a,b) = ∂_bH_{i,a} + ½∂_a∂_bK_i` plus `(3/2)Σ_iΩ_{i''i}F_i` at order two. They are the continuum lines:
`Q₁ = -N̊₁`, `Q₂ = -N̊₂` (`Np`, `Nq`), checked by the explicit second derivatives.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3

/-! ## Second derivatives -/

theorem dd_dotv (v w z : Dir → ℝ) : dd (fun y => Lib.Misc.dot y v) w z = Lib.Misc.dot w v := by
  refine dd_eq_of_line (by unfold Lib.Misc.dot; fun_prop) ?_
  have e : (fun s : ℝ => Lib.Misc.dot (z + s • w) v) = fun s => Lib.Misc.dot z v + s * Lib.Misc.dot w v := by
    funext s
    simp only [Lib.Misc.dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Lib.Misc.dot w v)).const_add (Lib.Misc.dot z v)

theorem dd_fun_mul {f g : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : Dir → ℝ) :
    dd (fun y => f y * g y) v = fun y => dd f v y * g y + f y * dd g v y := by
  funext y
  exact dd_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y) v

theorem dd2_mul {f g : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v w z : Dir → ℝ) :
    dd (dd (fun y => f y * g y) v) w z =
      dd (dd f v) w z * g z + dd f v z * dd g w z + dd f w z * dd g v z + f z * dd (dd g v) w z := by
  rw [dd_fun_mul hf hg]
  have h1 : ContDiff ℝ ∞ fun y => dd f v y * g y := (contDiff_dd hf v).mul hg
  have h2 : ContDiff ℝ ∞ fun y => f y * dd g v y := hf.mul (contDiff_dd hg v)
  have e : (fun y => dd f v y * g y + f y * dd g v y) = (fun y => dd f v y * g y) + fun y => f y * dd g v y := rfl
  rw [e, dd_add_fun (h1.differentiable (by simp)) (h2.differentiable (by simp)), Pi.add_apply,
    dd_mul ((contDiff_dd hf v).differentiable (by simp) z) (hg.differentiable (by simp) z),
    dd_mul (hf.differentiable (by simp) z) ((contDiff_dd hg v).differentiable (by simp) z)]
  ring

theorem dd2_chiR {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (v w z : Dir → ℝ) :
    dd (dd (chiR χ R) v) w z = deriv (deriv χ) (esq z / R ^ 2) * (2 * Lib.Misc.dot z w / R ^ 2) * (2 * Lib.Misc.dot z v / R ^ 2) +
      deriv χ (esq z / R ^ 2) * (2 * Lib.Misc.dot w v / R ^ 2) := by
  have e : dd (chiR χ R) v = fun y => chiR (deriv χ) R y * (2 / R ^ 2 * Lib.Misc.dot y v) := by
    funext y
    rw [dd_chiR hχ]
    simp only [chiR]
    ring
  have hl : ContDiff ℝ ∞ fun y => 2 / R ^ 2 * Lib.Misc.dot y v := by unfold Lib.Misc.dot; fun_prop
  rw [e, dd_mul ((contDiff_chiR (contDiff_deriv hχ) R).differentiable (by simp) z) (hl.differentiable (by simp) z),
    dd_chiR (contDiff_deriv hχ)]
  have hd : dd (fun y => 2 / R ^ 2 * Lib.Misc.dot y v) w z = 2 / R ^ 2 * Lib.Misc.dot w v := by
    have h := dd_mul (f := fun _ => 2 / R ^ 2) (g := fun y => Lib.Misc.dot y v) (z := z) (differentiableAt_const _)
      (by unfold Lib.Misc.dot; fun_prop) w
    have h0 : dd (fun _ : Dir → ℝ => 2 / R ^ 2) w z = 0 := by
      unfold dd
      simp
    rw [h, dd_dotv, h0]
    ring
  rw [hd]
  simp only [chiR]
  ring

theorem dd2_m1 (i : Dir) (v w z : Dir → ℝ) : dd (dd (YMFlow.Lib.Critical.m1 i) v) w z = 0 := by
  have e : dd (YMFlow.Lib.Critical.m1 i) v = fun _ => YMFlow.Lib.Critical.m1 i v := funext fun y => dd_m1 i y v
  rw [e]
  unfold dd
  simp

theorem dd2_m2 (i : Dir) (v w z : Dir → ℝ) :
    dd (dd (YMFlow.Lib.Critical.m2 i) v) w z = -(YMFlow.Lib.Laplace.kap * (2 * Lib.Misc.dot w v / 48 * z i + 2 * Lib.Misc.dot z v / 48 * w i + 2 * Lib.Misc.dot z w / 48 * v i)) := by
  have e : dd (YMFlow.Lib.Critical.m2 i) v = fun y => -(YMFlow.Lib.Laplace.kap / 24) * (Lib.Misc.dot y v * y i) + (-(YMFlow.Lib.Laplace.kap / 48) * (esq y * v i) +
      YMFlow.Lib.Laplace.kap / 192 * v i) := by
    funext y
    rw [dd_m2]
    ring
  have h1 : ContDiff ℝ ∞ fun y => -(YMFlow.Lib.Laplace.kap / 24) * (Lib.Misc.dot y v * y i) := by unfold Lib.Misc.dot; fun_prop
  have h2 : ContDiff ℝ ∞ fun y => -(YMFlow.Lib.Laplace.kap / 48) * (esq y * v i) + YMFlow.Lib.Laplace.kap / 192 * v i := by unfold esq; fun_prop
  have e2 : (fun y => -(YMFlow.Lib.Laplace.kap / 24) * (Lib.Misc.dot y v * y i) + (-(YMFlow.Lib.Laplace.kap / 48) * (esq y * v i) + YMFlow.Lib.Laplace.kap / 192 * v i)) =
      (fun y => -(YMFlow.Lib.Laplace.kap / 24) * (Lib.Misc.dot y v * y i)) + fun y => -(YMFlow.Lib.Laplace.kap / 48) * (esq y * v i) + YMFlow.Lib.Laplace.kap / 192 * v i := rfl
  rw [e, e2, dd_add_fun (h1.differentiable (by simp)) (h2.differentiable (by simp)), Pi.add_apply]
  have d1 : dd (fun y => -(YMFlow.Lib.Laplace.kap / 24) * (Lib.Misc.dot y v * y i)) w z = -(YMFlow.Lib.Laplace.kap / 24) * (Lib.Misc.dot w v * z i + Lib.Misc.dot z v * w i) := by
    refine dd_eq_of_line (h1.differentiable (by simp) z) ?_
    have e3 : (fun s : ℝ => -(YMFlow.Lib.Laplace.kap / 24) * (Lib.Misc.dot (z + s • w) v * (z + s • w) i)) =
        fun s => -(YMFlow.Lib.Laplace.kap / 24) * ((Lib.Misc.dot z v + s * Lib.Misc.dot w v) * (z i + s * w i)) := by
      funext s
      congr 2
      · simp only [Lib.Misc.dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [e3]
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (Lib.Misc.dot w v)).const_add (Lib.Misc.dot z v)).mul
      (((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (z i))).const_mul (-(YMFlow.Lib.Laplace.kap / 24))
    convert h using 1
    all_goals first
      | rfl
      | simp only [id_eq, zero_mul, add_zero, one_mul]
  have d2 : dd (fun y => -(YMFlow.Lib.Laplace.kap / 48) * (esq y * v i) + YMFlow.Lib.Laplace.kap / 192 * v i) w z = -(YMFlow.Lib.Laplace.kap / 48) * (2 * Lib.Misc.dot z w * v i) := by
    refine dd_eq_of_line (h2.differentiable (by simp) z) ?_
    have h := (((hasDerivAt_esq_line z w).mul_const (v i)).const_mul (-(YMFlow.Lib.Laplace.kap / 48))).add_const (YMFlow.Lib.Laplace.kap / 192 * v i)
    convert h using 1
  rw [d1, d2]
  simp only [Lib.Misc.dot]
  ring

/-! ## The functions of the expansion -/

/-- `B_a(y) = ½(δ_{a0}y₁ - δ_{a1}y₀)`, so that the flux is `φ(z,d) = Σ_a d_aB_a(z + d)`. -/
def Bv (a : Dir) (y : Dir → ℝ) : ℝ := (if a = 0 then (1 : ℝ) else 0) * y 1 / 2 - (if a = 1 then (1 : ℝ) else 0) * y 0 / 2

theorem flx_eq (z d : Dir → ℝ) : Lib.Ward.flx z d = ∑ a, d a * Bv a (z + d) := by
  simp [Lib.Ward.flx, Bv, Fin.sum_univ_four]
  ring

theorem contDiff_Bv (a : Dir) : ContDiff ℝ ∞ (Bv a) := by unfold Bv; fun_prop

theorem dd_Bv (a : Dir) (v z : Dir → ℝ) : dd (Bv a) v z = Bv a v := by
  refine dd_eq_of_line ((contDiff_Bv a).differentiable (by simp) z) ?_
  have e : (fun s : ℝ => Bv a (z + s • v)) = fun s => Bv a z + s * Bv a v := by
    funext s
    simp only [Bv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Bv a v)).const_add (Bv a z)

/-- `H_{i,a} = χ_RB_am₁(i,·)`. -/
def Hf (χ : ℝ → ℝ) (R : ℝ) (i a : Dir) (z : Dir → ℝ) : ℝ := chiR χ R z * (Bv a z * YMFlow.Lib.Critical.m1 i z)

/-- The contraction of the second moments: `-2δ_{i''i}Σ_a a(a,a) + a(i'',i) + a(i,i'')`. -/
def mq (a2 : Dir → Dir → ℝ) (i'' i : Dir) : ℝ :=
  -2 * (if i'' = i then 1 else 0) * ∑ a, a2 a a + a2 i'' i + a2 i i''

/-- `[t]N̊^χ = N₁A` with `N₁ = c(6χ'/R² + 2|z|²χ''/R⁴)z^⊥_{i''}`. -/
def Np (χ : ℝ → ℝ) (R : ℝ) (i'' : Dir) (z : Dir → ℝ) : ℝ :=
  YMFlow.Lib.Laplace.kap * (6 * deriv χ (esq z / R ^ 2) / R ^ 2 + 2 * esq z * deriv (deriv χ) (esq z / R ^ 2) / R ^ 4) * perpV z i''

/-- `[t²]N̊^χ = N₂A²` with `N₂ = -cχ'|z^⊥|²z_{i''}/(2R²)`. -/
def Nq (χ : ℝ → ℝ) (R : ℝ) (i'' : Dir) (z : Dir → ℝ) : ℝ :=
  -(YMFlow.Lib.Laplace.kap * (deriv χ (esq z / R ^ 2) / R ^ 2) * esq (perpV z) * z i'' / 2)

/-! ## The explicit second derivatives -/

theorem dd2_F1 {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i : Dir) (v w z : Dir → ℝ) :
    dd (dd (F1 χ R i) v) w z = dd (dd (chiR χ R) v) w z * YMFlow.Lib.Critical.m1 i z + dd (chiR χ R) v z * YMFlow.Lib.Critical.m1 i w +
      dd (chiR χ R) w z * YMFlow.Lib.Critical.m1 i v := by
  rw [show F1 χ R i = fun y => chiR χ R y * YMFlow.Lib.Critical.m1 i y from rfl, dd2_mul (contDiff_chiR hχ R) (contDiff_m1 i),
    dd2_m1, dd_m1, dd_m1]
  ring

theorem dd2_F2 {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i : Dir) (v w z : Dir → ℝ) :
    dd (dd (F2 χ R i) v) w z = dd (dd (chiR χ R) v) w z * YMFlow.Lib.Critical.m2 i z + dd (chiR χ R) v z * dd (YMFlow.Lib.Critical.m2 i) w z +
      dd (chiR χ R) w z * dd (YMFlow.Lib.Critical.m2 i) v z + chiR χ R z * dd (dd (YMFlow.Lib.Critical.m2 i) v) w z := by
  rw [show F2 χ R i = fun y => chiR χ R y * YMFlow.Lib.Critical.m2 i y from rfl, dd2_mul (contDiff_chiR hχ R) (contDiff_m2 i)]

theorem contDiff_Hf {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i a : Dir) : ContDiff ℝ ∞ (Hf χ R i a) :=
  (contDiff_chiR hχ R).mul ((contDiff_Bv a).mul (contDiff_m1 i))

theorem dd_Hf {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i a : Dir) (v z : Dir → ℝ) :
    dd (Hf χ R i a) v z = dd (chiR χ R) v z * (Bv a z * YMFlow.Lib.Critical.m1 i z) + chiR χ R z * (Bv a v * YMFlow.Lib.Critical.m1 i z + Bv a z * YMFlow.Lib.Critical.m1 i v) := by
  rw [show Hf χ R i a = fun y => chiR χ R y * (Bv a y * YMFlow.Lib.Critical.m1 i y) from rfl,
    dd_mul ((contDiff_chiR hχ R).differentiable (by simp) z)
      (((contDiff_Bv a).mul (contDiff_m1 i)).differentiable (by simp) z),
    dd_mul ((contDiff_Bv a).differentiable (by simp) z) ((contDiff_m1 i).differentiable (by simp) z), dd_Bv, dd_m1]

/-! ## The continuum lines -/

/-- **Order one**: the moment contraction is `-N₁`. -/
theorem Q1_eq {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i'' : Dir) (z : Dir → ℝ) :
    ∑ i, mq (fun a b => (1 / 2) * dd (dd (F1 χ R i) (ev b)) (ev a) z) i'' i = -Np χ R i'' z := by
  simp only [dd2_F1 hχ, dd2_chiR hχ, dd_chiR hχ]
  simp only [mq, Np, YMFlow.Lib.Critical.m1, perpV, OmegaM, Lib.Misc.dot, ev, esq, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Pi.single_apply]
  fin_cases i'' <;> simp <;> ring

/-- **Order two**: the moment contraction plus the `K₁` term is `-N₂`. -/
theorem Q2_eq {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i'' : Dir) (z : Dir → ℝ) :
    ∑ i, mq (fun a b => dd (Hf χ R i a) (ev b) z + (1 / 2) * dd (dd (F2 χ R i) (ev b)) (ev a) z) i'' i +
      (3 / 2) * ∑ i, OmegaM i'' i * F1 χ R i z = -Nq χ R i'' z := by
  simp only [dd2_F2 hχ, dd_Hf hχ, dd2_chiR hχ, dd_chiR hχ, dd_m2, dd2_m2]
  simp only [mq, Nq, F1, YMFlow.Lib.Critical.m1, YMFlow.Lib.Critical.m2, Bv, perpV, OmegaM, Lib.Misc.dot, ev, esq, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Pi.single_apply]
  fin_cases i'' <;> simp <;> ring

end YMFlow.M3.Proofs.Insert
