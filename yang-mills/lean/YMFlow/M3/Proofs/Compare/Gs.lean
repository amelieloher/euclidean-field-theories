module

public import YMFlow.M3.Proofs.Compare.SizeOps
public import YMFlow.Lib.Laplace.Laplace03
public import YMFlow.Lib.Critical.Critical04
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import YMFlow.Lib.Misc.XQ1

/-!
# l.compare: the size of the continuum line `𝕊G̊_R𝕊*` (B:724, "By Lemma l.generator, … the sizes `R^{-2}`")

The coefficients of `G̊_R` (B:153) are `R^{2j-2}` times a fixed function of `x/R`, smooth away from `0`
(`gsA_scale`); on the annulus `R/4 ≤ |x| ≤ 4R` its derivatives are bounded by compactness (`gs_scaled_bd`). At the
other displacements of the joint links, `|x| ≥ 1/(2b)` or `x = 0` (`gs_esq_ge`), and the coefficients are bounded by
a power of `R + |x|` (`gsA_glob`). Hence `sG(𝕊G̊_R𝕊*)` has the size `R^{-2}` (`hasSize_sGs`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward YMFlow.Lib.Resolvent YMFlow.Lib.Series
open scoped ContDiff

variable {N : ℕ}

/-! ## The coefficients of `G̊_R` -/

/-- The coefficient of `t⁰` of the entry `(i,i')` of `G̊_R(x)` (B:152-153). -/
@[expose] def gsA0 (i i' : Dir) (x : Dir → ℝ) : ℝ := (if i = i' then 1 else 0) * (YMFlow.Lib.Laplace.kap * (esq x)⁻¹)

/-- The coefficient of `t` (times `ad_X`). -/
@[expose] def gsA1 (i i' : Dir) (R : ℝ) (x : Dir → ℝ) : ℝ := -(YMFlow.Lib.Laplace.kap * (varsig R x * OmegaM i i'))

/-- The coefficient of `t²` (times `ad_X²`). -/
@[expose] def gsA2 (i i' : Dir) (R : ℝ) (x : Dir → ℝ) : ℝ :=
  YMFlow.Lib.Laplace.kap * (-((if i = i' then 1 else 0) * (esq x / 64 + qfrak x * varsig R x / 48)) +
    (esq x * varsig R x / 4 - esq x / 6) * (OmegaM * OmegaM) i i' + perpV x i * perpV x i' / 12)

/-- The coefficients of `t^j`. -/
@[expose] def gsA (j : Fin 3) (i i' : Dir) (R : ℝ) (x : Dir → ℝ) : ℝ := ![gsA0 i i' x, gsA1 i i' R x, gsA2 i i' R x] j

/-- The matrices of `t^j`: `1`, `ad_X`, `ad_X²`. -/
@[expose] def gsM (X : Lie N) (j : Fin 3) : LieEnd N := ![1, adMat X, adMat X * adMat X] j

theorem gsA_0 (i i' : Dir) (R : ℝ) (x : Dir → ℝ) : gsA 0 i i' R x = gsA0 i i' x := rfl
theorem gsA_1 (i i' : Dir) (R : ℝ) (x : Dir → ℝ) : gsA 1 i i' R x = gsA1 i i' R x := rfl
theorem gsA_2 (i i' : Dir) (R : ℝ) (x : Dir → ℝ) : gsA 2 i i' R x = gsA2 i i' R x := rfl
theorem gsM_0 (X : Lie N) : gsM X 0 = 1 := rfl
theorem gsM_1 (X : Lie N) : gsM X 1 = adMat X := rfl
theorem gsM_2 (X : Lie N) : gsM X 2 = adMat X * adMat X := rfl

theorem gcirc_entry (X : Lie N) (t R : ℝ) (i i' : Dir) (x : Dir → ℝ) (α β : LieIdx N) :
    Gcirc X t R i i' x α β = gsA 0 i i' R x * gsM X 0 α β + t * (gsA 1 i i' R x * gsM X 1 α β) +
      t ^ 2 * (gsA 2 i i' R x * gsM X 2 α β) := by
  have hz : zfrak X t * zfrak X t = t ^ 2 • (adMat X * adMat X) := by
    rw [zfrak, smul_mul_smul_comm, sq]
  simp only [Gcirc, Scirc, hz]
  by_cases h : i = i'
  · subst h
    simp only [if_true, one_mul, zfrak, gsA_0, gsA_1, gsA_2, gsM_0, gsM_1, gsM_2, gsA0, gsA1,
      gsA2, YMFlow.Lib.Laplace.kap, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · simp only [h, if_false, zero_mul, zfrak, gsA_0, gsA_1, gsA_2, gsM_0, gsM_1, gsM_2, gsA0, gsA1, gsA2, YMFlow.Lib.Laplace.kap,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, neg_zero, zero_add]
    ring

/-- The Taylor coefficients of a quadratic polynomial. -/
theorem tc_quad (c₀ c₁ c₂ : ℝ) (j : Fin 3) :
    taylorCoeff j (fun t => c₀ + t * c₁ + t ^ 2 * c₂) = ![c₀, c₁, c₂] j := by
  have h0 : ContDiff ℝ 2 (fun t : ℝ => t ^ 0 * c₀) := by fun_prop
  have h1 : ContDiff ℝ 2 (fun t : ℝ => t ^ 1 * c₁) := by fun_prop
  have h2 : ContDiff ℝ 2 (fun t : ℝ => t ^ 2 * c₂) := by fun_prop
  have e : (fun t : ℝ => c₀ + t * c₁ + t ^ 2 * c₂) = fun t => (t ^ 0 * c₀ + t ^ 1 * c₁) + t ^ 2 * c₂ :=
    funext fun t => by ring
  have hj : (j : ℕ) ≤ 2 := by omega
  rw [e, YMFlow.Lib.Taylor.taylorCoeff_add (h0.add h1) h2 hj, YMFlow.Lib.Taylor.taylorCoeff_add h0 h1 hj,
    YMFlow.Lib.Taylor.taylorCoeff_pow_mul, YMFlow.Lib.Taylor.taylorCoeff_pow_mul,
    YMFlow.Lib.Taylor.taylorCoeff_pow_mul]
  fin_cases j <;> simp

/-! ## A smooth profile -/

/-- A smooth function equal to `s` for `s ≥ 1/64` and positive everywhere. -/
@[expose] def gsRho (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition (128 * s - 1)) * (1 / 256) + Real.smoothTransition (128 * s - 1) * s

theorem gsRho_pos (s : ℝ) : 0 < gsRho s := by
  have h0 := Real.smoothTransition.nonneg (128 * s - 1)
  have h1 := Real.smoothTransition.le_one (128 * s - 1)
  unfold gsRho
  by_cases hs : s ≤ 1 / 128
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · push Not at hs
    rcases h0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have : 0 < Real.smoothTransition (128 * s - 1) * s := mul_pos h (by linarith)
      have : 0 ≤ (1 - Real.smoothTransition (128 * s - 1)) * (1 / 256) := by nlinarith
      linarith

theorem gsRho_eq {s : ℝ} (hs : 1 / 64 ≤ s) : gsRho s = s := by
  unfold gsRho
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem contDiff_gsRho : ContDiff ℝ ∞ gsRho := by
  have h : ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (128 * s - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_id)

theorem contDiff_qfrak : ContDiff ℝ ∞ qfrak := by
  unfold qfrak; fun_prop

theorem contDiff_perpV (i : Dir) : ContDiff ℝ ∞ fun x => perpV x i := by
  unfold perpV Matrix.mulVec dotProduct; fun_prop

/-- The stand-in for `ς_1(y) = log|y|`. -/
@[expose] def gsL (y : Dir → ℝ) : ℝ := 1 / 2 * Real.log (gsRho (esq y))

theorem contDiff_gsL : ContDiff ℝ ∞ gsL :=
  contDiff_const.mul ((contDiff_gsRho.comp Lib.Torus.contDiff_esq).log fun _ => (gsRho_pos _).ne')

/-- The profiles (`R = 1`, smooth everywhere, equal to the coefficients for `|y|² ≥ 1/64`). -/
@[expose] def gsP (j : Fin 3) (i i' : Dir) (y : Dir → ℝ) : ℝ :=
  ![(if i = i' then 1 else 0) * (YMFlow.Lib.Laplace.kap * (gsRho (esq y))⁻¹), -(YMFlow.Lib.Laplace.kap * (gsL y * OmegaM i i')),
    YMFlow.Lib.Laplace.kap * (-((if i = i' then 1 else 0) * (esq y / 64 + qfrak y * gsL y / 48)) +
      (esq y * gsL y / 4 - esq y / 6) * (OmegaM * OmegaM) i i' + perpV y i * perpV y i' / 12)] j

theorem contDiff_gsP (j : Fin 3) (i i' : Dir) : ContDiff ℝ ∞ (gsP j i i') := by
  have hinv : ContDiff ℝ ∞ fun y => (gsRho (esq y))⁻¹ :=
    (contDiff_gsRho.comp Lib.Torus.contDiff_esq).inv fun _ => (gsRho_pos _).ne'
  fin_cases j
  · exact contDiff_const.mul (contDiff_const.mul hinv)
  · exact (contDiff_const.mul (contDiff_gsL.mul contDiff_const)).neg
  · refine contDiff_const.mul (((contDiff_const.mul (Lib.Torus.contDiff_esq.div_const _ |>.add
      ((contDiff_qfrak.mul contDiff_gsL).div_const _))).neg.add ?_).add
      (((contDiff_perpV i).mul (contDiff_perpV i')).div_const _))
    exact (((Lib.Torus.contDiff_esq.mul contDiff_gsL).div_const _).sub (Lib.Torus.contDiff_esq.div_const _)).mul contDiff_const

theorem gsL_scale {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : 1 / 64 ≤ esq (R⁻¹ • x)) :
    gsL (R⁻¹ • x) = varsig R x := by
  have hx0 : 0 < esq x := by
    rw [YMFlow.Lib.Misc.esq_smul] at hx
    by_contra h; push Not at h
    have : R⁻¹ ^ 2 * esq x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  unfold gsL varsig enorm4
  rw [gsRho_eq hx, YMFlow.Lib.Misc.esq_smul, Real.log_div (Real.sqrt_pos.2 hx0).ne' hR.ne', Real.log_sqrt hx0.le,
    Real.log_mul (by positivity) hx0.ne', inv_pow, Real.log_inv, Real.log_pow]
  push_cast; ring

/-- **Scaling**: on `|x/R|² ≥ 1/64` the coefficient of `t^j` is `R^{2j-2}` times the profile at `x/R`. -/
theorem gsA_scale (j : Fin 3) (i i' : Dir) {R : ℝ} (hR : 0 < R) {x : Dir → ℝ} (hx : 1 / 64 ≤ esq (R⁻¹ • x)) :
    gsA j i i' R x = R ^ (2 * (j : ℕ)) * (R ^ 2)⁻¹ * gsP j i i' (R⁻¹ • x) := by
  have hL := gsL_scale hR hx
  have hE := gsRho_eq hx
  rw [YMFlow.Lib.Misc.esq_smul] at hE
  have hq := YMFlow.Lib.Misc.qfrak_smul R⁻¹ x
  have hp := YMFlow.Lib.Misc.perpV_smul R⁻¹ x
  have hR2 : R ^ 2 ≠ 0 := by positivity
  match j with
  | 0 =>
    show gsA0 i i' x = R ^ (2 * 0) * (R ^ 2)⁻¹ * ((if i = i' then 1 else 0) * (YMFlow.Lib.Laplace.kap * (gsRho (esq (R⁻¹ • x)))⁻¹))
    rw [YMFlow.Lib.Misc.esq_smul, hE, gsA0, mul_zero, pow_zero]
    field_simp
  | 1 =>
    show gsA1 i i' R x = R ^ (2 * 1) * (R ^ 2)⁻¹ * -(YMFlow.Lib.Laplace.kap * (gsL (R⁻¹ • x) * OmegaM i i'))
    rw [hL, gsA1]
    field_simp
  | 2 =>
    show gsA2 i i' R x = R ^ (2 * 2) * (R ^ 2)⁻¹ * (YMFlow.Lib.Laplace.kap * (-((if i = i' then 1 else 0) * (esq (R⁻¹ • x) / 64 +
      qfrak (R⁻¹ • x) * gsL (R⁻¹ • x) / 48)) + (esq (R⁻¹ • x) * gsL (R⁻¹ • x) / 4 - esq (R⁻¹ • x) / 6) *
      (OmegaM * OmegaM) i i' + perpV (R⁻¹ • x) i * perpV (R⁻¹ • x) i' / 12))
    rw [hL, YMFlow.Lib.Misc.esq_smul, hq, hp, hp, gsA2]
    field_simp

/-! ## Derivatives of a scaled profile -/

theorem gs_scaled_bd {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (q : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ R : ℝ, 0 < R → ∀ x : Dir → ℝ, enorm4 x ≤ 4 * R →
      ‖iteratedFDeriv ℝ q (fun x => f (R⁻¹ • x)) x‖ ≤ M * R ^ (-(q : ℝ)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Dir → ℝ) 4).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := q) (by exact_mod_cast le_top)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun R hR x hx => ?_⟩
  set g : (Dir → ℝ) →L[ℝ] (Dir → ℝ) := R⁻¹ • ContinuousLinearMap.id ℝ (Dir → ℝ)
  have e : (fun x => f (R⁻¹ • x)) = f ∘ g := rfl
  have hg : ‖g‖ ≤ R⁻¹ := by
    refine (norm_smul_le R⁻¹ (ContinuousLinearMap.id ℝ (Dir → ℝ))).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    exact mul_le_of_le_one_right (inv_pos.2 hR).le ContinuousLinearMap.norm_id_le
  have hgx : g x ∈ Metric.closedBall (0 : Dir → ℝ) 4 := by
    rw [mem_closedBall_zero_iff]
    show ‖R⁻¹ • x‖ ≤ 4
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    calc R⁻¹ * ‖x‖ ≤ R⁻¹ * (4 * R) := mul_le_mul_of_nonneg_left ((Lib.Poly.norm_le_enorm4 x).trans hx) (inv_pos.2 hR).le
      _ = 4 := by field_simp
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right g hf x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_neg hR.le, Real.rpow_natCast, ← inv_pow]
  exact mul_le_mul ((hM _ hgx).trans (le_max_left _ _)) (pow_le_pow_left₀ (norm_nonneg _) hg q)
    (by positivity) (le_max_right _ _)

/-! ## The frames of `𝕊G̊_R𝕊*` -/

section Frames

variable {b : ℕ} {X : Lie N}

theorem gs_entry (R t : ℝ) (e e' : JLink) (α β : LieIdx N) :
    ((jlen b e * jlen b e') • extZero (Gcirc X t R (jdir e) (jdir e'))
      ((jointLinkSites b).pos e - (jointLinkSites b).pos e')) α β =
    jlen b e * jlen b e' * (if (jointLinkSites b).pos e - (jointLinkSites b).pos e' = 0 then 0 else
      gsA 0 (jdir e) (jdir e') R ((jointLinkSites b).pos e - (jointLinkSites b).pos e') * gsM X 0 α β +
      t * (gsA 1 (jdir e) (jdir e') R ((jointLinkSites b).pos e - (jointLinkSites b).pos e') * gsM X 1 α β) +
      t ^ 2 * (gsA 2 (jdir e) (jdir e') R ((jointLinkSites b).pos e - (jointLinkSites b).pos e') * gsM X 2 α β)) := by
  rw [Matrix.smul_apply, smul_eq_mul, extZero]
  split_ifs
  · rw [Matrix.zero_apply]
  · rw [gcirc_entry]

/-- The coefficients of `𝕊G̊_R𝕊*` in transport frames. -/
theorem gs_frame (R : ℝ) (j : Fin 3) (e e' : JLink) (α β : LieIdx N) :
    taylorCoeff j (fun t => (sGsKer b X R).frame X (jointLinkSites b) (jointLinkSites b) t e e' α β) =
      jlen b e * jlen b e' * (if (jointLinkSites b).pos e - (jointLinkSites b).pos e' = 0 then 0 else
        gsA j (jdir e) (jdir e') R ((jointLinkSites b).pos e - (jointLinkSites b).pos e') * gsM X j α β) := by
  set Fr : ℝ → JLink → JLink → LieEnd N := fun t e e' => (jlen b e * jlen b e') •
    extZero (Gcirc X t R (jdir e) (jdir e')) ((jointLinkSites b).pos e - (jointLinkSites b).pos e')
  have hSm : YMFlow.Lib.Taylor.SmM (fun t => Fr t e e') := fun a c => by
    simp only [Fr, gs_entry]
    split_ifs
    · fun_prop
    · fun_prop
  have h := congrFun (congrFun (YMFlow.Lib.Taylor.tcM_frame_ofFrame X (jointLinkSites b) (jointLinkSites b) Fr e e'
    hSm j) α) β
  change taylorCoeff j (fun t => (sGsKer b X R).frame X (jointLinkSites b) (jointLinkSites b) t e e' α β) =
    taylorCoeff j (fun t => Fr t e e' α β) at h
  rw [h]
  simp only [Fr, gs_entry]
  split_ifs
  · simp only [mul_zero]; exact YMFlow.Lib.Taylor.taylorCoeff_zero_fun j
  · set w := jlen b e * jlen b e'
    set x := (jointLinkSites b).pos e - (jointLinkSites b).pos e'
    have e2 : (fun t => w * (gsA 0 (jdir e) (jdir e') R x * gsM X 0 α β + t * (gsA 1 (jdir e) (jdir e') R x *
        gsM X 1 α β) + t ^ 2 * (gsA 2 (jdir e) (jdir e') R x * gsM X 2 α β))) = fun t =>
        w * (gsA 0 (jdir e) (jdir e') R x * gsM X 0 α β) + t * (w * (gsA 1 (jdir e) (jdir e') R x * gsM X 1 α β)) +
          t ^ 2 * (w * (gsA 2 (jdir e) (jdir e') R x * gsM X 2 α β)) := funext fun t => by ring
    rw [e2, tc_quad]
    match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

/-- The positions of the joint links lie in `(2b)⁻¹ℤ⁴`. -/
theorem gs_pos_int (hb : 0 < b) (e : JLink) (k : Dir) : ∃ m : ℤ, 2 * (b : ℝ) * (jointLinkSites b).pos e k = m := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rcases e with e | e
  · refine ⟨2 * e.1 k + if k = e.2 then 1 else 0, ?_⟩
    change 2 * (b : ℝ) * ((b : ℝ)⁻¹ • midpt e) k = _
    simp only [midpt, ptR, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> push_cast <;> field_simp
  · refine ⟨2 * b * e.1 k + if k = e.2 then (b : ℤ) else 0, ?_⟩
    change 2 * (b : ℝ) * midpt e k = _
    simp only [midpt, ptR, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> push_cast <;> ring

theorem gs_esq_ge (hb : 0 < b) {e e' : JLink} (h : (jointLinkSites b).pos e - (jointLinkSites b).pos e' ≠ 0) :
    (2 * (b : ℝ))⁻¹ ^ 2 ≤ esq ((jointLinkSites b).pos e - (jointLinkSites b).pos e') := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  obtain ⟨m, hm⟩ := gs_pos_int hb e k
  obtain ⟨m', hm'⟩ := gs_pos_int hb e' k
  have hb2 : (0 : ℝ) < 2 * b := by positivity
  set x := (jointLinkSites b).pos e - (jointLinkSites b).pos e'
  have hx : 2 * (b : ℝ) * x k = ((m - m' : ℤ) : ℝ) := by
    simp only [x, Pi.sub_apply]; push_cast; rw [← hm, ← hm']; ring
  have hmm : m - m' ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hx
    exact hk (by simpa [hb2.ne'] using hx)
  have h1 : (1 : ℝ) ≤ |((m - m' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hmm
  rw [← hx, abs_mul, abs_of_pos hb2] at h1
  have h2 : (2 * (b : ℝ))⁻¹ ≤ |x k| := by
    rw [inv_le_iff_one_le_mul₀ hb2, mul_comm]; exact h1
  calc (2 * (b : ℝ))⁻¹ ^ 2 ≤ |x k| ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = x k ^ 2 := sq_abs _
    _ ≤ esq x := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i)) (Finset.mem_univ k)

end Frames

/-! ## Global bounds of the coefficients -/

theorem gs_abs_log_le {u : ℝ} (hu : 0 < u) : |Real.log u| ≤ u + u⁻¹ := by
  have hi := inv_pos.2 hu
  rw [abs_le]; constructor
  · have := Real.log_le_sub_one_of_pos hi
    rw [Real.log_inv] at this; linarith
  · have := Real.log_le_sub_one_of_pos hu; linarith

theorem gs_perp_le (x : Dir → ℝ) (i : Dir) : |perpV x i| ≤ enorm4 x := by
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg x
  fin_cases i <;> simp [perpV, OmegaM, Matrix.mulVec, dotProduct, Lib.Misc.abs_le_enorm4, h0]

theorem gs_omega_le (i i' : Dir) : |OmegaM i i'| ≤ 1 := by
  fin_cases i <;> fin_cases i' <;> simp [OmegaM]

theorem gs_omega2_le (i i' : Dir) : |(OmegaM * OmegaM) i i'| ≤ 1 := by
  fin_cases i <;> fin_cases i' <;> simp [OmegaM, Matrix.mul_apply]

/-- The coefficients are at most `K_δ(R + |x|)³` at the displacements with `|x| ≥ δ`. -/
theorem gsA_glob {δ R : ℝ} (hδ : 0 < δ) (hR : 2 ≤ R) {x : Dir → ℝ} (hx : δ ^ 2 ≤ esq x) (j : Fin 3) (i i' : Dir) :
    |gsA j i i' R x| ≤ (2 + δ⁻¹ + (δ ^ 2)⁻¹) * (R + enorm4 x) ^ 3 := by
  have h0 := YMFlow.Lib.Misc.enorm4_nonneg x
  set Y := R + enorm4 x
  have hY : 1 ≤ Y := by linarith
  have hEY : enorm4 x ≤ Y := by linarith
  have hδe : δ ≤ enorm4 x := by
    exact (Real.le_sqrt hδ.le (Finset.sum_nonneg fun i _ => sq_nonneg (x i))).2 hx
  have he0 : 0 < enorm4 x := hδ.trans_le hδe
  have hesq : esq x ≤ Y ^ 2 := by rw [Lib.Misc.esq_eq_sq]; exact pow_le_pow_left₀ h0 hEY 2
  have hL : |varsig R x| ≤ Y * (1 + δ⁻¹) := by
    unfold varsig
    refine (gs_abs_log_le (div_pos he0 (by linarith))).trans ?_
    rw [inv_div]
    have h1 : enorm4 x / R ≤ Y := (div_le_self h0 (by linarith)).trans hEY
    have h2 : R / enorm4 x ≤ Y * δ⁻¹ := by
      rw [div_le_iff₀ he0]
      calc R ≤ Y := by linarith
        _ = Y * δ⁻¹ * δ := by field_simp
        _ ≤ Y * δ⁻¹ * enorm4 x := mul_le_mul_of_nonneg_left hδe (by positivity)
    linarith
  have hY2 : Y ^ 2 ≤ Y ^ 3 := pow_le_pow_right₀ hY (by norm_num)
  have hY13 : Y ≤ Y ^ 3 := by nlinarith
  have hc0 := YMFlow.Lib.Critical.cc0_pos
  have hc1 := YMFlow.Lib.Critical.cc0_le_one
  have hdi : 0 ≤ δ⁻¹ := by positivity
  have hdi2 : 0 ≤ (δ ^ 2)⁻¹ := by positivity
  have hesq0 : 0 < esq x := by rw [Lib.Misc.esq_eq_sq]; positivity
  have hY3 : 0 ≤ Y ^ 3 := by positivity
  match j with
  | 0 =>
    show |(if i = i' then 1 else 0) * (YMFlow.Lib.Laplace.kap * (esq x)⁻¹)| ≤ _
    have hinv : (esq x)⁻¹ ≤ (δ ^ 2)⁻¹ := inv_anti₀ (by positivity) hx
    have : |(if i = i' then (1 : ℝ) else 0) * (YMFlow.Lib.Laplace.kap * (esq x)⁻¹)| ≤ (δ ^ 2)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_pos hc0, abs_of_pos (inv_pos.2 hesq0)]
      have : |(if i = i' then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      calc _ ≤ 1 * (1 * (δ ^ 2)⁻¹) := mul_le_mul this (mul_le_mul hc1 hinv (inv_pos.2 hesq0).le (by norm_num))
            (mul_nonneg hc0.le (inv_pos.2 hesq0).le) (by norm_num)
        _ = _ := by ring
    nlinarith
  | 1 =>
    show |-(YMFlow.Lib.Laplace.kap * (varsig R x * OmegaM i i'))| ≤ _
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos hc0]
    have hO := gs_omega_le i i'
    have : YMFlow.Lib.Laplace.kap * (|varsig R x| * |OmegaM i i'|) ≤ Y * (1 + δ⁻¹) :=
      calc _ ≤ 1 * (Y * (1 + δ⁻¹) * 1) := mul_le_mul hc1 (mul_le_mul hL hO (abs_nonneg _) (by positivity))
            (by positivity) (by norm_num)
        _ = _ := by ring
    nlinarith
  | 2 =>
    show |YMFlow.Lib.Laplace.kap * (-((if i = i' then 1 else 0) * (esq x / 64 + qfrak x * varsig R x / 48)) +
      (esq x * varsig R x / 4 - esq x / 6) * (OmegaM * OmegaM) i i' + perpV x i * perpV x i' / 12)| ≤ _
    have hq := Lib.Misc.gs_qfrak_le x
    have hO := gs_omega2_le i i'
    have hp1 := gs_perp_le x i
    have hp2 := gs_perp_le x i'
    have he0' : 0 ≤ esq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    have hd : |(if i = i' then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
    have hL0 : 0 ≤ |varsig R x| := abs_nonneg _
    have hA : |(if i = i' then (1 : ℝ) else 0) * (esq x / 64 + qfrak x * varsig R x / 48)| ≤
        Y ^ 2 / 64 + Y ^ 2 * (Y * (1 + δ⁻¹)) / 48 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hd).trans ((abs_add_le _ _).trans ?_)
      rw [abs_div, abs_div, abs_mul, abs_of_nonneg he0']
      have : |qfrak x| * |varsig R x| ≤ Y ^ 2 * (Y * (1 + δ⁻¹)) :=
        mul_le_mul (hq.trans hesq) hL hL0 (by positivity)
      norm_num; linarith
    have hB : |(esq x * varsig R x / 4 - esq x / 6) * (OmegaM * OmegaM) i i'| ≤
        Y ^ 2 * (Y * (1 + δ⁻¹)) / 4 + Y ^ 2 / 6 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) hO).trans ((abs_sub _ _).trans ?_)
      rw [abs_div, abs_div, abs_mul, abs_of_nonneg he0']
      have : esq x * |varsig R x| ≤ Y ^ 2 * (Y * (1 + δ⁻¹)) := mul_le_mul hesq hL hL0 (by positivity)
      norm_num; linarith
    have hC : |perpV x i * perpV x i' / 12| ≤ Y ^ 2 / 12 := by
      rw [abs_div, abs_mul]
      have : |perpV x i| * |perpV x i'| ≤ Y * Y := mul_le_mul (hp1.trans hEY) (hp2.trans hEY) (abs_nonneg _)
        (by positivity)
      norm_num; nlinarith
    rw [abs_mul, abs_of_pos hc0]
    have hS' : |-((if i = i' then 1 else 0) * (esq x / 64 + qfrak x * varsig R x / 48)) +
        (esq x * varsig R x / 4 - esq x / 6) * (OmegaM * OmegaM) i i' + perpV x i * perpV x i' / 12| ≤
        Y ^ 3 * (2 + δ⁻¹) := by
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_neg _).trans_le hA) hB)) hC).trans ?_
      nlinarith
    calc YMFlow.Lib.Laplace.kap * _ ≤ 1 * (Y ^ 3 * (2 + δ⁻¹)) := mul_le_mul hc1 hS' (abs_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith

end YMFlow.M3.Proofs.Compare
