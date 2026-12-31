module

public import SigmaModel.Proofs.Stiff.DiskExtension.Calculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The radial functions of `CentreDiskExtension` (P2:L2772–2796)

First and second derivatives of `√(1-|w|²)`, `log (1-|w|²)` and of the block observation
cost `1 - ⟪V, m/|m|⟫`, with bounds near the origin and near the unit vector `V`.
-/

public section

namespace SigmaModel.CentreDiskExtension

open Filter
open scoped Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem inner_le_one {a b : H} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : |⟪a, b⟫| ≤ 1 :=
  (abs_real_inner_le_norm a b).trans
    ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- The height of the sphere over a tangent vector. -/
noncomputable def root (w : H) : ℝ := Real.sqrt (1 - ‖w‖ ^ 2)

omit [InnerProductSpace ℝ H] in
theorem root_eq (w : H) : root w = Real.sqrt (1 - ‖w‖ ^ 2) := (rfl)

omit [InnerProductSpace ℝ H] in
theorem sq_norm_lt_one {w : H} (hw : ‖w‖ < 1) : 0 < 1 - ‖w‖ ^ 2 := by
  have := norm_nonneg w
  nlinarith

theorem contDiffAt_root {w : H} (hw : ‖w‖ < 1) {n : ℕ∞} : ContDiffAt ℝ n (root (H := H)) w :=
  (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt (sq_norm_lt_one hw).ne'

omit [InnerProductSpace ℝ H] in
theorem root_pos {w : H} (hw : ‖w‖ < 1) : 0 < root w := Real.sqrt_pos.mpr (sq_norm_lt_one hw)

omit [InnerProductSpace ℝ H] in
theorem root_sq {w : H} (hw : ‖w‖ < 1) : root w ^ 2 = 1 - ‖w‖ ^ 2 :=
  Real.sq_sqrt (sq_norm_lt_one hw).le

omit [InnerProductSpace ℝ H] in
theorem root_zero : root (0 : H) = 1 := by simp [root]

omit [InnerProductSpace ℝ H] in
theorem root_le_one (w : H) : root w ≤ 1 := by
  refine (Real.sqrt_le_sqrt (?_ : 1 - ‖w‖ ^ 2 ≤ 1)).trans_eq Real.sqrt_one
  nlinarith [sq_nonneg ‖w‖]

omit [InnerProductSpace ℝ H] in
theorem half_le_root {w : H} (hw : ‖w‖ ≤ 1 / 2) : 1 / 2 ≤ root w := by
  have h : ‖w‖ < 1 := by linarith
  have h1 := root_sq h
  have h2 := (root_pos h).le
  have := norm_nonneg w
  nlinarith

omit [InnerProductSpace ℝ H] in
theorem one_sub_root_le {w : H} (hw : ‖w‖ < 1) : 1 - root w ≤ ‖w‖ ^ 2 := by
  have h1 := root_sq hw
  have h2 := (root_pos hw).le
  have h3 := root_le_one w
  nlinarith

private theorem hasFDerivAt_sq (w : H) :
    HasFDerivAt (fun v : H => 1 - ‖v‖ ^ 2) (-(2 • innerSL ℝ w)) w :=
  (hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_sub 1

theorem fderiv_root {w : H} (hw : ‖w‖ < 1) (a : H) :
    fderiv ℝ (root (H := H)) w a = -⟪w, a⟫ / root w := by
  have h := (hasFDerivAt_sq w).sqrt (sq_norm_lt_one hw).ne'
  change HasFDerivAt (root (H := H)) _ w at h
  rw [h.fderiv]
  change (1 / (2 * root w)) * (-(2 • ⟪w, a⟫)) = _
  have := (root_pos hw).ne'
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

private theorem hasFDerivAt_inner (b w : H) :
    HasFDerivAt (fun v : H => ⟪v, b⟫) (innerSL ℝ b) w := by
  have h : (fun v : H => ⟪v, b⟫) = innerSL ℝ b := by
    funext v
    exact real_inner_comm _ _
  rw [h]
  exact (innerSL ℝ b).hasFDerivAt

theorem hess_root {w : H} (hw : ‖w‖ < 1) (a b : H) :
    hess (root (H := H)) w a b = -⟪a, b⟫ / root w - ⟪w, a⟫ * ⟪w, b⟫ / root w ^ 3 := by
  have hr := (root_pos hw).ne'
  have h : (fun v => fderiv ℝ (root (H := H)) v b) =ᶠ[𝓝 w]
      fun v => -⟪v, b⟫ * (root v)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with v hv
    rw [fderiv_root hv, div_eq_mul_inv]
  have hroot := ((contDiffAt_root hw (n := 2)).differentiableAt (by norm_num)).hasFDerivAt
  have hinv := (hasDerivAt_inv hr).comp_hasFDerivAt w hroot
  have hd := (hasFDerivAt_inner b w).neg.mul hinv
  rw [hess_eq_fderiv (contDiffAt_root hw (n := 2)), h.fderiv_eq]
  change fderiv ℝ ((-fun v : H => ⟪v, b⟫) * (Inv.inv ∘ root)) w a = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, Function.comp_apply, smul_eq_mul,
    innerSL_apply_apply, fderiv_root hw, real_inner_comm a b]
  field_simp
  ring

theorem abs_fderiv_root_le {w : H} (hw : ‖w‖ ≤ 1 / 2) {a : H} (ha : ‖a‖ ≤ 1) :
    |fderiv ℝ (root (H := H)) w a| ≤ 2 * ‖w‖ := by
  have h1 : ‖w‖ < 1 := by linarith
  have h2 := half_le_root hw
  rw [fderiv_root h1, abs_div, abs_neg, abs_of_pos (root_pos h1), div_le_iff₀ (root_pos h1)]
  have h3 : |⟪w, a⟫| ≤ ‖w‖ :=
    (abs_real_inner_le_norm w a).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
  refine h3.trans ?_
  nlinarith [norm_nonneg w]

theorem abs_hess_root_le {w : H} (hw : ‖w‖ ≤ 1 / 2) {a b : H} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |hess (root (H := H)) w a b| ≤ 4 := by
  have h1 : ‖w‖ < 1 := by linarith
  have h2 := half_le_root hw
  have hwn := norm_nonneg w
  have hab : |⟪a, b⟫| ≤ 1 := inner_le_one ha hb
  have hwa : |⟪w, a⟫| ≤ 1 / 2 := (abs_real_inner_le_norm w a).trans
    ((mul_le_of_le_one_right hwn ha).trans hw)
  have hwb : |⟪w, b⟫| ≤ 1 / 2 := (abs_real_inner_le_norm w b).trans
    ((mul_le_of_le_one_right hwn hb).trans hw)
  have h3 : (1 / 8 : ℝ) ≤ root w ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h2 3
    norm_num at this ⊢
    exact this
  rw [hess_root h1]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_neg, abs_div, abs_of_pos (root_pos h1),
    abs_of_pos (pow_pos (root_pos h1) 3), abs_mul]
  have h4 : |⟪a, b⟫| / root w ≤ 2 := by
    rw [div_le_iff₀ (root_pos h1)]
    linarith
  have h5 : |⟪w, a⟫| * |⟪w, b⟫| / root w ^ 3 ≤ 2 := by
    rw [div_le_iff₀ (pow_pos (root_pos h1) 3)]
    have := mul_le_mul hwa hwb (abs_nonneg _) (by norm_num)
    linarith
  linarith

/-- The logarithm of the area factor. -/
noncomputable def areaLog (w : H) : ℝ := Real.log (1 - ‖w‖ ^ 2)

omit [InnerProductSpace ℝ H] in
theorem areaLog_eq (w : H) : areaLog w = Real.log (1 - ‖w‖ ^ 2) := (rfl)

theorem contDiffAt_areaLog {w : H} (hw : ‖w‖ < 1) {n : ℕ∞} :
    ContDiffAt ℝ n (areaLog (H := H)) w :=
  (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log (sq_norm_lt_one hw).ne'

theorem fderiv_areaLog {w : H} (hw : ‖w‖ < 1) (a : H) :
    fderiv ℝ (areaLog (H := H)) w a = -2 * ⟪w, a⟫ / (1 - ‖w‖ ^ 2) := by
  have h := (hasFDerivAt_sq w).log (sq_norm_lt_one hw).ne'
  change HasFDerivAt (areaLog (H := H)) _ w at h
  rw [h.fderiv]
  change (1 - ‖w‖ ^ 2)⁻¹ * (-(2 • ⟪w, a⟫)) = _
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem hess_areaLog {w : H} (hw : ‖w‖ < 1) (a b : H) :
    hess (areaLog (H := H)) w a b =
      -2 * ⟪a, b⟫ / (1 - ‖w‖ ^ 2) - 4 * ⟪w, a⟫ * ⟪w, b⟫ / (1 - ‖w‖ ^ 2) ^ 2 := by
  have hr := (sq_norm_lt_one hw).ne'
  have h : (fun v => fderiv ℝ (areaLog (H := H)) v b) =ᶠ[𝓝 w]
      fun v => -2 * ⟪v, b⟫ * (1 - ‖v‖ ^ 2)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with v hv
    rw [fderiv_areaLog hv, div_eq_mul_inv]
  have hinv := (hasDerivAt_inv hr).comp_hasFDerivAt w (hasFDerivAt_sq w)
  have hd := ((hasFDerivAt_inner b w).const_mul (-2)).mul hinv
  rw [hess_eq_fderiv (contDiffAt_areaLog hw (n := 2)), h.fderiv_eq]
  change fderiv ℝ ((fun v : H => -2 * ⟪v, b⟫) * (Inv.inv ∘ fun v : H => 1 - ‖v‖ ^ 2)) w a = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, neg_apply, Function.comp_apply, smul_eq_mul,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, real_inner_comm a b]
  field_simp
  ring

theorem abs_hess_areaLog_le {w : H} (hw : ‖w‖ ≤ 1 / 2) {a b : H} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : |hess (areaLog (H := H)) w a b| ≤ 6 := by
  have h1 : ‖w‖ < 1 := by linarith
  have hwn := norm_nonneg w
  have hab : |⟪a, b⟫| ≤ 1 := inner_le_one ha hb
  have hwa : |⟪w, a⟫| ≤ 1 / 2 := (abs_real_inner_le_norm w a).trans
    ((mul_le_of_le_one_right hwn ha).trans hw)
  have hwb : |⟪w, b⟫| ≤ 1 / 2 := (abs_real_inner_le_norm w b).trans
    ((mul_le_of_le_one_right hwn hb).trans hw)
  have hp : (3 / 4 : ℝ) ≤ 1 - ‖w‖ ^ 2 := by nlinarith
  have hp0 : (0 : ℝ) < 1 - ‖w‖ ^ 2 := by linarith
  rw [hess_areaLog h1]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hp0, abs_of_pos (pow_pos hp0 2), abs_mul, abs_mul, abs_mul]
  norm_num only [abs_neg, Nat.abs_ofNat]
  have h4 : 2 * |⟪a, b⟫| / (1 - ‖w‖ ^ 2) ≤ 3 := by
    rw [div_le_iff₀ hp0]
    linarith
  have h5 : 4 * |⟪w, a⟫| * |⟪w, b⟫| / (1 - ‖w‖ ^ 2) ^ 2 ≤ 3 := by
    rw [div_le_iff₀ (pow_pos hp0 2)]
    have := mul_le_mul hwa hwb (abs_nonneg _) (by norm_num)
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hp 2
    nlinarith
  linarith

/-- The observation cost of one block mean `m` against the block spin `V`. -/
noncomputable def cost (V m : H) : ℝ := 1 - ⟪V, m⟫ * ‖m‖⁻¹

theorem cost_eq (V m : H) : cost V m = 1 - ⟪V, m⟫ * ‖m‖⁻¹ := (rfl)

theorem contDiffAt_cost (V : H) {m : H} (hm : m ≠ 0) {n : ℕ∞} :
    ContDiffAt ℝ n (cost V) m :=
  contDiffAt_const.sub ((contDiffAt_const.inner ℝ contDiffAt_id).mul
    ((contDiffAt_id.norm ℝ hm).inv (norm_ne_zero_iff.mpr hm)))

private theorem hasFDerivAt_norm_inv {m : H} (hm : m ≠ 0) :
    HasFDerivAt (fun v : H => ‖v‖⁻¹) ((-(‖m‖ ^ 3)⁻¹) • innerSL ℝ m) m := by
  have h0 : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have hn : HasFDerivAt (fun v : H => ‖v‖) (‖m‖⁻¹ • innerSL ℝ m) m := by
    have h := ((hasStrictFDerivAt_norm_sq m).hasFDerivAt).sqrt (pow_ne_zero 2 h0)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    field_simp
  have h := (hasDerivAt_inv h0).comp_hasFDerivAt m hn
  refine h.congr_fderiv ?_
  rw [smul_smul]
  congr 1
  field_simp

theorem fderiv_cost (V : H) {m : H} (hm : m ≠ 0) (a : H) :
    fderiv ℝ (cost V) m a = -(⟪V, a⟫ * ‖m‖⁻¹) + ⟪V, m⟫ * ⟪m, a⟫ * (‖m‖ ^ 3)⁻¹ := by
  have h := (((innerSL ℝ V).hasFDerivAt (x := m)).mul (hasFDerivAt_norm_inv hm)).const_sub 1
  change HasFDerivAt (cost V) _ m at h
  rw [h.fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

theorem hess_cost (V : H) {m : H} (hm : m ≠ 0) (a b : H) :
    hess (cost V) m a b =
      (‖m‖ ^ 3)⁻¹ * (⟪m, a⟫ * ⟪V, b⟫ + ⟪V, a⟫ * ⟪m, b⟫ + ⟪V, m⟫ * ⟪a, b⟫) -
        3 * (‖m‖ ^ 5)⁻¹ * ⟪V, m⟫ * ⟪m, a⟫ * ⟪m, b⟫ := by
  have h0 : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  have h : (fun v => fderiv ℝ (cost V) v b) =ᶠ[𝓝 m]
      fun v => -(⟪V, b⟫ * ‖v‖⁻¹) + ⟪V, v⟫ * ⟪v, b⟫ * (‖v‖⁻¹) ^ 3 := by
    filter_upwards [isOpen_ne.mem_nhds hm] with v hv
    rw [fderiv_cost V hv, inv_pow]
  have h1 := ((hasFDerivAt_norm_inv hm).const_mul ⟪V, b⟫).neg
  have h2 := (((innerSL ℝ V).hasFDerivAt (x := m)).mul (hasFDerivAt_inner b m)).mul
    ((hasFDerivAt_norm_inv hm).pow 3)
  have hd := h1.add h2
  rw [hess_eq_fderiv (contDiffAt_cost V hm (n := 2)), h.fderiv_eq]
  change fderiv ℝ ((-fun v : H => ⟪V, b⟫ * ‖v‖⁻¹) +
    (⇑(innerSL ℝ V) * fun v : H => ⟪v, b⟫) * fun v : H => ‖v‖⁻¹ ^ 3) m a = _
  rw [show (fderiv ℝ ((-fun v : H => ⟪V, b⟫ * ‖v‖⁻¹) +
    (⇑(innerSL ℝ V) * fun v : H => ⟪v, b⟫) * fun v : H => ‖v‖⁻¹ ^ 3) m) = _ from hd.fderiv]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, Pi.mul_apply, innerSL_apply_apply,
    nsmul_eq_mul, Nat.cast_ofNat, real_inner_comm a b]
  simp only [Nat.add_one_sub_one, inv_pow]
  field_simp
  ring

private theorem near_data {V m : H} {δ : ℝ} (hV : ‖V‖ = 1) (hδ : δ ≤ 1 / 10)
    (hm : ‖m - V‖ ≤ δ) :
    ∃ (μ : H) (r : ℝ), ‖μ‖ = 1 ∧ m = r • μ ∧ ‖m‖ = r ∧ |r - 1| ≤ δ ∧ ‖μ - V‖ ≤ 2 * δ ∧
      0 ≤ 1 - ⟪V, μ⟫ ∧ 1 - ⟪V, μ⟫ ≤ 2 * δ ^ 2 := by
  have hr : |‖m‖ - 1| ≤ δ := by
    rw [← hV]
    exact (abs_norm_sub_norm_le m V).trans hm
  have hr' := abs_le.mp hr
  have hrp : 0 < ‖m‖ := by linarith [hr'.1]
  set μ := ‖m‖⁻¹ • m with hμ
  have hμ1 : ‖μ‖ = 1 := by rw [hμ, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hrp.ne']
  have hmμ : m = ‖m‖ • μ := by rw [hμ, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul]
  have h1 : ‖μ - m‖ ≤ δ := by
    have he : μ - m = (1 - ‖m‖) • μ := by
      rw [sub_smul, one_smul, ← hmμ]
    rw [he, norm_smul, hμ1, mul_one, Real.norm_eq_abs, abs_sub_comm]
    exact hr
  have h2 : ‖μ - V‖ ≤ 2 * δ := by
    have := norm_sub_le_norm_sub_add_norm_sub μ m V
    linarith
  have h3 := norm_sub_sq_real V μ
  rw [hV, hμ1, norm_sub_rev] at h3
  have h4 : ‖μ - V‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h5 := sq_nonneg ‖μ - V‖
  exact ⟨μ, ‖m‖, hμ1, hmμ, rfl, hr, h2, by linarith, by linarith⟩

/-- The Hessian of the block cost near the block spin. -/
theorem abs_hess_cost_sub_le {V m : H} {δ : ℝ} (hV : ‖V‖ = 1) (hδ : δ ≤ 1 / 10)
    (hm : ‖m - V‖ ≤ δ) {a b : H} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    |hess (cost V) m a b - (⟪a, b⟫ - ⟪V, a⟫ * ⟪V, b⟫)| ≤ 30 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hm
  obtain ⟨μ, r, hμ, hmμ, hmr, hr, hμV, hc0, hc⟩ := near_data hV hδ hm
  have hr' := abs_le.mp hr
  have hr0 : 0 < r := by linarith [hr'.1]
  have hm0 : m ≠ 0 := norm_pos_iff.mp (hmr ▸ hr0)
  set α := ⟪V, a⟫ with hα
  set β := ⟪V, b⟫ with hβ
  set ε := ⟪μ - V, a⟫ with hε
  set η := ⟪μ - V, b⟫ with hη
  set c := ⟪V, μ⟫ with hcdef
  have hμa : ⟪μ, a⟫ = α + ε := by rw [hα, hε, inner_sub_left]; ring
  have hμb : ⟪μ, b⟫ = β + η := by rw [hβ, hη, inner_sub_left]; ring
  have key : hess (cost V) m a b =
      (r ^ 2)⁻¹ * ((α + ε) * β + α * (β + η) + c * ⟪a, b⟫ -
        3 * c * (α + ε) * (β + η)) := by
    rw [hess_cost V hm0, hmr, hmμ]
    simp only [real_inner_smul_left, real_inner_smul_right, ← hα, ← hβ, ← hcdef, hμa, hμb]
    field_simp
  have hα1 : |α| ≤ 1 := inner_le_one hV.le ha
  have hβ1 : |β| ≤ 1 := inner_le_one hV.le hb
  have hab : |⟪a, b⟫| ≤ 1 := inner_le_one ha hb
  have hε1 : |ε| ≤ 2 * δ := (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ha).trans hμV)
  have hη1 : |η| ≤ 2 * δ := (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hμV)
  have hδ2 : δ ^ 2 ≤ δ / 10 := by nlinarith
  set Y := ⟪a, b⟫ - α * β with hY
  set X := (α + ε) * β + α * (β + η) + c * ⟪a, b⟫ - 3 * c * (α + ε) * (β + η) with hX
  have hc1 : |1 - c| ≤ 2 * δ ^ 2 := by rw [abs_of_nonneg hc0]; exact hc
  have hcm : |1 - 3 * c| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hc3 : |3 * c| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith
  have hXY : |X - Y| ≤ 10 * δ := by
    have he : X - Y = 3 * (α * β) * (1 - c) + ε * β * (1 - 3 * c) + α * η * (1 - 3 * c) +
        -(3 * c * (ε * η)) + -((1 - c) * ⟪a, b⟫) := by
      rw [hX, hY]
      ring
    have t1 : |3 * (α * β) * (1 - c)| ≤ 3 * (1 * 1) * (2 * δ ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, Nat.abs_ofNat]
      gcongr
    have t2 : |ε * β * (1 - 3 * c)| ≤ 2 * δ * 1 * 2 := by
      rw [abs_mul, abs_mul]
      gcongr
    have t3 : |α * η * (1 - 3 * c)| ≤ 1 * (2 * δ) * 2 := by
      rw [abs_mul, abs_mul]
      gcongr
    have t4 : |-(3 * c * (ε * η))| ≤ 3 * (2 * δ * (2 * δ)) := by
      rw [abs_neg, abs_mul, abs_mul ε]
      gcongr
    have t5 : |-((1 - c) * ⟪a, b⟫)| ≤ 2 * δ ^ 2 * 1 := by
      rw [abs_neg, abs_mul]
      gcongr
    rw [he]
    have s1 := abs_add_le (3 * (α * β) * (1 - c)) (ε * β * (1 - 3 * c))
    have s2 := abs_add_le (3 * (α * β) * (1 - c) + ε * β * (1 - 3 * c)) (α * η * (1 - 3 * c))
    have s3 := abs_add_le (3 * (α * β) * (1 - c) + ε * β * (1 - 3 * c) + α * η * (1 - 3 * c))
      (-(3 * c * (ε * η)))
    have s4 := abs_add_le (3 * (α * β) * (1 - c) + ε * β * (1 - 3 * c) + α * η * (1 - 3 * c) +
      -(3 * c * (ε * η))) (-((1 - c) * ⟪a, b⟫))
    linarith
  have hY2 : |Y| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [(mul_le_mul hα1 hβ1 (abs_nonneg _) zero_le_one).trans_eq (one_mul (1 : ℝ))]
  have hr2 : (81 / 100 : ℝ) ≤ r ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) (by linarith [hr'.1] : 9 / 10 ≤ r) 2
    norm_num at this ⊢
    exact this
  have hr20 : (0 : ℝ) < r ^ 2 := pow_pos hr0 2
  have hi : (r ^ 2)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) hr2)
  have hi1 : |(r ^ 2)⁻¹ - 1| ≤ 4 * δ := by
    have he : (r ^ 2)⁻¹ - 1 = (1 - r) * (1 + r) / r ^ 2 := by
      field_simp
      ring
    rw [he, abs_div, abs_of_pos hr20, div_le_iff₀ hr20, abs_mul, abs_sub_comm,
      abs_of_nonneg (by linarith : 0 ≤ 1 + r)]
    calc |r - 1| * (1 + r) ≤ δ * (21 / 10) :=
          mul_le_mul hr (by linarith [hr'.2]) (by linarith) hδ0
      _ ≤ 4 * δ * (81 / 100) := by linarith
      _ ≤ 4 * δ * r ^ 2 := mul_le_mul_of_nonneg_left hr2 (by linarith)
  have he : hess (cost V) m a b - Y = (r ^ 2)⁻¹ * (X - Y) + ((r ^ 2)⁻¹ - 1) * Y := by
    rw [key]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hr20)]
  have u1 := mul_le_mul hi hXY (abs_nonneg _) (by norm_num)
  have u2 := mul_le_mul hi1 hY2 (abs_nonneg _) (by linarith)
  linarith

private theorem fderiv_cost_near {V m : H} {δ : ℝ} (hV : ‖V‖ = 1) (hδ : δ ≤ 1 / 10)
    (hm : ‖m - V‖ ≤ δ) {a : H} (ha : ‖a‖ ≤ 1) :
    ∃ r ε α c : ℝ, 0 < r ∧ |r - 1| ≤ δ ∧ |ε| ≤ 2 * δ ∧ |α| ≤ 1 ∧ 0 ≤ 1 - c ∧
      1 - c ≤ 2 * δ ^ 2 ∧ ‖m‖ = r ∧ fderiv ℝ (cost V) m a = r⁻¹ * (ε - (1 - c) * α) ∧
      ⟪m - V, a⟫ = ε + (r - 1) * α := by
  obtain ⟨μ, r, hμ, hmμ, hmr, hr, hμV, hc0, hc⟩ := near_data hV hδ hm
  have hr' := abs_le.mp hr
  have hr0 : 0 < r := by linarith [hr'.1]
  have hm0 : m ≠ 0 := norm_pos_iff.mp (hmr ▸ hr0)
  have hε : ⟪μ - V, a⟫ = ⟪μ, a⟫ - ⟪V, a⟫ := inner_sub_left _ _ _
  refine ⟨r, ⟪μ - V, a⟫, ⟪μ, a⟫, ⟪V, μ⟫, hr0, hr, ?_, inner_le_one hμ.le ha, hc0, hc,
    hmr, ?_, ?_⟩
  · exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ha).trans hμV)
  · rw [fderiv_cost V hm0, hmr, hmμ, hε]
    simp only [real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  · rw [hε, hmμ, inner_sub_left, real_inner_smul_left]
    ring

theorem abs_fderiv_cost_le {V m : H} {δ : ℝ} (hV : ‖V‖ = 1) (hδ : δ ≤ 1 / 10)
    (hm : ‖m - V‖ ≤ δ) {a : H} (ha : ‖a‖ ≤ 1) : |fderiv ℝ (cost V) m a| ≤ 6 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hm
  obtain ⟨r, ε, α, c, hr0, hr, hε, hα, hc0, hc, _, hf, _⟩ := fderiv_cost_near hV hδ hm ha
  have hr' := abs_le.mp hr
  have hi : r⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith [hr'.1])
  have hδ2 : δ ^ 2 ≤ δ / 10 := by nlinarith
  have h1 : |(1 - c) * α| ≤ 2 * δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_right hc0 hα).trans hc
  have h2 : |ε - (1 - c) * α| ≤ 3 * δ := (abs_sub _ _).trans (by linarith)
  rw [hf, abs_mul, abs_of_pos (inv_pos.mpr hr0)]
  have := mul_le_mul hi h2 (abs_nonneg _) (by norm_num)
  linarith

/-- The gradient of the block cost is `m - V` up to the square of the distance. -/
theorem abs_fderiv_cost_sub_le {V m : H} {δ : ℝ} (hV : ‖V‖ = 1) (hδ : δ ≤ 1 / 10)
    (hm : ‖m - V‖ ≤ δ) (hm1 : |‖m‖ - 1| ≤ δ ^ 2) {a : H} (ha : ‖a‖ ≤ 1) :
    |fderiv ℝ (cost V) m a - ⟪m - V, a⟫| ≤ 8 * δ ^ 2 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hm
  obtain ⟨r, ε, α, c, hr0, hr, hε, hα, hc0, hc, hmr, hf, hg⟩ := fderiv_cost_near hV hδ hm ha
  rw [hmr] at hm1
  have hr' := abs_le.mp hr
  have hi : r⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith [hr'.1])
  have hi1 : |r⁻¹ - 1| ≤ 2 * δ ^ 2 := by
    have he : r⁻¹ - 1 = (1 - r) * r⁻¹ := by field_simp
    rw [he, abs_mul, abs_sub_comm, abs_of_pos (inv_pos.mpr hr0)]
    have := mul_le_mul hm1 hi (inv_pos.mpr hr0).le (sq_nonneg _)
    linarith
  have he : fderiv ℝ (cost V) m a - ⟪m - V, a⟫ =
      (r⁻¹ - 1) * ε - r⁻¹ * ((1 - c) * α) - (r - 1) * α := by
    rw [hf, hg]
    ring
  have t1 : |(r⁻¹ - 1) * ε| ≤ 2 * δ ^ 2 := by
    rw [abs_mul]
    have := mul_le_mul hi1 (hε.trans (by linarith : 2 * δ ≤ 1)) (abs_nonneg _)
      (by positivity)
    linarith
  have t2 : |r⁻¹ * ((1 - c) * α)| ≤ 2 * (2 * δ ^ 2) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr0), abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul hi ((mul_le_of_le_one_right hc0 hα).trans hc)
      (mul_nonneg hc0 (abs_nonneg _)) (by norm_num)
  have t3 : |(r - 1) * α| ≤ δ ^ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hα).trans hm1
  rw [he]
  have s1 := abs_sub ((r⁻¹ - 1) * ε - r⁻¹ * ((1 - c) * α)) ((r - 1) * α)
  have s2 := abs_sub ((r⁻¹ - 1) * ε) (r⁻¹ * ((1 - c) * α))
  have := sq_nonneg δ
  linarith

end SigmaModel.CentreDiskExtension
