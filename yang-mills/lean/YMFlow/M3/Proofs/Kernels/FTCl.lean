module

public import YMFlow.M3.Proofs.Kernels.FTEin

/-!
# l.kernels, helper: the explicit transforms in the classes at infinity

`4π²(1 - e^{-|x|²/4})/|x|² - 4π²/|x|²` is in every class; `π²(-Ein(|x|²/4) + 1 - (1 - e^{-|x|²/4})/(|x|²/4))`
equals `-π² log|x|² + const` plus a member of `S^{-2,0}`.
-/

@[expose] public section

noncomputable section

open Set Real

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

section Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function with a derivative in `S^{s-1,m}` on `{|x| > 1/8}` and the bound of order `0` is in `S^{s,m}`. -/
lemma IsCl.of_hasFDerivAt {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} {f' : (Dir → ℝ) → (Dir → ℝ) →L[ℝ] F}
    (hd : ∀ x ∈ Uo, HasFDerivAt f (f' x) x) (h0 : ∃ C, ∀ x, 1 / 4 ≤ ‖x‖ → ‖f x‖ ≤ C * wt s m x)
    (hf' : IsCl (s - 1) m f') : IsCl s m f := by
  have hc : ContDiffOn ℝ ∞ f Uo := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen isOpen_Uo]
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      hf'.1.congr fun x hx => (hd x hx).fderiv⟩
  refine IsCl.of_fderiv hc h0 (hf'.congr fun x hx => ?_)
  rw [fderivWithin_of_isOpen isOpen_Uo hx, (hd x hx).fderiv]

lemma IsCl.bound0 {s : ℝ} {m : ℕ} {f : (Dir → ℝ) → F} (hf : IsCl s m f) :
    ∃ C, ∀ x, 1 / 4 ≤ ‖x‖ → ‖f x‖ ≤ C * wt s m x := by
  obtain ⟨C, hC⟩ := hf.2 0
  exact ⟨C, fun x hx => by simpa using hC x hx⟩

end Space

lemma isCl_gau_inv_esq (s : ℝ) : IsCl s 0 fun x => gau x * (esq x)⁻¹ := by
  have := (isCl_gau (s + 2)).mul isCl_inv_esq
  rwa [show s + 2 + -2 = s by ring] at this

/-- The constant of `Ein b = log b + c₀ + J b`. -/
def cEin : ℝ := Ein 1 - Jt 1

lemma hasDerivAt_Jt {b : ℝ} (hb : 0 < b) : HasDerivAt Jt (-(Real.exp (-b) / b)) b := by
  have h := ((hasDerivAt_Ein_sub_log hb).sub_const cEin)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hb] with v hv
  have := Ein_eq (show 0 < v from hv)
  simp only [cEin] at this ⊢
  linarith

lemma differentiable_esq : Differentiable ℝ fun x : Dir → ℝ => esq x := by
  unfold esq; fun_prop

lemma gau_eq (x : Dir → ℝ) : gau x = Real.exp (-(4⁻¹ * esq x)) := by
  rw [gau, div_eq_inv_mul]

/-- `J(|x|²/4)` is in every class. -/
lemma isCl_Jt (s : ℝ) : IsCl s 0 fun x => Jt (esq x / 4) := by
  simp_rw [div_eq_inv_mul]
  have hd : ∀ x ∈ Uo, HasFDerivAt (fun x => Jt (4⁻¹ * esq x))
      ((-(gau x * (esq x)⁻¹)) • fderivWithin ℝ (fun x => esq x) Uo x) x := by
    intro x hx
    have he := esq_pos_of_Uo hx
    have h := (hasDerivAt_Jt (show 0 < 4⁻¹ * esq x by positivity)).comp_hasFDerivAt x
      ((differentiable_esq x).hasFDerivAt.const_mul 4⁻¹)
    refine h.congr_fderiv ?_
    rw [fderivWithin_of_isOpen isOpen_Uo hx, smul_smul, gau_eq]
    congr 1
    field_simp
  have hf' : IsCl (s - 1) 0 fun x => (-(gau x * (esq x)⁻¹)) • fderivWithin ℝ (fun x => esq x) Uo x := by
    have := (isCl_gau_inv_esq (s - 2)).neg.smul isCl_esq.fderiv
    rwa [show s - 2 + (2 - 1) = s - 1 by ring] at this
  refine IsCl.of_hasFDerivAt hd ?_ hf'
  obtain ⟨C, hC⟩ := (isCl_gau_inv_esq s).bound0
  refine ⟨4 * C, fun x hx => ?_⟩
  have he := esq_pos_of_Uo (mem_Uo hx)
  have hb : 0 < 4⁻¹ * esq x := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Jt_nonneg _ hb)]
  have h1 := Jt_le hb
  have h2 := hC x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.2 he.le) : 0 ≤ gau x * (esq x)⁻¹)] at h2
  calc Jt (4⁻¹ * esq x) ≤ Real.exp (-(4⁻¹ * esq x)) / (4⁻¹ * esq x) := h1
    _ = 4 * (gau x * (esq x)⁻¹) := by rw [gau_eq]; field_simp
    _ ≤ 4 * (C * wt s 0 x) := by linarith
    _ = 4 * C * wt s 0 x := by ring

/-- `∫ e^{-|k|²}|k|^{-2}e^{ik·x} dk`. -/
def gam1 (x : Dir → ℝ) : ℝ := 4 * π ^ 2 * (1 - gau x) / esq x

/-- `∫ e^{-|k|²}|k|^{-4}(e^{ik·x} - 1) dk`. -/
def gam2 (x : Dir → ℝ) : ℝ := π ^ 2 * (-Ein (esq x / 4) + 1 - (1 - gau x) / (esq x / 4))

lemma isCl_gam1 (s : ℝ) : IsCl s 0 fun x => gam1 x - 4 * π ^ 2 * (esq x)⁻¹ := by
  refine ((isCl_gau_inv_esq s).const_smul (-(4 * π ^ 2))).congr fun x hx => ?_
  have he := esq_pos_of_Uo hx
  simp only [gam1, smul_eq_mul]
  field_simp
  ring

/-- `gam2 = -π² log|x|² + π²(1 + log 4 - c₀) + S^{-2,0}`. -/
lemma isCl_gam2 : IsCl (-2) 0 fun x => gam2 x + π ^ 2 * Real.log (esq x) - π ^ 2 * (1 + Real.log 4 - cEin) := by
  have h := (((isCl_Jt (-2)).neg.sub (isCl_inv_esq.const_smul 4)).add
    ((isCl_gau_inv_esq (-2)).const_smul 4)).const_smul (π ^ 2)
  refine h.congr fun x hx => ?_
  have he := esq_pos_of_Uo hx
  have hb : 0 < esq x / 4 := by positivity
  have h1 := Ein_eq hb
  rw [Real.log_div he.ne' (by norm_num)] at h1
  simp only [gam2, smul_eq_mul, cEin] at h1 ⊢
  rw [h1]
  field_simp
  ring

/-- **The transform of `e^{-|k|²}|k|^{-2}`.** -/
theorem ft_s1 {x : Dir → ℝ} (hx : x ≠ 0) :
    ∫ k, ((Real.exp (-esq k) * (esq k)⁻¹ : ℝ) : ℂ) * ek x k = (gam1 x : ℂ) := by
  rw [schw1_ft hx, gam1, gau]

/-- **The transform of `e^{-|k|²}|k|^{-4}`** (with the subtraction at `k = 0`). -/
theorem ft_s2 {x : Dir → ℝ} (hx : x ≠ 0) :
    ∫ k, ((Real.exp (-esq k) * ((esq k) ^ 2)⁻¹ : ℝ) : ℂ) * (ek x k - 1) = (gam2 x : ℂ) := by
  rw [schw2_fubini, schw2_s_integral (Lib.Misc.esq_pos hx), gam2, gau]

end YMFlow.M3.Proofs.Kernels
