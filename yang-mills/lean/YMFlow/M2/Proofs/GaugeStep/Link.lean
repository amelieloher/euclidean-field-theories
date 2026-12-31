module

public import YMFlow.M2.Proofs.GaugeStep.Log
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart07
import YMFlow.Lib.Taylor.Taylor09

/-!
# The link map `F(a,b,c) = log(e^{-a} e^b e^c)` (l.gauge, helper)

On `‖z‖ < c₁/3` (max norm on `𝔰𝔲³`) the product has `|·| < c₁`, so `exp F(z) = e^{-a}e^be^c` and `F` is `C^∞`
there (`F = π ∘ logMat ∘ prod`). `F(0,b,0) = b`, `F(0) = 0`, `DF(0)(a,b,c) = -a+b+c`. On the closed ball of
radius `c₁/6` the derivatives of order `≤ 3` are bounded by one constant `M`, whence
`‖DF(z) - DF(0)‖ ≤ M‖z‖` and `‖F(z) - DF(0)z‖ ≤ M‖z‖²`.
-/

public section

noncomputable section

open Matrix Filter Topology NormedSpace Set Metric
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.GaugeStep

variable {N : ℕ}

/-- Triples of elements of the Lie algebra. -/
abbrev E3 (N : ℕ) := Lie N × Lie N × Lie N

/-- The product `e^{-a} e^b e^c`. -/
@[expose] def prd (z : E3 N) : SU N := expSU (-z.1) * expSU z.2.1 * expSU z.2.2

/-- `F(a,b,c) = log(e^{-a} e^b e^c)`. -/
@[expose] def lnk (z : E3 N) : Lie N := logSU (prd z)

theorem norm_fst_le' (z : E3 N) : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
theorem norm_snd_fst_le (z : E3 N) : ‖z.2.1‖ ≤ ‖z‖ := (norm_fst_le z.2).trans (norm_snd_le z)
theorem norm_snd_snd_le (z : E3 N) : ‖z.2.2‖ ≤ ‖z‖ := (norm_snd_le z.2).trans (norm_snd_le z)

theorem absSU_prd_le {c₁ : ℝ} (h : SUF N c₁) (z : E3 N) : absSU (prd z) ≤ 3 * ‖z‖ := by
  have h1 := h.mul (expSU (-z.1) * expSU z.2.1) (expSU z.2.2)
  have h2 := h.mul (expSU (-z.1)) (expSU z.2.1)
  have h3 := h.exp (-z.1)
  have h4 := h.exp z.2.1
  have h5 := h.exp z.2.2
  rw [norm_neg] at h3
  have n1 := norm_fst_le' z
  have n2 := norm_snd_fst_le z
  have n3 := norm_snd_snd_le z
  unfold prd
  linarith

theorem lnk_exp {c₁ : ℝ} (h : SUF N c₁) {z : E3 N} (hz : ‖z‖ < c₁ / 3) : expSU (lnk z) = prd z :=
  (h.log.2.2.1 _ (by linarith [absSU_prd_le h z])).2.1

theorem lnk_mid {c₁ : ℝ} (h : SUF N c₁) {b : Lie N} (hb : ‖b‖ < c₁) : lnk ((0 : Lie N), b, (0 : Lie N)) = b := by
  unfold lnk prd
  simp only [neg_zero, Lib.SUChart.expSU_zero', one_mul, mul_one]
  exact h.log.2.2.2.1 b hb

theorem lnk_zero : lnk (0 : E3 N) = 0 := by
  unfold lnk prd
  simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, Lib.SUChart.expSU_zero', one_mul]
  exact Lib.SUChart.logSU_one

set_option backward.isDefEq.respectTransparency false in
theorem contDiff_prd_mat : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun z : E3 N => ((prd z : SU N) : Matrix (Fin N) (Fin N) ℂ)) := by
  have e : (fun z : E3 N => ((prd z : SU N) : Matrix (Fin N) (Fin N) ℂ)) = fun z =>
      ((expSU (-z.1) : SU N) : Matrix (Fin N) (Fin N) ℂ) * ((expSU z.2.1 : SU N) : Matrix (Fin N) (Fin N) ℂ) *
        ((expSU z.2.2 : SU N) : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [e]
  exact ((Lib.SUChart.contDiff_expSU_mat contDiff_fst.neg).mul (Lib.SUChart.contDiff_expSU_mat contDiff_snd.fst)).mul
    (Lib.SUChart.contDiff_expSU_mat contDiff_snd.snd)

set_option backward.isDefEq.respectTransparency false in
/-- `F` is `C^∞` at every point of the ball of radius `c₁/3`. -/
theorem lnk_contDiffAt {c₁ : ℝ} (h : SUF N c₁) {z : E3 N} (hz : ‖z‖ < c₁ / 3) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) lnk z := by
  obtain ⟨logMat, -, -, hL3⟩ := h.log.2.2.2.2
  obtain ⟨π, hπ⟩ := Lib.Misc.exists_proj_Lowest N
  have hev : ∀ᶠ w in 𝓝 z, ‖w‖ < c₁ / 3 := continuous_norm.continuousAt.eventually (gt_mem_nhds hz)
  have heq : (fun w => π (logMat ((prd w : SU N) : Matrix (Fin N) (Fin N) ℂ))) =ᶠ[𝓝 z] lnk := by
    filter_upwards [hev] with w hw
    have ha : absSU (prd w) < c₁ := by linarith [absSU_prd_le h w]
    rw [(hL3 _ ha).2.1]
    exact hπ _
  have ha : absSU (prd z) < c₁ := by linarith [absSU_prd_le h z]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
  exact π.contDiff.contDiffAt.comp z (((hL3 _ ha).2.2).comp z contDiff_prd_mat.contDiffAt)

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_prd_mat (v : E3 N) :
    HasDerivAt (fun s : ℝ => ((prd (s • v) : SU N) : Matrix (Fin N) (Fin N) ℂ))
      ((-v.1 + v.2.1 + v.2.2).mat) 0 := by
  have e : (fun s : ℝ => ((prd (s • v) : SU N) : Matrix (Fin N) (Fin N) ℂ)) = fun s =>
      exp (s • (-v.1).mat) * exp (s • v.2.1.mat) * exp (s • v.2.2.mat) := by
    funext s
    show exp (-(s • v.1)).mat * exp (s • v.2.1).mat * exp (s • v.2.2).mat = _
    rw [← smul_neg]
    rfl
  rw [e]
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-v.1).mat (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) v.2.1.mat (0 : ℝ)
  have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) v.2.2.mat (0 : ℝ)
  refine ((h1.mul h2).mul h3).congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `DF(0)(a,b,c) = -a + b + c`. -/
theorem fderiv_lnk_zero {c₁ : ℝ} (h : SUF N c₁) (v : E3 N) :
    fderiv ℝ lnk 0 v = -v.1 + v.2.1 + v.2.2 := by
  have hc1 : 0 < c₁ := h.log.1
  have h0 : ‖(0 : E3 N)‖ < c₁ / 3 := by rw [norm_zero]; positivity
  have hd : DifferentiableAt ℝ lnk 0 := (lnk_contDiffAt h h0).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h1 : HasDerivAt (fun s : ℝ => lnk (s • v)) (fderiv ℝ lnk 0 v) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  obtain ⟨logMat, hL1, -, hL3⟩ := h.log.2.2.2.2
  obtain ⟨π, hπ⟩ := Lib.Misc.exists_proj_Lowest N
  have h1abs : absSU (1 : SU N) < c₁ := by rw [Lib.SUChart.absSU_one' h.pos]; exact hc1
  have hL1' : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) logMat 1 := by
    have := (hL3 1 h1abs).2.2
    simpa using this
  have hcont : Continuous fun s : ℝ => ‖s • v‖ := (continuous_id.smul continuous_const).norm
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ‖s • v‖ < c₁ / 3 :=
    hcont.continuousAt.eventually (gt_mem_nhds (by simpa using h0))
  have heq : (fun s : ℝ => π (logMat ((prd (s • v) : SU N) : Matrix (Fin N) (Fin N) ℂ))) =ᶠ[𝓝 0]
      fun s => lnk (s • v) := by
    filter_upwards [hev] with s hs
    have ha : absSU (prd (s • v)) < c₁ := by linarith [absSU_prd_le h (s • v)]
    rw [(hL3 _ ha).2.1]
    exact hπ _
  have hg0 : ((prd ((0 : ℝ) • v) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
    rw [zero_smul]
    show ((prd (0 : E3 N) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1
    simp only [prd, Prod.fst_zero, Prod.snd_zero, neg_zero, Lib.SUChart.expSU_zero', one_mul]
    rfl
  have hΛ : HasFDerivAt logMat (fderiv ℝ logMat 1)
      ((prd ((0 : ℝ) • v) : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hg0]
    exact (hL1'.differentiableAt (by simp)).hasFDerivAt
  have h2 := hΛ.comp_hasDerivAt (0 : ℝ) (hasDerivAt_prd_mat v)
  have h3 := π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  have h4 : HasDerivAt (fun s : ℝ => lnk (s • v)) (-v.1 + v.2.1 + v.2.2) 0 := by
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq heq.symm
    show π (fderiv ℝ logMat 1 (-v.1 + v.2.1 + v.2.2).mat) = _
    rw [Lib.Taylor.fderiv_log_one hL1' hL1]
    exact hπ _
  exact h1.unique h4

/-! ## Uniform bounds on the closed ball of radius `c₁/6` -/

/-- A bound `M` for the derivatives of order `≤ 3` of `F` on the closed ball of radius `c₁/6`. -/
theorem lnk_bound {c₁ : ℝ} (h : SUF N c₁) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 → ‖iteratedFDeriv ℝ k lnk z‖ ≤ M := by
  have hc1 : 0 < c₁ := h.log.1
  have hk : ∀ k : ℕ, ∃ C : ℝ, ∀ z ∈ closedBall (0 : E3 N) (c₁ / 6), ‖iteratedFDeriv ℝ k lnk z‖ ≤ C := by
    intro k
    refine (isCompact_closedBall (0 : E3 N) (c₁ / 6)).exists_bound_of_continuousOn ?_
    intro z hz
    have hz' : ‖z‖ < c₁ / 3 := by
      have := mem_closedBall_zero_iff.1 hz
      linarith
    have := (lnk_contDiffAt h hz').iteratedFDeriv_right (m := 0) (i := k)
      (by rw [zero_add]; exact_mod_cast le_top)
    exact this.continuousAt.continuousWithinAt
  choose C hC using hk
  refine ⟨∑ k ∈ Finset.range 4, |C k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z hz k hk3 => ?_⟩
  have hmem : z ∈ closedBall (0 : E3 N) (c₁ / 6) := mem_closedBall_zero_iff.2 hz
  refine (hC k z hmem).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

/-! ## Mean value bounds (generic, to avoid instances of nested operator spaces on `𝔰𝔲(N)`) -/

section Generic

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `‖Df(z) - Df(0)‖ ≤ M‖z‖` when `‖D²f‖ ≤ M` on the closed ball of radius `r`, `f` being `C²` there. -/
theorem fderiv_sub_le_gen {f : E → F} {r M : ℝ} (hf : ∀ z : E, ‖z‖ ≤ r → ContDiffAt ℝ 2 f z)
    (hM : ∀ z : E, ‖z‖ ≤ r → ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) {z : E} (hz : ‖z‖ ≤ r) :
    ‖fderiv ℝ f z - fderiv ℝ f 0‖ ≤ M * ‖z‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hz
  have hd : ∀ w ∈ closedBall (0 : E) r, DifferentiableAt ℝ (fderiv ℝ f) w := fun w hw =>
    ((hf w (mem_closedBall_zero_iff.1 hw)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hb : ∀ w ∈ closedBall (0 : E) r, ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ M := by
    intro w hw
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hM w (mem_closedBall_zero_iff.1 hw)
  have := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le hd hb
    (mem_closedBall_self hr) (mem_closedBall_zero_iff.2 hz)
  simpa using this

/-- `‖f(z) - f(0) - Df(0)z‖ ≤ M‖z‖²` under the same hypotheses. -/
theorem taylor_le_gen {f : E → F} {r M : ℝ} (hf : ∀ z : E, ‖z‖ ≤ r → ContDiffAt ℝ 2 f z)
    (hM : ∀ z : E, ‖z‖ ≤ r → ‖iteratedFDeriv ℝ 2 f z‖ ≤ M) {z : E} (hz : ‖z‖ ≤ r) :
    ‖f z - f 0 - fderiv ℝ f 0 z‖ ≤ M * ‖z‖ ^ 2 := by
  set g : E → F := fun w => f w - fderiv ℝ f 0 w
  have hgd : ∀ w : E, ‖w‖ ≤ r → HasFDerivAt g (fderiv ℝ f w - fderiv ℝ f 0) w := by
    intro w hw
    have h1 := ((hf w hw).differentiableAt (by norm_num)).hasFDerivAt
    exact h1.sub (fderiv ℝ f 0).hasFDerivAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
  have hb : ∀ w ∈ closedBall (0 : E) ‖z‖, ‖fderiv ℝ g w‖ ≤ M * ‖z‖ := by
    intro w hw
    have hw1 : ‖w‖ ≤ ‖z‖ := mem_closedBall_zero_iff.1 hw
    rw [(hgd w (hw1.trans hz)).fderiv]
    exact (fderiv_sub_le_gen hf hM (hw1.trans hz)).trans (mul_le_mul_of_nonneg_left hw1 hM0)
  have := (convex_closedBall (0 : E) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (hgd w ((mem_closedBall_zero_iff.1 hw).trans hz)).differentiableAt) hb
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
  have hg0 : g 0 = f 0 := by simp [g]
  rw [hg0, sub_zero] at this
  calc ‖f z - f 0 - fderiv ℝ f 0 z‖ = ‖g z - f 0‖ := by simp only [g]; abel_nf
    _ ≤ M * ‖z‖ * ‖z‖ := this
    _ = M * ‖z‖ ^ 2 := by ring

end Generic

theorem lnk_contDiffAt_small {c₁ : ℝ} (h : SUF N c₁) {z : E3 N} (hz : ‖z‖ ≤ c₁ / 6) :
    ContDiffAt ℝ 2 lnk z := by
  have hc1 : 0 < c₁ := h.log.1
  exact (lnk_contDiffAt h (by linarith)).of_le (WithTop.coe_le_coe.2 le_top)

/-- `‖DF(z) - DF(0)‖ ≤ M‖z‖`. -/
theorem fderiv_lnk_sub_le {c₁ M : ℝ} (h : SUF N c₁) (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 →
    ‖iteratedFDeriv ℝ k lnk z‖ ≤ M) {z : E3 N} (hz : ‖z‖ ≤ c₁ / 6) :
    ‖fderiv ℝ lnk z - fderiv ℝ lnk 0‖ ≤ M * ‖z‖ :=
  fderiv_sub_le_gen (fun w hw => lnk_contDiffAt_small h hw) (fun w hw => hM w hw 2 (by norm_num)) hz

/-- `‖F(z) - DF(0)z‖ ≤ M‖z‖²`. -/
theorem lnk_taylor_le {c₁ M : ℝ} (h : SUF N c₁) (hM : ∀ z : E3 N, ‖z‖ ≤ c₁ / 6 → ∀ k : ℕ, k ≤ 3 →
    ‖iteratedFDeriv ℝ k lnk z‖ ≤ M) {z : E3 N} (hz : ‖z‖ ≤ c₁ / 6) :
    ‖lnk z - fderiv ℝ lnk 0 z‖ ≤ M * ‖z‖ ^ 2 := by
  have := taylor_le_gen (fun w hw => lnk_contDiffAt_small h hw) (fun w hw => hM w hw 2 (by norm_num)) hz
  rwa [lnk_zero, sub_zero] at this

end YMFlow.M2.Proofs.GaugeStep
