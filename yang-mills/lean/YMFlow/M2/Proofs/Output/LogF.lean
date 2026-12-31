module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Normed
public import YMFlow.Paper.Defs.S8
public import YMFlow.M1.Statements.Facts
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Taylor.Taylor04

/-!
# The logarithm near the identity

The facts about M1's `logSU` which l.output uses, proved here (no statement of the hypotheses provides
them): the logarithm series is a left inverse of `exp` near `0` (`logSeries_exp`; `t ↦ log(exp(tY))` has
derivative `Y`, by the geometric series); with the `C^∞` local inverse `Ψ` of `exp` at `0` (inverse function
theorem), `logSeries = Ψ` near `1`, and `Ψ` maps `SU(N)` near `1` into `𝔰𝔲(N)` (`Ψ(V)^* = Ψ(V^*) = -Ψ(V)`;
`det exp Ψ(V) = 1` forces the trace to vanish). Hence (`logF`): near `1`, `logSU V` is `Ψ V` and
`exp(logSU V) = V`. For the curve `z ↦ log(exp(zu)exp(za)exp(zv)⁻¹)` of `gaugeLie` (`curveF`): it is `C^∞` at
`0` and its exponential is the product near `0`.
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology NormedSpace Finset
open scoped Matrix.Norms.Operator

namespace YMFlow.M2.Proofs.Output

variable {N : ℕ}

/-- The coefficients `(-1)^k/(k+1)` of the logarithm series. -/
def lcoef (k : ℕ) : ℂ := (-1 : ℂ) ^ k / ((k : ℂ) + 1)

theorem lcoef_mul (k : ℕ) : lcoef k * ((k + 1 : ℕ) : ℂ) = (-1) ^ k := by
  have : ((k : ℂ) + 1) ≠ 0 := by
    have e : ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [e]; exact_mod_cast Nat.succ_ne_zero k
  rw [lcoef]; push_cast; field_simp

section Series

variable {Y : Matrix (Fin N) (Fin N) ℂ}

/-- The derivative of the `k`-th term, simplified with commuting factors. -/
theorem sum_pow_comm {R : Type} [Ring R] {x y : R} (h : Commute x y) (k : ℕ) :
    ∑ i ∈ range (k + 1), x ^ ((k + 1).pred - i) * y * x ^ i = ((k + 1 : ℕ) : R) * (x ^ k * y) := by
  have e : ∀ i ∈ range (k + 1), x ^ ((k + 1).pred - i) * y * x ^ i = x ^ k * y := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [mul_assoc, ← (h.pow_left i).eq, ← mul_assoc, ← pow_add]
    congr 2
    simp only [Nat.pred_succ]; omega
  rw [sum_congr rfl e, sum_const, card_range, nsmul_eq_mul]

theorem exists_rad_exp :
    ∃ ρ > 0, ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Z‖ < ρ → ‖exp Z - 1‖ < 1 / 2 := by
  have h := Metric.continuousAt_iff.1
    ((NormedSpace.exp_continuous (𝔸 := Matrix (Fin N) (Fin N) ℂ)).continuousAt (x := 0)) (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hd⟩ := h
  refine ⟨δ, hδ, fun Z hZ => ?_⟩
  have := hd (x := Z) (by rwa [dist_zero_right])
  rwa [NormedSpace.exp_zero, dist_eq_norm] at this

theorem lcoef_smul (k : ℕ) (x y : Matrix (Fin N) (Fin N) ℂ) :
    lcoef k • (((k + 1 : ℕ) : Matrix (Fin N) (Fin N) ℂ) * (x ^ k * y)) = (-x) ^ k * y := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, lcoef_mul, ← neg_one_smul ℂ x,
    smul_pow, smul_mul_assoc]

/-- **The logarithm series is a left inverse of `exp` near `0`.** -/
theorem logSeries_exp (hN : 0 < N) :
    ∃ ρ > 0, ∀ Y : Matrix (Fin N) (Fin N) ℂ, ‖Y‖ < ρ → logSeries (exp Y) = Y := by
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨ρ₁, hρ₁, hexp⟩ := exists_rad_exp (N := N)
  refine ⟨ρ₁ / 2, by positivity, fun Y hY => ?_⟩
  set I : Set ℝ := Set.Ioo (-2) 2 with hI
  set X : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t => exp (t • Y) - 1 with hXdef
  set X' : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t => exp (t • Y) * Y with hX'def
  have hX : ∀ t, HasDerivAt X (X' t) t := fun t =>
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y t).sub_const 1
  have hXs : ∀ t ∈ I, ‖X t‖ < 1 / 2 := by
    intro t ht
    refine hexp _ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have : |t| < 2 := abs_lt.2 ⟨ht.1, ht.2⟩
    calc |t| * ‖Y‖ ≤ 2 * ‖Y‖ := mul_le_mul_of_nonneg_right this.le (norm_nonneg _)
      _ < ρ₁ := by linarith
  have hcomm : ∀ t, Commute (X t) (X' t) := by
    intro t
    have h1 : Commute (exp (t • Y)) Y := ((Commute.refl Y).smul_left t).exp_left
    exact (((Commute.refl _).mul_right h1).sub_left (Commute.one_left _))
  set g : ℕ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun k t => lcoef k • X t ^ (k + 1) with hg
  set g' : ℕ → ℝ → Matrix (Fin N) (Fin N) ℂ := fun k t => (-X t) ^ k * X' t with hg'
  have hgd : ∀ k t, HasDerivAt (g k) (g' k t) t := by
    intro k t
    have h := ((hX t).pow' (k + 1)).const_smul (lcoef k)
    refine h.congr_deriv ?_
    rw [sum_pow_comm (hcomm t) k, lcoef_smul]
  have hX'b : ∀ t ∈ I, ‖X' t‖ ≤ 3 / 2 * ρ₁ := by
    intro t ht
    have h1 : ‖exp (t • Y)‖ ≤ 3 / 2 := by
      have : exp (t • Y) = X t + 1 := by simp [hXdef]
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith [hXs t ht]
    calc ‖X' t‖ ≤ ‖exp (t • Y)‖ * ‖Y‖ := norm_mul_le _ _
      _ ≤ 3 / 2 * ρ₁ := by
        refine mul_le_mul h1 (by linarith) (norm_nonneg _) (by norm_num)
  set u : ℕ → ℝ := fun k => 3 / 2 * ρ₁ * (1 / 2) ^ k with hu
  have hus : Summable u := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgb : ∀ k t, t ∈ I → ‖g' k t‖ ≤ u k := by
    intro k t ht
    calc ‖g' k t‖ ≤ ‖(-X t) ^ k‖ * ‖X' t‖ := norm_mul_le _ _
      _ ≤ (1 / 2) ^ k * (3 / 2 * ρ₁) := by
        refine mul_le_mul ?_ (hX'b t ht) (norm_nonneg _) (by positivity)
        refine (norm_pow_le _ k).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ k)
        rw [norm_neg]; exact (hXs t ht).le
      _ = u k := by rw [hu]; ring
  have hg0 : ∀ k, g k 0 = 0 := by
    intro k; simp [hg, hXdef]
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hder : ∀ t ∈ I, HasDerivAt (fun z => ∑' k, g k z) (∑' k, g' k t) t := fun t ht =>
    hasDerivAt_tsum_of_isPreconnected hus isOpen_Ioo isPreconnected_Ioo (fun k y _ => hgd k y)
      hgb h0I (by simp [hg0]) ht
  have hsum : ∀ t ∈ I, ∑' k, g' k t = Y := by
    intro t ht
    have hn : ‖-X t‖ < 1 := by rw [norm_neg]; linarith [hXs t ht]
    simp only [hg']
    refine ((hasSum_geom_series_inverse _ hn).mul_right (X' t)).tsum_eq.trans ?_
    have e : 1 - -X t = exp (t • Y) := by simp [hXdef]
    rw [e, hX'def, ← mul_assoc, Ring.inverse_mul_cancel _ (Matrix.isUnit_exp _), one_mul]
  set H : ℝ → Matrix (Fin N) (Fin N) ℂ := fun z => (∑' k, g k z) - z • Y with hH
  have hHd : ∀ t ∈ I, HasDerivAt H 0 t := by
    intro t ht
    have h2 : HasDerivAt (fun z : ℝ => z • Y) Y t := by
      exact ((hasDerivAt_id t).smul_const Y).congr_deriv (one_smul ℝ Y)
    have := (hder t ht).sub h2
    rwa [hsum t ht, sub_self] at this
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (𝕜 := ℝ) isPreconnected_Ioo
    (fun t ht => (hHd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hHd t ht).deriv) (show (1 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩) h0I
  have hH0 : H 0 = 0 := by simp [hH, hg0]
  rw [hH0, hH, sub_eq_zero, one_smul] at hconst
  have hF1 : logSeries (exp Y) = ∑' k, g k 1 := by
    unfold logSeries
    congr 1
    funext k
    simp [hg, hXdef, lcoef]
  rw [hF1]
  exact hconst

end Series

section Inverse

theorem hasStrictFDerivAt_expM :
    HasStrictFDerivAt (exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
      ((ContinuousLinearEquiv.refl ℝ (Matrix (Fin N) (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ)) 0 := by
  rw [ContinuousLinearEquiv.coe_refl, ← ContinuousLinearMap.one_def]
  exact hasStrictFDerivAt_exp_zero

/-- The local inverse of `exp` at `0` (inverse function theorem). -/
def psiE : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ :=
  (hasStrictFDerivAt_expM (N := N)).localInverse exp _ 0

theorem psiE_left : ∀ᶠ X in 𝓝 (0 : Matrix (Fin N) (Fin N) ℂ), psiE (exp X) = X :=
  (hasStrictFDerivAt_expM (N := N)).eventually_left_inverse

theorem psiE_right : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), exp (psiE V) = V := by
  have := (hasStrictFDerivAt_expM (N := N)).eventually_right_inverse
  rwa [NormedSpace.exp_zero] at this

theorem psiE_tendsto : Tendsto (psiE (N := N)) (𝓝 1) (𝓝 0) := by
  have := (hasStrictFDerivAt_expM (N := N)).localInverse_tendsto
  rwa [NormedSpace.exp_zero] at this

theorem contDiffAt_psiE : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (psiE (N := N)) 1 := by
  have hC : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (exp : Matrix (Fin N) (Fin N) ℂ → _) 0 :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (0 : Matrix (Fin N) (Fin N) ℂ)).contDiffAt
  have := hC.to_localInverse (hasStrictFDerivAt_expM (N := N)).hasFDerivAt (by simp)
  rw [NormedSpace.exp_zero] at this
  exact this

theorem eventually_psiE_skew : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ),
    V ∈ unitary (Matrix (Fin N) (Fin N) ℂ) → star (psiE V) = -psiE V := by
  have h1 : Tendsto (fun V => star (psiE (N := N) V)) (𝓝 1) (𝓝 0) := by
    have := ((continuous_star (R := Matrix (Fin N) (Fin N) ℂ)).tendsto 0).comp psiE_tendsto
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun V => -psiE (N := N) V) (𝓝 1) (𝓝 0) := by
    simpa using (psiE_tendsto (N := N)).neg
  filter_upwards [psiE_right, h1.eventually psiE_left, h2.eventually psiE_left] with V hV hs hn hu
  rw [← hs, ← hn]
  congr 1
  rw [Matrix.star_eq_conjTranspose, Matrix.exp_conjTranspose, Matrix.exp_neg, hV,
    Matrix.inv_eq_left_inv (Unitary.star_mul_self_of_mem hu), Matrix.star_eq_conjTranspose]

theorem eventually_psiE_trace : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ),
    V.det = 1 → (psiE V).trace = 0 := by
  have ht : Tendsto (fun V => (psiE (N := N) V).trace) (𝓝 1) (𝓝 0) := by
    have := ((continuous_id.matrix_trace (A := fun X : Matrix (Fin N) (Fin N) ℂ => X)).tendsto 0).comp
      psiE_tendsto
    simpa [Function.comp_def] using this
  have hsmall : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), ‖(psiE V).trace‖ < 2 * Real.pi :=
    (ht.eventually (Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 2 * Real.pi))).mono
      fun V hV => by simpa [Metric.mem_ball, dist_zero_right] using hV
  filter_upwards [psiE_right, hsmall] with V hV hs hdet
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp [Matrix.trace]
  set Y := psiE V with hY
  set τ := Y.trace with hτ
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set Y₀ := Y - (τ / N) • (1 : Matrix (Fin N) (Fin N) ℂ) with hY₀
  have htr : Y₀.trace = 0 := by
    rw [hY₀, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
    ring
  have hcomm : Commute Y₀ ((τ / N) • (1 : Matrix (Fin N) (Fin N) ℂ)) :=
    (Commute.one_right Y₀).smul_right _
  have hsplit : exp Y = exp Y₀ * exp ((τ / N) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, hY₀, sub_add_cancel]
  have hsc : exp ((τ / N) • (1 : Matrix (Fin N) (Fin N) ℂ)) = Complex.exp (τ / N) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
    exact (algebraMap_exp_comm (𝕂 := ℂ) (𝔸 := Matrix (Fin N) (Fin N) ℂ) (τ / N)).symm
  have hd0 : (exp Y₀).det = 1 := by simpa using det_exp_smul Y₀ htr 1
  have hdet' : Complex.exp τ = 1 := by
    have h := congrArg Matrix.det hsplit
    rw [hV, hdet, Matrix.det_mul, hd0, hsc, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, one_mul,
      mul_one, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hNc] at h
    exact h.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hdet'
  have hn0 : n = 0 := by
    have h := hs
    rw [hn, norm_mul, Complex.norm_intCast] at h
    have h2 : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      simp
    rw [h2] at h
    have : |(n : ℝ)| < 1 := by
      by_contra hc
      push Not at hc
      nlinarith [Real.pi_pos]
    exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [hn, hn0]
  simp

/-- **`Ψ` maps `SU(N)` near `1` into `𝔰𝔲(N)`, and there it is the logarithm series.** -/
theorem eventually_psiE_lie (hN : 0 < N) : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ),
    V ∈ Matrix.specialUnitaryGroup (Fin N) ℂ → psiE V ∈ lieSub N ∧ logSeries V = psiE V := by
  obtain ⟨ρ, hρ, hlog⟩ := logSeries_exp hN
  have hb : ∀ᶠ V in 𝓝 (1 : Matrix (Fin N) (Fin N) ℂ), ‖psiE V‖ < ρ :=
    (psiE_tendsto.eventually (Metric.ball_mem_nhds (0 : Matrix (Fin N) (Fin N) ℂ) hρ)).mono
      fun V hV => by simpa [Metric.mem_ball, dist_zero_right] using hV
  filter_upwards [eventually_psiE_skew, eventually_psiE_trace, psiE_right, hb] with V h1 h2 h3 h4 hV
  have hV' := Matrix.mem_specialUnitaryGroup_iff.1 hV
  refine ⟨⟨h1 hV'.1, h2 hV'.2⟩, ?_⟩
  conv_lhs => rw [← h3]
  exact hlog _ h4

end Inverse

section Curve

theorem contDiff_gVm (u a v : Lie N) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun z : ℝ => ((Lib.Taylor.gV u a v z : SU N) : Matrix (Fin N) (Fin N) ℂ)) := by
  simp only [Lib.Gaussian.gV_mat]
  have hE : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (exp : Matrix (Fin N) (Fin N) ℂ → _) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have h : ∀ X : Matrix (Fin N) (Fin N) ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : ℝ => exp (z • X)) := fun X => hE.comp (contDiff_id.smul contDiff_const)
  exact ((h _).mul (h _)).mul (h _)

/-- **The curve of `gaugeLie`**: `z ↦ log(exp(zu)exp(za)exp(zv)⁻¹)` is `C^∞` at `0`, vanishes there, and its
exponential is the product near `0`. -/
theorem curveF (hN : 0 < N) (u a v : Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => logSU (Lib.Taylor.gV u a v z)) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℝ), expSU (logSU (Lib.Taylor.gV u a v z)) = Lib.Taylor.gV u a v z := by
  have hg0 : ((Lib.Taylor.gV u a v 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 := by rw [Lib.Taylor.gV_zero]; rfl
  have hT : Tendsto (fun z : ℝ => ((Lib.Taylor.gV u a v z : SU N) : Matrix (Fin N) (Fin N) ℂ)) (𝓝 0) (𝓝 1) := by
    have := (contDiff_gVm u a v).continuous.tendsto 0
    rwa [hg0] at this
  have hev := hT.eventually (eventually_psiE_lie hN)
  have hev' := hT.eventually (psiE_right (N := N))
  have heq : (fun z => Lib.Taylor.skewLM (psiE ((Lib.Taylor.gV u a v z : SU N) : Matrix (Fin N) (Fin N) ℂ))) =ᶠ[𝓝 0]
      fun z => logSU (Lib.Taylor.gV u a v z) := by
    filter_upwards [hev] with z hz
    obtain ⟨-, hl⟩ := hz (Lib.Taylor.gV u a v z).2
    show skewPart _ = logSU _
    rw [← hl]
    rfl
  refine ⟨?_, ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
    refine (LinearMap.toContinuousLinearMap Lib.Taylor.skewLM).contDiff.contDiffAt.comp (0 : ℝ) ?_
    refine ContDiffAt.comp (0 : ℝ) ?_ (contDiff_gVm u a v).contDiffAt
    rw [hg0]
    exact contDiffAt_psiE
  · filter_upwards [hev, hev'] with z hz hz'
    obtain ⟨hm, hl⟩ := hz (Lib.Taylor.gV u a v z).2
    apply Subtype.ext
    show exp (skewPart (logSeries _)).mat = _
    rw [hl, skewPart_of_mem hm, hz']

end Curve

end YMFlow.M2.Proofs.Output
