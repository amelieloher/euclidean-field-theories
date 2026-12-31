module

public import Phi44.Proofs.S1011.Cov.SliceResidual
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-! Complex neighborhood and derivative bounds for the Poisson slice error
(paper lines 3203–3210). -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Metric Set
open scoped Topology

/-- The complex extension of the one-dimensional dispersion in line 3128. -/
@[expose] public noncomputable def covariance_sliceOmega (t : ℂ) : ℂ := 2 - 2 * cos t

/-- A complex Taylor bound for the dispersion change. -/
public theorem covariance_sliceOmega_norm_sub (t₀ : ℝ) (z : ℂ) (hz : ‖z - (t₀ : ℂ)‖ ≤ 1) :
    ‖covariance_sliceOmega z - covariance_sliceOmega (t₀ : ℂ)‖ ≤
      2 * ‖z - (t₀ : ℂ)‖ * (|Real.sin t₀| + ‖z - (t₀ : ℂ)‖) := by
  let d := z - (t₀ : ℂ)
  have hn : ‖d * I‖ = ‖d‖ := by rw [norm_mul, norm_I, mul_one]
  have hn' : ‖-(d * I)‖ = ‖d‖ := by rw [norm_neg, hn]
  have hplus := norm_exp_sub_one_sub_id_le (x := d * I) (hn ▸ hz)
  have hminus := norm_exp_sub_one_sub_id_le (x := -(d * I)) (hn' ▸ hz)
  let A := exp ((t₀ : ℂ) * I)
  let B := exp (-((t₀ : ℂ) * I))
  let P := exp (d * I) - 1 - d * I
  let N := exp (-(d * I)) - 1 - -(d * I)
  have hA : ‖A‖ = 1 := norm_exp_ofReal_mul_I _
  have hB : ‖B‖ = 1 := by
    dsimp only [B]
    rw [← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
  have he : covariance_sliceOmega z - covariance_sliceOmega (t₀ : ℂ) =
      2 * (Real.sin t₀ : ℂ) * d - (A * P + B * N) := by
    have hz' : z = (t₀ : ℂ) + d := by dsimp only [d]; ring
    rw [ofReal_sin]
    conv_lhs => rw [hz']
    rw [covariance_sliceOmega, covariance_sliceOmega, Complex.cos, Complex.cos]
    rw [add_mul, exp_add, show -((t₀ : ℂ) + d) * I = -((t₀ : ℂ) * I) + -(d * I) by ring,
      exp_add, neg_mul]
    change 2 - 2 * ((A * exp (d * I) + B * exp (-(d * I))) / 2) -
      (2 - 2 * ((A + B) / 2)) = _
    rw [Complex.sin, neg_mul]
    change _ = 2 * ((B - A) * I / 2) * d - (A * P + B * N)
    dsimp only [P, N]
    ring
  rw [he]
  have hP : ‖P‖ ≤ ‖d‖ ^ 2 := by simpa only [P, hn] using hplus
  have hN : ‖N‖ ≤ ‖d‖ ^ 2 := by simpa only [N, hn'] using hminus
  calc
    _ ≤ ‖2 * (Real.sin t₀ : ℂ) * d‖ + (‖A * P‖ + ‖B * N‖) :=
      (norm_sub_le ..).trans (add_le_add_right (norm_add_le ..) _)
    _ ≤ _ := by
      simp only [norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, hA, hB, one_mul]
      nlinarith only [hP, hN]

private theorem iteratedDeriv_restrict {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (n : ℕ) {x : ℝ} (hx : (x : ℂ) ∈ U) :
    iteratedDeriv n (fun t : ℝ => f (t : ℂ)) x = iteratedDeriv n f (x : ℂ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd := hf.deriv hU
    have he : deriv (fun t : ℝ => f (t : ℂ)) =ᶠ[𝓝 x] fun t : ℝ => deriv f (t : ℂ) := by
      filter_upwards [(hU.preimage continuous_ofReal).mem_nhds hx] with t ht
      exact ((hf.differentiableAt (hU.mem_nhds ht)).hasDerivAt.comp_ofReal).deriv
    exact (he.iteratedDeriv_eq n).trans (ih hd)

/-- The Cauchy estimate for the restriction of the normalized slice error to a
real line. The input radius is chosen so that the closed disc stays strictly
inside the analytic region of the resolvent. -/
public theorem covariance_slice_cauchy {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {h : α → ℝ} (hh : Measurable h) (hb : ∀ w, |h w| ≤ 1 / 20) {a b M t₀ ρ R : ℝ}
    (ha : 0 < a) (hab : |b| ≤ a / 2) (hρ : 0 < ρ) (hR : 0 < R) (hR₁ : R ≤ 1)
    (hmap : 2 * R * (|Real.sin t₀| + R) ≤ ρ / 2)
    (h0 : ‖covariance_sliceResidual μ h a b 0‖ ≤ M)
    (h1 : ‖covariance_sliceResidual μ h a b (-1 / 2)‖ ≤ M)
    (h2 : ‖covariance_sliceResidual μ h a b (-1)‖ ≤ M) :
    let Z (z : ℂ) := (covariance_sliceOmega z - covariance_sliceOmega (t₀ : ℂ)) / (ρ : ℂ)
    let Ω (z : ℂ) := (a : ℂ) + (b : ℂ) * Z z
    let F (z : ℂ) := covariance_sliceResolvent μ h (Z z) - (Ω z)⁻¹
    (∃ U : Set ℂ, IsOpen U ∧ closedBall (t₀ : ℂ) R ⊆ U ∧ DifferentiableOn ℂ F U) ∧
      ∀ n : ℕ, ‖iteratedDeriv n (fun t : ℝ => F (t : ℂ)) t₀‖ ≤
        n.factorial * (404 * M / a ^ 2) / R ^ n := by
  intro Z Ω F
  have hZ : Differentiable ℂ Z := by
    dsimp only [Z, covariance_sliceOmega]
    fun_prop
  have hΩ : Differentiable ℂ Ω := by
    change Differentiable ℂ (fun z => (a : ℂ) + (b : ℂ) * Z z)
    fun_prop
  let U := Z ⁻¹' ball (0 : ℂ) 1
  have hU : IsOpen U := isOpen_ball.preimage hZ.continuous
  have hnorm (z : ℂ) (hz : z ∈ closedBall (t₀ : ℂ) R) : ‖Z z‖ ≤ 1 / 2 := by
    have hdz : ‖z - (t₀ : ℂ)‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hz
    change ‖(covariance_sliceOmega z - covariance_sliceOmega (t₀ : ℂ)) / (ρ : ℂ)‖ ≤ _
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    apply (div_le_iff₀ hρ).mpr
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hdz (by norm_num : (0 : ℝ) ≤ 2))
      (add_le_add_right hdz |Real.sin t₀|) (by positivity) (by positivity)
    have hh := (covariance_sliceOmega_norm_sub t₀ z (hdz.trans hR₁)).trans (h.trans hmap)
    linarith only [hh]
  have hsub : closedBall (t₀ : ℂ) R ⊆ U := by
    intro z hz
    change dist (Z z) 0 < 1
    rw [dist_zero_right]
    exact (hnorm z hz).trans_lt (by norm_num)
  have hΩb (z : ℂ) (hz : ‖Z z‖ ≤ 1) : a / 2 ≤ ‖Ω z‖ := by
    have ht := norm_sub_le (Ω z) ((b : ℂ) * Z z)
    have he : Ω z - (b : ℂ) * Z z = (a : ℂ) := add_sub_cancel_right _ _
    rw [he, norm_real, Real.norm_eq_abs, abs_of_pos ha, norm_mul, norm_real, Real.norm_eq_abs] at ht
    have hm := mul_le_of_le_one_right (abs_nonneg b) hz
    linarith only [ht, hm, hab]
  have hf : DifferentiableOn ℂ F U := by
    apply DifferentiableOn.sub
    · exact (covariance_sliceResolvent_differentiableOn μ hh hb).comp hZ.differentiableOn fun z hz => by
        have h : dist (Z z) 0 < 1 := hz
        exact h.trans (by norm_num)
    · apply hΩ.differentiableOn.inv
      intro z hz
      have hh : ‖Z z‖ ≤ 1 := (by simpa only [mem_preimage, mem_ball, dist_zero_right, U] using hz :
        ‖Z z‖ < 1).le
      exact norm_pos_iff.mp ((half_pos ha).trans_le (hΩb z hh))
  refine ⟨⟨U, hU, hsub, hf⟩, ?_⟩
  intro n
  have hx : (t₀ : ℂ) ∈ U := hsub (mem_closedBall_self hR.le)
  rw [iteratedDeriv_restrict hU hf n hx]
  have hdiff : DiffContOnCl ℂ F (ball (t₀ : ℂ) R) := by
    apply DifferentiableOn.diffContOnCl
    exact hf.mono (closure_ball_subset_closedBall.trans hsub)
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdiff (fun z hz => ?_)
  have hz' := hnorm z (sphere_subset_closedBall hz)
  have hzu : ‖Z z‖ ≤ 1 := hz'.trans (by norm_num)
  have hΩpos : 0 < ‖Ω z‖ := (half_pos ha).trans_le (hΩb z hzu)
  have hΩne : Ω z ≠ 0 := norm_pos_iff.mp hΩpos
  have he : F z = covariance_sliceResidual μ h a b (Z z) / (Ω z) ^ 2 := by
    change covariance_sliceResolvent μ h (Z z) - (Ω z)⁻¹ =
      ((Ω z) ^ 2 * covariance_sliceResolvent μ h (Z z) - Ω z) / (Ω z) ^ 2
    field_simp [hΩne]
  rw [he, norm_div, norm_pow]
  calc
    _ ≤ (101 * M) / (a / 2) ^ 2 := by
      have hB := covariance_sliceResidual_norm_le μ hh hb h0 h1 h2 hzu
      have hM : 0 ≤ M := (norm_nonneg _).trans h0
      exact (div_le_div_of_nonneg_right hB (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (half_pos ha))
          (pow_le_pow_left₀ (half_pos ha).le (hΩb z hzu) 2))
    _ = _ := by field_simp [ha.ne']; ring

end Phi44.Proofs
