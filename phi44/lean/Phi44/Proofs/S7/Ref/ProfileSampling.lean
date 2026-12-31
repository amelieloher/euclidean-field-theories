module

public import Phi44.Proofs.S7.Ref.ProfileChart
public import Phi44.Proofs.S7.Ref.PrecisionKernel

/-!
# Exponential sampling bound for the reference profiles

Periodization on the coarse torus controls the coefficients of the
folded profile, including the scaled fine differences and the
stiffness derivative.
-/

open Filter Metric Complex

namespace Phi44.Proofs

/-- Finite Fourier kernel of the folded profile at offset `d`. -/
@[expose] public noncomputable def refProfileKernel (s N : ℕ) [NeZero s] [NeZero N]
    (τ ν t : ℂ) (d : Site) (i : Option (Fin 4)) (x y : TorusSite N) : ℂ :=
  ((N : ℂ) ^ 4)⁻¹ * ∑ j : TorusSite N,
    periodicRefProfile s τ ν t (fun k => (torusMomentum j k : ℂ)) d i *
      exp (wavePhase j x * I) * exp (-(wavePhase j y * I))

private theorem periodicRefProfile_update {s : ℕ} [NeZero s] (τ ν t : ℂ) (d : Site)
    (i : Option (Fin 4)) (q : Fin 4 → ℂ) (k : Fin 4) :
    periodicRefProfile s τ ν t (Function.update q k (q k + 2 * Real.pi)) d i =
      periodicRefProfile s τ ν t q d i := by
  classical
  let n : Site := Pi.single k 1
  have he : Function.update q k (q k + 2 * Real.pi) =
      fun j => q j + (n j : ℂ) * (2 * Real.pi) := by
    funext j
    by_cases hj : j = k
    · subst j
      simp only [Function.update_self, n, Pi.single_eq_same, Int.cast_one, one_mul]
    · simp only [Function.update_of_ne hj, n, Pi.single_eq_of_ne hj, Int.cast_zero, zero_mul, add_zero]
  rw [he, periodicRefProfile_translate]

private theorem refProfileKernel_complex (hpoisson : TorusPoissonSummation.Stmt)
    (hcontour : ContourShift.periodic.Stmt) :
    ∃ r > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (s N : ℕ) [NeZero s] [NeZero N], Odd s →
      ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ ν₀ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      ∀ (d : Site), (∀ i, |(d i : ℝ)| ≤ s) → ∀ (i : Option (Fin 4)) (ν : ℂ),
        ‖ν - (ν₀ : ℂ)‖ < 4 * r → ∀ x y : TorusSite N,
          DifferentiableAt ℂ (fun a : ℂ => refProfileKernel s N τ a t₀ d i x y) ν ∧
          ‖refProfileKernel s N τ ν t₀ d i x y‖ ≤ K * Real.exp (-(r / 2) * torusDist x y) := by
  obtain ⟨δ, hδ, L, hL, hstrip⟩ := periodicRefProfile_differentiable_bounded
  let r := δ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨C, hC, hsample⟩ := torus_symbol_decay_of hpoisson hcontour hr
  refine ⟨r, hr, C * L, by positivity, ?_⟩
  intro s N _ _ hs τ hτ ν₀ hν₀ t₀ ht₀ d hd i ν hν x y
  have hν' : ‖ν - (ν₀ : ℂ)‖ < δ := by dsimp [r] at hν; linarith only [hν]
  have ht' : ‖(t₀ : ℂ) - (t₀ : ℂ)‖ < δ := by simpa only [sub_self, norm_zero] using hδ
  constructor
  · unfold refProfileKernel
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro j _
    have hj : ∀ k, |((torusMomentum j k : ℝ) : ℂ).im| < δ := by
      intro k
      simpa only [ofReal_im, abs_zero] using hδ
    have hh := (hstrip s hs τ hτ ν₀ hν₀ t₀ ht₀ d hd i (ν, t₀, fun k => (torusMomentum j k : ℂ))
      hν' ht' hj).1
    have hc := hh.comp ν (show DifferentiableAt ℂ (fun a : ℂ =>
      (a, (t₀ : ℂ), fun k => (torusMomentum j k : ℂ))) ν by fun_prop)
    exact (hc.mul_const _).mul_const _
  · let H (q : Fin 4 → ℂ) := periodicRefProfile s τ ν t₀ q d i
    have hh (q : Fin 4 → ℂ) (hq : q ∈ complexStrip (2 * (r / 1))) :
        DifferentiableAt ℂ H q ∧ ‖H q‖ ≤ L := by
      have hqi (j : Fin 4) : |(q j).im| < δ := by
        have h := hq j
        dsimp only [r] at h
        linarith only [h, hδ]
      have hp := hstrip s hs τ hτ ν₀ hν₀ t₀ ht₀ d hd i (ν, t₀, q) hν' ht' hqi
      have hdiff := hp.1.comp q (show DifferentiableAt ℂ (fun u : Fin 4 → ℂ => (ν, (t₀ : ℂ), u)) q
        by fun_prop)
      exact ⟨hdiff, hp.2⟩
    have hH : DifferentiableOn ℂ H (complexStrip (2 * (r / 1))) :=
      fun q hq => (hh q hq).1.differentiableWithinAt
    have hper (q : Fin 4 → ℂ) (_ : q ∈ complexStrip (2 * (r / 1))) (k : Fin 4) :
        H (Function.update q k (q k + 2 * Real.pi)) = H q :=
      periodicRefProfile_update τ ν t₀ d i q k
    have havg := norm_integral_strip_bound hcontour (div_pos hr one_pos) H hH hper (fun q hq => (hh q hq).2)
    have h := hsample N 1 one_pos (Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne N))
      H L hL.le hH hper havg x y
    simpa only [refProfileKernel, H, mul_one] using h

/-- Uniform sampled kernel estimates in the coarse distance. -/
public theorem refProfileKernel_decay (hpoisson : TorusPoissonSummation.Stmt)
    (hcontour : ContourShift.periodic.Stmt) :
    ∃ c > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (s N : ℕ) [NeZero s] [NeZero N], Odd s →
      ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ (d : Site), (∀ i, |(d i : ℝ)| ≤ s) → ∀ (i : Option (Fin 4)) (x y : TorusSite N),
        DifferentiableAt ℂ (fun a : ℂ => refProfileKernel s N τ a t d i x y) ν ∧
        ‖refProfileKernel s N τ ν t d i x y‖ ≤ K * Real.exp (-c * torusDist x y) ∧
        ‖deriv (fun a : ℂ => refProfileKernel s N τ a t d i x y) ν‖ ≤ K * Real.exp (-c * torusDist x y) := by
  obtain ⟨r, hr, K, hK, hkernel⟩ := refProfileKernel_complex hpoisson hcontour
  refine ⟨r / 2, half_pos hr, max K (K / r), (hK.trans_le (le_max_left ..)), ?_⟩
  intro s N _ _ hs τ hτ ν hν t ht d hd i x y
  let F (a : ℂ) := refProfileKernel s N τ a t d i x y
  let R := Real.exp (-(r / 2) * torusDist x y)
  have hball (a : ℂ) (ha : a ∈ closedBall (ν : ℂ) r) :
      DifferentiableAt ℂ F a ∧ ‖F a‖ ≤ K * R :=
    hkernel s N hs τ hτ ν hν t ht d hd i a
      ((mem_closedBall_iff_norm.mp ha).trans_lt (by linarith only [hr])) x y
  obtain ⟨hdiff, hval⟩ := hball (ν : ℂ) (mem_closedBall_self hr.le)
  refine ⟨hdiff, hval.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le), ?_⟩
  calc
    ‖deriv F ν‖ ≤ (K * R) / r := parameter_deriv_bound F hr hball
    _ = (K / r) * R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le

end Phi44.Proofs
