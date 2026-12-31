module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Derivatives of restrictions of holomorphic functions (Statement 4.18, Steps 3-4)

For `g` holomorphic on the closed disc of radius `r ≤ 1` about a real point `x`, with `‖g‖ ≤ M` there, the
real derivatives of `t ↦ g t` at `x` of order `n ≤ 5` are at most `120 M r^{-5}` (Cauchy's estimate,
`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`), and those of `t ↦ φ(t) g(t)`, for a real
`C⁵` function `φ` with derivatives at most `B` at `x`, at most `3840 B M r^{-5}` (Leibniz).
-/

public section

noncomputable section

open Set Metric

namespace YMFlow.M1.Maxwell

/-- Functions which agree near `x` have the same derivatives at `x`. -/
theorem iteratedDeriv_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {x : ℝ} (h : f =ᶠ[nhds x] g) (n : ℕ) :
    iteratedDeriv n f x = iteratedDeriv n g x := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]

/-- The real derivatives of the restriction of a holomorphic function are its complex derivatives. -/
theorem iteratedDeriv_ofReal_eq {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (n : ℕ) :
    ∀ x : ℝ, (x : ℂ) ∈ U → iteratedDeriv n (fun t : ℝ => g t) x = iteratedDeriv n g x := by
  have ha : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have hV : IsOpen {t : ℝ | (t : ℂ) ∈ U} := hU.preimage Complex.continuous_ofReal
    have hev : iteratedDeriv n (fun t : ℝ => g t) =ᶠ[nhds x] fun t : ℝ => iteratedDeriv n g t :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hx) fun t ht => ih t ht
    have hd : DifferentiableAt ℂ (iteratedDeriv n g) x := by
      rw [iteratedDeriv_eq_iterate]
      exact (ha.iterated_deriv n x hx).differentiableAt
    rw [iteratedDeriv_succ, iteratedDeriv_succ, hev.deriv_eq]
    exact hd.hasDerivAt.comp_ofReal.deriv

/-- The restriction of a holomorphic function is smooth. -/
theorem contDiffAt_ofReal_comp {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {x : ℝ} (hx : (x : ℂ) ∈ U) (n : ℕ) :
    ContDiffAt ℝ n (fun t : ℝ => g t) x := by
  have h1 : ContDiffAt ℂ n g x := ((hg.analyticOnNhd hU) x hx).contDiffAt
  exact h1.restrict_scalars ℝ |>.comp x Complex.ofRealCLM.contDiff.contDiffAt

theorem contDiffOn_ofReal_comp {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (n : ℕ) :
    ContDiffOn ℝ n (fun t : ℝ => g t) {t : ℝ | (t : ℂ) ∈ U} :=
  fun _ hx => (contDiffAt_ofReal_comp hU hg hx n).contDiffWithinAt

/-- **Cauchy's estimate** for the real derivatives. -/
theorem norm_iteratedDeriv_ofReal_le {g : ℂ → ℂ} {x r M : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall (x : ℂ) r))
    (hM : ∀ z ∈ closedBall (x : ℂ) r, ‖g z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n (fun t : ℝ => g t) x‖ ≤ n.factorial * M / r ^ n := by
  rw [iteratedDeriv_ofReal_eq isOpen_ball (hg.mono ball_subset_closedBall) n x
    (mem_ball_self hr)]
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr ?_
    fun z hz => hM z (sphere_subset_closedBall hz)
  exact DifferentiableOn.diffContOnCl (by rwa [closure_ball _ hr.ne'])

/-- Cauchy's estimate up to order five, with `r ≤ 1`. -/
theorem norm_iteratedDeriv_ofReal_le' {g : ℂ → ℂ} {x r M : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hg : DifferentiableOn ℂ g (closedBall (x : ℂ) r))
    (hM : ∀ z ∈ closedBall (x : ℂ) r, ‖g z‖ ≤ M) {n : ℕ} (hn : n ≤ 5) :
    ‖iteratedDeriv n (fun t : ℝ => g t) x‖ ≤ 120 * M / r ^ 5 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self hr.le))
  refine (norm_iteratedDeriv_ofReal_le hr hg hM n).trans ?_
  have hf : (n.factorial : ℝ) ≤ 120 := by
    have : n.factorial ≤ (5 : ℕ).factorial := Nat.factorial_le hn
    exact_mod_cast this.trans (by decide)
  have hrn : r ^ 5 ≤ r ^ n := pow_le_pow_of_le_one hr.le hr1 hn
  rw [div_le_div_iff₀ (pow_pos hr n) (pow_pos hr 5)]
  calc (n.factorial : ℝ) * M * r ^ 5 ≤ 120 * M * r ^ n := by gcongr
    _ = _ := rfl

private lemma sum_choose_le (n : ℕ) (hn : n ≤ 5) (a b : ℕ → ℝ) (A Bd : ℝ)
    (ha : ∀ i ≤ n, 0 ≤ a i ∧ a i ≤ A) (hb : ∀ i ≤ n, 0 ≤ b i ∧ b i ≤ Bd) (hA : 0 ≤ A) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i) ≤ 32 * A * Bd := by
  have hBd : 0 ≤ Bd := (hb 0 (Nat.zero_le _)).1.trans (hb 0 (Nat.zero_le _)).2
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * a i * b (n - i)
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * Bd) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        gcongr
        · exact (hb (n - i) (Nat.sub_le _ _)).1
        · exact (ha i hi').2
        · exact (hb (n - i) (Nat.sub_le _ _)).2
    _ = 2 ^ n * (A * Bd) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 32 * (A * Bd) := by
        gcongr
        calc (2 : ℝ) ^ n ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hn
          _ = 32 := by norm_num
    _ = 32 * A * Bd := by ring

/-- **Leibniz and Cauchy**: the derivatives of order `n ≤ 5` of `t ↦ φ(t) g(t)` at `x`. -/
theorem norm_iteratedDeriv_smul_ofReal_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ 5 φ) {g : ℂ → ℂ}
    {x r M B : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hB : ∀ i ≤ 5, ‖iteratedDeriv i φ x‖ ≤ B)
    (hg : DifferentiableOn ℂ g (closedBall (x : ℂ) r))
    (hM : ∀ z ∈ closedBall (x : ℂ) r, ‖g z‖ ≤ M) {n : ℕ} (hn : n ≤ 5) :
    ‖iteratedDeriv n (fun t : ℝ => (φ t : ℂ) * g t) x‖ ≤ 3840 * B * M / r ^ 5 := by
  set V : Set ℝ := {t : ℝ | (t : ℂ) ∈ ball (x : ℂ) r}
  have hV : IsOpen V := isOpen_ball.preimage Complex.continuous_ofReal
  have hxV : x ∈ V := mem_ball_self hr
  have hgV : ContDiffOn ℝ 5 (fun t : ℝ => g t) V :=
    contDiffOn_ofReal_comp isOpen_ball (hg.mono ball_subset_closedBall) 5
  have hfun : (fun t : ℝ => (φ t : ℂ) * g t) = fun t : ℝ => φ t • g t := by
    funext t; rw [Complex.real_smul]
  have hL := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) (s := V) (n := n) (N := 5)
    (hφ.contDiffOn) hgV hV.uniqueDiffOn hxV (by exact_mod_cast hn)
  rw [iteratedFDerivWithin_of_isOpen n hV hxV, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hL
  have hcongr : ∀ j, ‖iteratedFDerivWithin ℝ j (fun t : ℝ => g t) V x‖ =
      ‖iteratedDeriv j (fun t : ℝ => g t) x‖ := by
    intro j
    rw [iteratedFDerivWithin_of_isOpen j hV hxV, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hcongr' : ∀ j, ‖iteratedFDerivWithin ℝ j φ V x‖ = ‖iteratedDeriv j φ x‖ := by
    intro j
    rw [iteratedFDerivWithin_of_isOpen j hV hxV, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp_rw [hcongr, hcongr'] at hL
  rw [hfun]
  refine hL.trans ?_
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num))
  have hs := sum_choose_le n hn (fun i => ‖iteratedDeriv i φ x‖)
    (fun j => ‖iteratedDeriv j (fun t : ℝ => g t) x‖) B (120 * M / r ^ 5)
    (fun i hi => ⟨norm_nonneg _, hB i (hi.trans hn)⟩)
    (fun j hj => ⟨norm_nonneg _, norm_iteratedDeriv_ofReal_le' hr hr1 hg hM (hj.trans hn)⟩) hB0
  refine hs.trans (le_of_eq ?_)
  ring

end YMFlow.M1.Maxwell
