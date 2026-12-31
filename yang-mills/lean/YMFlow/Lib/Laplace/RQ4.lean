module

public import YMFlow.Lib.Laplace.RQ3
public import YMFlow.Lib.Misc.RL1

/-!
# Laplace's method with parameters

`I(B, s) = ∫_R A(y, B, s) e^{-φ(y,B)/s²} dy` for a phase `φ(·, B)` uniformly convex on a compact convex set
`K ⊇ R`, with critical point `c(B)` and `closedBall (c B) ρ ⊆ R`. Then, uniformly for `|B| ≤ r₀`,
`-log I = -d log s + φ(c(B), B)/s² + G(B, s) + O(s⁶)` with `G` smooth and even in `s`.

Taken from `YMFlow.M3.Proofs.Reproduction.LapMain`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric

namespace YMFlow.Lib.Laplace

section Elementary

/-- `e^{-a/s²} ≤ K s^{2m}`. -/
theorem exp_neg_div_sq_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ s : ℝ, 0 < s → Real.exp (-(a / s ^ 2)) ≤ K * s ^ (2 * m) := by
  refine ⟨m.factorial / a ^ m, by positivity, fun s hs => ?_⟩
  have hx : 0 ≤ a / s ^ 2 := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx m
  have e : m.factorial / a ^ m * s ^ (2 * m) * ((a / s ^ 2) ^ m / m.factorial) = 1 := by
    rw [div_pow, ← pow_mul]; field_simp
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc (1 : ℝ) = m.factorial / a ^ m * s ^ (2 * m) * ((a / s ^ 2) ^ m / m.factorial) := e.symm
    _ ≤ m.factorial / a ^ m * s ^ (2 * m) * Real.exp (a / s ^ 2) := by gcongr

end Elementary

section Main

variable {ι : Type} [Fintype ι] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The hypotheses of Laplace's method with parameters. -/
structure LapSetup (φ : EuclideanSpace ℝ ι × P → ℝ) (c : P → EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι × P × ℝ → ℝ) (R Kc : Set (EuclideanSpace ℝ ι)) (r₀ r₁ ρ lam : ℝ) : Prop where
  hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ
  hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c
  hA : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A
  hAe : ∀ y B s, A (y, B, -s) = A (y, B, s)
  hr₀ : 0 < r₀
  hr : r₀ < r₁
  hρ : 0 < ρ
  hlam : 0 < lam
  hR : MeasurableSet R
  hRK : R ⊆ Kc
  hKc : IsCompact Kc
  hKcv : Convex ℝ Kc
  crit : ∀ B ∈ closedBall (0 : P) r₁, pd1 φ (c B, B) = 0
  conv : ∀ B ∈ closedBall (0 : P) r₁, ∀ y ∈ Kc, ∀ v, lam * ‖v‖ ^ 2 ≤ pd2 φ (y, B) v v
  hball : ∀ B ∈ closedBall (0 : P) r₁, closedBall (c B) ρ ⊆ R
  pos : ∀ B ∈ closedBall (0 : P) r₁, 0 < A (c B, B, 0)

/-- The integral of Laplace's method. -/
def lapI (φ : EuclideanSpace ℝ ι × P → ℝ) (A : EuclideanSpace ℝ ι × P × ℝ → ℝ)
    (R : Set (EuclideanSpace ℝ ι)) (B : P) (s : ℝ) : ℝ :=
  ∫ y, R.indicator (fun y => A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2))) y

variable {φ : EuclideanSpace ℝ ι × P → ℝ} {c : P → EuclideanSpace ℝ ι}
  {A : EuclideanSpace ℝ ι × P × ℝ → ℝ} {R Kc : Set (EuclideanSpace ℝ ι)} {r₀ r₁ ρ lam : ℝ}

omit [FiniteDimensional ℝ P] in
theorem LapSetup.c_mem (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P} (hB : B ∈ closedBall (0 : P) r₁) :
    c B ∈ Kc :=
  h.hRK (h.hball B hB (mem_closedBall_self h.hρ.le))

omit [FiniteDimensional ℝ P] in
/-- The quadratic lower bound of the phase on `K`. -/
theorem LapSetup.phi_lower (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P} (hB : B ∈ closedBall (0 : P) r₁)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ Kc) : φ (c B, B) + lam / 2 * ‖y - c B‖ ^ 2 ≤ φ (y, B) := by
  have hspec := hadQ_spec (c := c) h.hφ B 1 (y - c B)
  rw [h.crit B hB, zero_apply, mul_zero, sub_zero, one_smul, add_sub_cancel, one_pow, one_mul] at hspec
  have hge : lam / 2 * ‖y - c B‖ ^ 2 ≤ hadQ φ c (B, 1, y - c B) := by
    refine hadQ_ge B 1 (y - c B) (fun t ht => h.conv B hB _ ?_ _) h.hφ
    rw [mul_one]
    exact h.hKcv.add_smul_sub_mem (h.c_mem hB) hy ht
  linarith

/-- The cutoff `χ` of the method: one on the ball of radius `ρ/2`, zero outside the ball of radius `ρ`. -/
def LapSetup.chi (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) : ContDiffBump (0 : EuclideanSpace ℝ ι) :=
  ⟨ρ / 2, ρ, half_pos h.hρ, half_lt_self h.hρ⟩

omit [FiniteDimensional ℝ P] in
theorem LapSetup.chi_supp (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) (x : EuclideanSpace ℝ ι) (hx : ρ < ‖x‖) :
    h.chi x = 0 :=
  h.chi.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)

omit [FiniteDimensional ℝ P] in
theorem LapSetup.hconv (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) :
    ∀ B ∈ closedBall (0 : P) r₁, ∀ y, ‖y - c B‖ ≤ ρ → ∀ v, lam * ‖v‖ ^ 2 ≤ pd2 φ (y, B) v v :=
  fun B hB y hy v => h.conv B hB y (h.hRK (h.hball B hB (by rw [mem_closedBall, dist_eq_norm]; exact hy))) v

/-- `M` for the data of the method. -/
def LapSetup.M (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) : P × ℝ → ℝ := lapM φ c h.chi A

theorem LapSetup.contDiffOn_M (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h.M (ball (0 : P) r₁ ×ˢ Ioo (-1 : ℝ) 1) :=
  contDiffOn_lapM h.hφ h.hc h.chi.contDiff h.hA (isCompact_closedBall _ _) ball_subset_closedBall
    isOpen_ball h.hlam h.hconv h.chi_supp

theorem LapSetup.M_zero_pos (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P}
    (hB : B ∈ closedBall (0 : P) r₁) : 0 < h.M (B, 0) := by
  refine lapM_zero_pos h.hφ h.hc h.hlam (fun v => h.conv B hB _ (h.c_mem hB) v) ?_ (h.pos B hB)
  rw [h.chi.one_of_mem_closedBall (mem_closedBall_self (half_pos h.hρ).le)]
  exact one_pos

/-- The uniform lower bound of `M` near `s = 0`. -/
theorem LapSetup.M_lower (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) :
    ∃ m₀ s₂ : ℝ, 0 < m₀ ∧ 0 < s₂ ∧ s₂ < 1 ∧ ∀ B ∈ closedBall (0 : P) ((r₀ + r₁) / 2), ∀ s : ℝ, |s| ≤ s₂ →
      (B, s) ∈ ball (0 : P) r₁ ×ˢ Ioo (-1 : ℝ) 1 ∧ m₀ ≤ h.M (B, s) := by
  have hr' : (r₀ + r₁) / 2 < r₁ := by linarith [h.hr]
  have hsub : closedBall (0 : P) ((r₀ + r₁) / 2) ⊆ closedBall 0 r₁ := closedBall_subset_closedBall hr'.le
  obtain ⟨m₀, s₂, hm₀, hs₂, hlow⟩ := exists_lower_near_zero (isOpen_ball.prod isOpen_Ioo)
    h.contDiffOn_M.continuousOn (isCompact_closedBall _ _)
    (fun B hB => ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hB) hr'), by norm_num, by norm_num⟩)
    (fun B hB => h.M_zero_pos (hsub hB))
  refine ⟨m₀, min s₂ (1 / 2), hm₀, lt_min hs₂ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun B hB s hs => hlow B hB s (hs.trans (min_le_left _ _))⟩

omit [FiniteDimensional ℝ P] in
theorem LapSetup.continuous_integrand (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) (B : P) (s : ℝ) :
    Continuous fun y => A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)) :=
  (h.hA.continuous.comp (continuous_id.prodMk continuous_const)).mul
    ((h.hφ.continuous.comp (continuous_id.prodMk continuous_const)).div_const _).neg.rexp

omit [FiniteDimensional ℝ P] in
/-- The split of the integral into the part near `c(B)` and the rest of the region. -/
theorem LapSetup.lapI_split (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P}
    (hB : B ∈ closedBall (0 : P) r₁) (s : ℝ) :
    lapI φ A R B s = (∫ y, h.chi (y - c B) * A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2))) +
      ∫ y in R, (1 - h.chi (y - c B)) * (A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2))) := by
  have hcχ : Continuous fun y => h.chi (y - c B) := h.chi.continuous.comp (continuous_id.sub continuous_const)
  have hpt : ∀ y, R.indicator (fun y => A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2))) y =
      h.chi (y - c B) * A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)) +
        R.indicator (fun y => (1 - h.chi (y - c B)) * (A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)))) y := by
    intro y
    by_cases hy : y ∈ R
    · rw [indicator_of_mem hy, indicator_of_mem hy]; ring
    · have hfar : ρ < ‖y - c B‖ := by
        by_contra hle
        exact hy (h.hball B hB (by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 hle))
      rw [indicator_of_notMem hy, indicator_of_notMem hy, h.chi_supp _ hfar]; ring
  have hi1 : Integrable fun y => h.chi (y - c B) * A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hcχ.mul (h.hA.continuous.comp (continuous_id.prodMk continuous_const))).mul
        ((h.hφ.continuous.comp (continuous_id.prodMk continuous_const)).div_const _).neg.rexp
    · refine HasCompactSupport.intro (isCompact_closedBall (c B) ρ) fun y hy => ?_
      have hfar : ρ < ‖y - c B‖ := by rw [mem_closedBall, dist_eq_norm, not_le] at hy; exact hy
      rw [h.chi_supp _ hfar, zero_mul, zero_mul]
  have hi2 : Integrable (R.indicator fun y =>
      (1 - h.chi (y - c B)) * (A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)))) :=
    ((((continuous_const.sub hcχ).mul (h.continuous_integrand B s)).continuousOn.integrableOn_compact
      h.hKc).mono_set h.hRK).integrable_indicator h.hR
  calc lapI φ A R B s = ∫ y, (h.chi (y - c B) * A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)) +
        R.indicator (fun y => (1 - h.chi (y - c B)) * (A (y, B, s) *
          Real.exp (-(φ (y, B) / s ^ 2)))) y) := integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = _ := by rw [integral_add hi1 hi2, integral_indicator h.hR]

omit [FiniteDimensional ℝ P] in
theorem LapSetup.outer_pt (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {B : P}
    (hB : B ∈ closedBall (0 : P) r₁) {s CA : ℝ} (hs : 0 < s) {y : EuclideanSpace ℝ ι} (hy : y ∈ R)
    (hA : ‖A (y, B, s)‖ ≤ CA) :
    ‖(1 - h.chi (y - c B)) * (A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)))‖ ≤
      CA * (Real.exp (-(φ (c B, B) / s ^ 2)) * Real.exp (-(lam * ρ ^ 2 / 8 / s ^ 2))) := by
  have hCA : 0 ≤ CA := (norm_nonneg _).trans hA
  by_cases hnear : ‖y - c B‖ ≤ ρ / 2
  · rw [h.chi.one_of_mem_closedBall (by rwa [mem_closedBall, dist_zero_right]), sub_self, zero_mul,
      norm_zero]
    positivity
  push Not at hnear
  have hlow := h.phi_lower hB (h.hRK hy)
  have hsq : (ρ / 2) ^ 2 ≤ ‖y - c B‖ ^ 2 := pow_le_pow_left₀ (by linarith [h.hρ]) hnear.le 2
  have hφy : φ (c B, B) + lam * ρ ^ 2 / 8 ≤ φ (y, B) := by
    have := mul_le_mul_of_nonneg_left hsq (by linarith [h.hlam] : 0 ≤ lam / 2)
    nlinarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hexp : ‖Real.exp (-(φ (y, B) / s ^ 2))‖ ≤
      Real.exp (-(φ (c B, B) / s ^ 2)) * Real.exp (-(lam * ρ ^ 2 / 8 / s ^ 2)) := by
    rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add, Real.exp_le_exp]
    have h3 : (φ (c B, B) + lam * ρ ^ 2 / 8) / s ^ 2 ≤ φ (y, B) / s ^ 2 :=
      div_le_div_of_nonneg_right hφy hs2.le
    rw [add_div] at h3
    linarith
  have hχ1 : ‖1 - h.chi (y - c B)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.chi.nonneg' (y - c B), h.chi.le_one (x := y - c B)]
  rw [norm_mul, norm_mul]
  calc ‖1 - h.chi (y - c B)‖ * (‖A (y, B, s)‖ * ‖Real.exp (-(φ (y, B) / s ^ 2))‖)
      ≤ 1 * (CA * (Real.exp (-(φ (c B, B) / s ^ 2)) * Real.exp (-(lam * ρ ^ 2 / 8 / s ^ 2)))) := by
        gcongr
    _ = _ := one_mul _

/-- The part of the integral away from `c(B)` is exponentially small. -/
theorem LapSetup.outer_bound (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) :
    ∃ C₁, 0 ≤ C₁ ∧ ∀ B ∈ closedBall (0 : P) r₁, ∀ s ∈ Ioc (0 : ℝ) 1,
      |∫ y in R, (1 - h.chi (y - c B)) * (A (y, B, s) * Real.exp (-(φ (y, B) / s ^ 2)))| ≤
        C₁ * Real.exp (-(φ (c B, B) / s ^ 2)) * Real.exp (-(lam * ρ ^ 2 / 8 / s ^ 2)) := by
  obtain ⟨CA, hCA⟩ := (h.hKc.prod ((isCompact_closedBall (0 : P) r₁).prod isCompact_Icc)).exists_bound_of_continuousOn
    h.hA.continuous.continuousOn
  have hfin : volume R < ⊤ := (measure_mono h.hRK).trans_lt h.hKc.measure_lt_top
  refine ⟨max CA 0 * volume.real R, by positivity, fun B hB s hs => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hfin fun y hy => h.outer_pt hB hs.1 hy
    ((hCA _ ⟨h.hRK hy, hB, Ioc_subset_Icc_self hs⟩).trans (le_max_left CA 0))).trans (le_of_eq ?_)
  ring

/-- The smooth function `G = -log M` near `s = 0`, cut off: smooth everywhere and even in `s`. -/
theorem LapSetup.G_exists (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) {m₀ s₂ : ℝ} (hm₀ : 0 < m₀) (hs₂ : 0 < s₂)
    (hlow : ∀ B ∈ closedBall (0 : P) ((r₀ + r₁) / 2), ∀ s : ℝ, |s| ≤ s₂ →
      (B, s) ∈ ball (0 : P) r₁ ×ˢ Ioo (-1 : ℝ) 1 ∧ m₀ ≤ h.M (B, s)) :
    ∃ G : P × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ (∀ B s, G (B, -s) = G (B, s)) ∧
      ∀ B ∈ closedBall (0 : P) r₀, ∀ s : ℝ, |s| ≤ s₂ / 2 → G (B, s) = -Real.log (h.M (B, s)) := by
  have hr' : r₀ < (r₀ + r₁) / 2 := by linarith [h.hr]
  let bP : ContDiffBump (0 : P) := ⟨r₀, (r₀ + r₁) / 2, h.hr₀, hr'⟩
  let bS : ContDiffBump (0 : ℝ) := ⟨s₂ / 2, s₂, half_pos hs₂, half_lt_self hs₂⟩
  set W : Set (P × ℝ) := (ball (0 : P) r₁ ×ˢ Ioo (-1 : ℝ) 1) ∩ h.M ⁻¹' Ioi 0 with hW
  have hWo : IsOpen W :=
    h.contDiffOn_M.continuousOn.isOpen_inter_preimage (isOpen_ball.prod isOpen_Ioo) isOpen_Ioi
  have hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => -Real.log (h.M q)) W :=
    ((h.contDiffOn_M.mono inter_subset_left).log fun q hq => (show 0 < h.M q from hq.2).ne').neg
  have hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : P × ℝ => bP q.1 * bS q.2) :=
    (bP.contDiff.comp contDiff_fst).mul (bS.contDiff.comp contDiff_snd)
  have hsup : Function.support (fun q : P × ℝ => bP q.1 * bS q.2) ⊆
      closedBall (0 : P) ((r₀ + r₁) / 2) ×ˢ closedBall (0 : ℝ) s₂ := by
    intro q hq
    have h1 : q.1 ∈ Function.support bP := left_ne_zero_of_mul hq
    have h2 : q.2 ∈ Function.support bS := right_ne_zero_of_mul hq
    rw [bP.support_eq] at h1
    rw [bS.support_eq] at h2
    exact ⟨ball_subset_closedBall h1, ball_subset_closedBall h2⟩
  have hts : tsupport (fun q : P × ℝ => bP q.1 * bS q.2) ⊆ W := by
    refine (closure_minimal hsup (isClosed_closedBall.prod isClosed_closedBall)).trans fun q hq => ?_
    have hq2 : |q.2| ≤ s₂ := by
      have := hq.2; rwa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    obtain ⟨hU, hM⟩ := hlow q.1 hq.1 q.2 hq2
    exact ⟨hU, show 0 < h.M q from hm₀.trans_le hM⟩
  refine ⟨fun q => bP q.1 * bS q.2 * -Real.log (h.M q), contDiff_cutoff_mul hWo hθ hg hts,
    fun B s => ?_, fun B hB s hs => ?_⟩
  · simp only [bS.neg]
    rw [show h.M (B, -s) = h.M (B, s) from lapM_neg h.hAe B s]
  · show bP B * bS s * -Real.log (h.M (B, s)) = _
    rw [bP.one_of_mem_closedBall hB, bS.one_of_mem_closedBall
      (by rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hs), one_mul, one_mul]

/-- **Laplace's method with parameters.** -/
theorem LapSetup.expansion (h : LapSetup φ c A R Kc r₀ r₁ ρ lam) :
    ∃ G : P × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G ∧ (∀ B s, G (B, -s) = G (B, s)) ∧
      ∃ s₀ C : ℝ, 0 < s₀ ∧ ∀ B ∈ closedBall (0 : P) r₀, ∀ s ∈ Ioc 0 s₀,
        0 < lapI φ A R B s ∧
        |Real.log (lapI φ A R B s) - (Fintype.card ι * Real.log s - φ (c B, B) / s ^ 2 - G (B, s))| ≤
          C * s ^ 6 := by
  obtain ⟨m₀, s₂, hm₀, hs₂, hs₂1, hlow⟩ := h.M_lower
  obtain ⟨G, hG, hGe, hGM⟩ := h.G_exists hm₀ hs₂ hlow
  obtain ⟨C₁, hC₁, hout⟩ := h.outer_bound
  have ha : 0 < lam * ρ ^ 2 / 8 := by have := h.hlam; have := h.hρ; positivity
  obtain ⟨K, hK, hKe⟩ := exp_neg_div_sq_le ha (Fintype.card ι + 3)
  set C' := C₁ * K / m₀ with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨G, hG, hGe, min (s₂ / 2) (min 1 (1 / (2 * C' + 2))), 2 * C',
    lt_min (half_pos hs₂) (lt_min one_pos (by positivity)), fun B hB s hs => ?_⟩
  have hs0 := hs.1
  have hs1 : s ≤ 1 := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsC : s ≤ 1 / (2 * C' + 2) := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hss : |s| ≤ s₂ / 2 := by rw [abs_of_pos hs0]; exact hs.2.trans (min_le_left _ _)
  have hB₁ : B ∈ closedBall (0 : P) r₁ := closedBall_subset_closedBall h.hr.le hB
  have hBr : B ∈ closedBall (0 : P) ((r₀ + r₁) / 2) :=
    closedBall_subset_closedBall (by linarith [h.hr]) hB
  have hMl : m₀ ≤ lapM φ c h.chi A (B, s) := (hlow B hBr s (hss.trans (by linarith))).2
  have hMp : 0 < lapM φ c h.chi A (B, s) := hm₀.trans_le hMl
  obtain ⟨e₁, he₁⟩ : ∃ e, e = Real.exp (-(φ (c B, B) / s ^ 2)) := ⟨_, rfl⟩
  have he₁0 : 0 < e₁ := he₁ ▸ Real.exp_pos _
  obtain ⟨Y, hY⟩ : ∃ Y, Y = s ^ Fintype.card ι * e₁ * lapM φ c h.chi A (B, s) := ⟨_, rfl⟩
  have hYp : 0 < Y := hY ▸ mul_pos (mul_pos (pow_pos hs0 _) he₁0) hMp
  have hsplit := h.lapI_split hB₁ s
  rw [integral_scale (χ := h.chi) h.hφ B hs0 (h.crit B hB₁), ← he₁] at hsplit
  have hdiff : |lapI φ A R B s - Y| ≤ C' * s ^ 6 * Y := by
    rw [hsplit, hY, add_sub_cancel_left]
    refine (hout B hB₁ s ⟨hs0, hs1⟩).trans ?_
    rw [← he₁]
    have he2 := hKe s hs0
    have hpow : s ^ (2 * (Fintype.card ι + 3)) ≤ s ^ 6 * s ^ Fintype.card ι := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hs0.le hs1 (by omega)
    have hm : 0 < m₀ := hm₀
    calc C₁ * e₁ * Real.exp (-(lam * ρ ^ 2 / 8 / s ^ 2))
        ≤ C₁ * e₁ * (K * (s ^ 6 * s ^ Fintype.card ι)) := by
          gcongr; exact he2.trans (by gcongr)
      _ = C' * s ^ 6 * (s ^ Fintype.card ι * e₁ * m₀) := by rw [hC']; field_simp
      _ ≤ C' * s ^ 6 * (s ^ Fintype.card ι * e₁ * lapM φ c h.chi A (B, s)) := by gcongr
  have hη : C' * s ^ 6 ≤ 1 / 2 := by
    have h6 : s ^ 6 ≤ s := by
      calc s ^ 6 ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
        _ = s := pow_one s
    calc C' * s ^ 6 ≤ C' * (1 / (2 * C' + 2)) := by gcongr; exact h6.trans hsC
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨hXp, hlog⟩ := _root_.YMFlow.Lib.Misc.abs_log_sub_le hYp hη hdiff
  refine ⟨hXp, ?_⟩
  have hlogY : Real.log Y =
      Fintype.card ι * Real.log s - φ (c B, B) / s ^ 2 + Real.log (lapM φ c h.chi A (B, s)) := by
    rw [hY, Real.log_mul (mul_pos (pow_pos hs0 _) he₁0).ne' hMp.ne',
      Real.log_mul (pow_pos hs0 _).ne' he₁0.ne', Real.log_pow, he₁, Real.log_exp]
    ring
  rw [hGM B hB s hss]
  calc |Real.log (lapI φ A R B s) -
        (Fintype.card ι * Real.log s - φ (c B, B) / s ^ 2 - -Real.log (h.M (B, s)))|
      = |Real.log (lapI φ A R B s) - Real.log Y| := by rw [hlogY, sub_neg_eq_add]; rfl
    _ ≤ 2 * (C' * s ^ 6) := hlog
    _ = 2 * C' * s ^ 6 := by ring

end Main

end YMFlow.Lib.Laplace
