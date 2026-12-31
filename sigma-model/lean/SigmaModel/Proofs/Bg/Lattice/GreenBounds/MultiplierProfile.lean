module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.PlaneIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rescaling the differentiated Green multiplier

The smooth annulus at L2578 is formed by subtracting two cutoffs in the
Laplacian symbol. The rescaled factors extend smoothly to scale zero.
-/

public section

open scoped Topology
open Set

namespace SigmaModel.Bg.GreenBounds

private theorem contDiff_dslope_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : ∀ x, AnalyticAt ℝ f x) : ContDiff ℝ ⊤ (dslope f 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    obtain ⟨p, hp⟩ := hf 0
    exact hp.has_fpower_series_dslope_fslope.analyticAt.contDiffAt
  · have he : dslope f 0 =ᶠ[𝓝 x] fun y => y⁻¹ • (f y - f 0) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [dslope_of_ne f hy, slope, sub_zero]
      rfl
    have h : ContDiffAt ℝ ⊤ (fun y => y⁻¹ • (f y - f 0)) x :=
      (contDiffAt_id.inv hx).smul ((hf x).contDiffAt.sub contDiffAt_const)
    exact h.congr_of_eventuallyEq he

private theorem contDiff_sinc : ContDiff ℝ ⊤ Real.sinc := by
  rw [Real.sinc_eq_dslope]
  exact contDiff_dslope_zero _ fun _ => Real.analyticAt_sin

private noncomputable def expPhase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

private noncomputable def expSlope (x : ℝ) : ℂ := dslope expPhase 0 x

private theorem contDiff_expSlope : ContDiff ℝ ⊤ expSlope := by
  exact contDiff_dslope_zero expPhase fun x => by
    unfold expPhase
    exact analyticAt_cexp.restrictScalars.comp
      ((analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => Complex.I) x).mul
        (Complex.ofRealCLM.analyticAt x))

private theorem mul_expSlope (x : ℝ) : (x : ℂ) * expSlope x = expPhase x - 1 := by
  simpa only [expSlope, expPhase, sub_zero, Complex.real_smul, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero] using sub_smul_dslope expPhase 0 x

private theorem mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  simpa only [← Real.sinc_eq_dslope, smul_eq_mul, sub_zero, Real.sin_zero] using
    sub_smul_dslope Real.sin 0 x

private noncomputable def bandBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem bandBump_one {q : ℝ} (hq : |q| ≤ 1 / 16) : bandBump q = 1 := by
  apply bandBump.one_of_mem_closedBall
  simpa only [bandBump, Metric.mem_closedBall, Real.dist_eq, sub_zero] using hq

private theorem bandBump_zero {q : ℝ} (hq : 1 / 4 ≤ |q|) : bandBump q = 0 := by
  apply bandBump.zero_of_le_dist
  simpa only [bandBump, Real.dist_eq, sub_zero] using hq

private noncomputable def bandRatio (q : ℝ) : ℝ :=
  (bandBump q - bandBump (4 * q)) / q

private theorem contDiff_bandRatio (n : ℕ) : ContDiff ℝ n bandRatio := by
  have hB : ContDiff ℝ n (bandBump : ℝ → ℝ) := bandBump.contDiff
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q = 0
  · subst q
    have he : bandRatio =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
      have hn : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < 1 / 64 :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
      filter_upwards [hn] with t ht
      unfold bandRatio
      rw [bandBump_one (by linarith), bandBump_one, sub_self, zero_div]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq he
  · unfold bandRatio
    exact (hB.contDiffAt.sub ((hB.comp (contDiff_const.mul contDiff_id)).contDiffAt)).div
      contDiffAt_id hq

private noncomputable def scaledOmega (v : ℝ × (Fin 2 → ℝ)) : ℝ :=
  ∑ i, (v.2 i) ^ 2 * Real.sinc (v.1 * v.2 i / 2) ^ 2

private theorem scaledOmega_eq (a : ℝ) (p : Fin 2 → ℝ) :
    a ^ 2 * scaledOmega (a, p) = latticeOmega (a • p) := by
  rw [ scaledOmega, latticeOmega, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a ^ 2 * (p i ^ 2 * Real.sinc (a * p i / 2) ^ 2) =
    4 * Real.sin (a * p i / 2) ^ 2
  rw [← mul_sinc (a * p i / 2)]
  ring

private theorem contDiff_scaledOmega (n : ℕ) : ContDiff ℝ n scaledOmega := by
  unfold scaledOmega
  apply ContDiff.sum
  intro i _
  have h : ContDiff ℝ n (fun v : ℝ × (Fin 2 → ℝ) => v.2 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  exact (h.pow 2).mul (((contDiff_sinc.of_le le_top).comp
    ((contDiff_fst.mul h).div_const 2)).pow 2)

private noncomputable def phaseDot (p : Fin 2 → ℝ) (x : Lattice) : ℝ :=
  ∑ i, p i * (x i : ℝ)

private theorem phaseDot_smul (a : ℝ) (p : Fin 2 → ℝ) (x : Lattice) :
    phaseDot (a • p) x = a * phaseDot p x := by
  simp only [phaseDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem wave_phaseDot (p : Fin 2 → ℝ) (x : Lattice) :
    latticeWave (fun i => (p i : ℂ)) x = expPhase (phaseDot p x) := by
  unfold latticeWave expPhase phaseDot
  push_cast
  rfl

private theorem contDiff_phaseDot (n : ℕ) (x : Lattice) : ContDiff ℝ n (fun p => phaseDot p x) := by
  unfold phaseDot
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const

private noncomputable def scaledFactor (u : Fin 2 × Bool) (v : ℝ × (Fin 2 → ℝ)) : ℂ :=
  (phaseDot v.2 (signedStep u) : ℂ) * expSlope (v.1 * phaseDot v.2 (signedStep u))

private theorem scaledFactor_eq (u : Fin 2 × Bool) (a : ℝ) (p : Fin 2 → ℝ) :
    (a : ℂ) * scaledFactor u (a, p) =
      latticeWave (fun i => ((a • p) i : ℂ)) (signedStep u) - 1 := by
  rw [wave_phaseDot, phaseDot_smul, ← mul_expSlope]
  unfold scaledFactor
  push_cast
  ring

private theorem contDiff_scaledFactor (n : ℕ) (u : Fin 2 × Bool) :
    ContDiff ℝ n (scaledFactor u) := by
  have h := (contDiff_phaseDot n (signedStep u)).comp
    (contDiff_snd : ContDiff ℝ n (Prod.snd : ℝ × (Fin 2 → ℝ) → _))
  exact (Complex.ofRealCLM.contDiff.comp h).mul
    ((contDiff_expSlope.of_le le_top).comp (contDiff_fst.mul h))

private noncomputable def profile (us : List (Fin 2 × Bool)) (v : ℝ × (Fin 2 → ℝ)) : ℂ :=
  (bandRatio (scaledOmega v) : ℂ) * (us.map fun u => scaledFactor u v).prod

private theorem contDiff_profile (n : ℕ) (us : List (Fin 2 × Bool)) :
    ContDiff ℝ n (profile us) := by
  have h : ContDiff ℝ n (fun v : ℝ × (Fin 2 → ℝ) => (us.map fun u => scaledFactor u v).prod) := by
    induction us with
    | nil => exact contDiff_const
    | cons u us ih =>
      simpa only [List.map_cons, List.prod_cons] using (contDiff_scaledFactor n u).mul ih
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_bandRatio n).comp (contDiff_scaledOmega n)))
    |>.mul h

/-- A cutoff at scale `a` using the positive Laplacian symbol. -/
noncomputable def greenCutoff (a : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  bandBump (latticeOmega p / a ^ 2)

/-- The part of the differentiated multiplier between scales `a` and `a/2`. -/
@[expose] noncomputable def greenAnnulus (us : List (Fin 2 × Bool)) (a : ℝ)
    (p : Fin 2 → ℝ) : ℂ :=
  ((greenCutoff a p - greenCutoff (a / 2) p : ℝ) : ℂ) * differenceMultiplier us p

private theorem prod_scaledFactors (us : List (Fin 2 × Bool)) (a : ℝ) (p : Fin 2 → ℝ) :
    (a : ℂ) ^ us.length * (us.map fun u => scaledFactor u (a, p)).prod =
      (us.map fun u => latticeWave (fun i => ((a • p) i : ℂ)) (signedStep u) - 1).prod := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ, ← ih]
    rw [← scaledFactor_eq]
    ring

private theorem greenAnnulus_smul (us : List (Fin 2 × Bool)) {a : ℝ} (ha : 0 < a)
    (p : Fin 2 → ℝ) :
    greenAnnulus us a (a • p) = a ^ ((us.length : ℤ) - 2) • profile us (a, p) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h₁ : latticeOmega (a • p) / a ^ 2 = scaledOmega (a, p) := by
    rw [← scaledOmega_eq]
    field_simp
  have h₂ : latticeOmega (a • p) / (a / 2) ^ 2 = 4 * scaledOmega (a, p) := by
    rw [← scaledOmega_eq]
    field_simp
    ring
  unfold greenAnnulus greenCutoff
  rw [h₁, h₂]
  simp only [differenceMultiplier, ← prod_scaledFactors, ← scaledOmega_eq, profile, bandRatio,
    Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.real_smul, Complex.ofReal_zpow]
  rw [zpow_sub₀ ha', zpow_natCast, zpow_ofNat]
  by_cases hq : scaledOmega (a, p) = 0
  · simp [hq]
  · field_simp [Complex.ofReal_ne_zero.mpr hq]

private theorem greenAnnulus_eq_profile (us : List (Fin 2 × Bool)) {a : ℝ} (ha : 0 < a) :
    greenAnnulus us a = fun p => a ^ ((us.length : ℤ) - 2) • profile us (a, a⁻¹ • p) := by
  funext p
  have h := greenAnnulus_smul us ha (a⁻¹ • p)
  simpa only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] using h

private theorem contDiff_slice_profile (n : ℕ) (us : List (Fin 2 × Bool)) (a : ℝ) :
    ContDiff ℝ n (fun p => profile us (a, p)) :=
  (contDiff_profile n us).comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_greenAnnulus (n : ℕ) (us : List (Fin 2 × Bool)) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ n (greenAnnulus us a) := by
  rw [greenAnnulus_eq_profile us ha]
  have h : ContDiff ℝ n (fun p : Fin 2 → ℝ => a⁻¹ • p) :=
    (a⁻¹ • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).contDiff
  exact ((contDiff_slice_profile n us a).comp h).const_smul _

private theorem omega_gt_scale_outside {a : ℝ} (ha : 0 < a) (p : Fin 2 → ℝ)
    (hp : ∀ i, |p i| ≤ Real.pi) (hpa : 2 * a < ‖p‖) :
    a ^ 2 / 4 < latticeOmega p := by
  obtain ⟨i, hi⟩ : ∃ i, 2 * a < |p i| := by
    by_contra! h
    exact (not_le_of_gt hpa) ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
      fun i => by simpa only [Real.norm_eq_abs] using h i)
  have hsin := abs_le_pi_mul_sin_half (hp i)
  have h₁ : a / 2 < |Real.sin (p i / 2)| := by
    nlinarith only [hi, hsin, mul_le_mul_of_nonneg_right Real.pi_lt_four.le
      (abs_nonneg (Real.sin (p i / 2)))]
  have h₂ : (a / 2) ^ 2 < |Real.sin (p i / 2)| ^ 2 :=
    pow_lt_pow_left₀ h₁ (by positivity) (by decide)
  rw [sq_abs] at h₂
  have h₃ : 4 * Real.sin (p i / 2) ^ 2 ≤ latticeOmega p :=
    Finset.single_le_sum (f := fun j => 4 * Real.sin (p j / 2) ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith only [h₂, h₃, sq_nonneg a]

private theorem annulus_zero_of_large_omega (us : List (Fin 2 × Bool)) {a : ℝ}
    (ha : 0 < a) (p : Fin 2 → ℝ) (hp : a ^ 2 / 4 < latticeOmega p) :
    greenAnnulus us a p = 0 := by
  have h₁ : 1 / 4 ≤ latticeOmega p / a ^ 2 := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [hp])
  have h₂ : 1 / 4 ≤ latticeOmega p / (a / 2) ^ 2 := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [hp, sq_nonneg a])
  unfold greenAnnulus greenCutoff
  rw [bandBump_zero ((le_abs_self _).trans' h₁),
    bandBump_zero ((le_abs_self _).trans' h₂), sub_self, Complex.ofReal_zero, zero_mul]

theorem greenAnnulus_support (us : List (Fin 2 × Bool)) {a : ℝ} (ha : 0 < a)
    (p : Fin 2 → ℝ) (hp : ∀ i, |p i| ≤ Real.pi) (hpa : 2 * a < ‖p‖) :
    greenAnnulus us a p = 0 :=
  annulus_zero_of_large_omega us ha p (omega_gt_scale_outside ha p hp hpa)

private theorem annulus_iteratedFDeriv_zero (us : List (Fin 2 × Bool)) {a : ℝ}
    (ha : 0 < a) (p : Fin 2 → ℝ) (hp : a ^ 2 / 4 < latticeOmega p) (j : ℕ) :
    iteratedFDeriv ℝ j (greenAnnulus us a) p = 0 := by
  have hω : Continuous latticeOmega := by unfold latticeOmega; fun_prop
  have hp' : ∀ᶠ q in 𝓝 p, a ^ 2 / 4 < latticeOmega q :=
    continuousAt_const.eventually_lt hω.continuousAt hp
  have heq : greenAnnulus us a =ᶠ[𝓝 p] 0 :=
    hp'.mono (annulus_zero_of_large_omega us ha)
  rw [heq.iteratedFDeriv ℝ j |>.eq_of_nhds]
  simp

private theorem norm_iteratedFDeriv_slice_profile (j : ℕ)
    (us : List (Fin 2 × Bool)) (a : ℝ) (p : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ j (fun q => profile us (a, q)) p‖ ≤
      ‖iteratedFDeriv ℝ j (profile us) (a, p)‖ := by
  let L := ContinuousLinearMap.inr ℝ ℝ (Fin 2 → ℝ)
  let H (v : ℝ × (Fin 2 → ℝ)) := profile us ((a, 0) + v)
  have hcomp : (fun q => profile us (a, q)) = H ∘ L := by
    funext q
    change profile us (a, q) = profile us (a + 0, 0 + q)
    simp
  rw [hcomp]
  have hH : ContDiff ℝ j H := (contDiff_profile j us).comp (contDiff_const.add contDiff_id)
  rw [L.iteratedFDeriv_comp_right hH p le_rfl]
  have h := (iteratedFDeriv ℝ j H (L p)).norm_compContinuousLinearMap_le (fun _ => L)
  refine h.trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnorm : ‖L‖ ^ j ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ (Fin 2 → ℝ))
  refine (mul_le_of_le_one_right (norm_nonneg _) hnorm).trans ?_
  unfold H
  rw [iteratedFDeriv_comp_add_left]
  change ‖iteratedFDeriv ℝ j (profile us) (a + 0, 0 + p)‖ ≤ _
  simp

private theorem norm_iteratedFDeriv_greenAnnulus (j : ℕ) (us : List (Fin 2 × Bool))
    {a : ℝ} (ha : 0 < a) (p : Fin 2 → ℝ) :
    ‖iteratedFDeriv ℝ j (greenAnnulus us a) p‖ ≤
      a ^ ((us.length : ℤ) - 2 - (j : ℤ)) *
        ‖iteratedFDeriv ℝ j (profile us) (a, a⁻¹ • p)‖ := by
  rw [greenAnnulus_eq_profile us ha]
  let F (q : Fin 2 → ℝ) := profile us (a, q)
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := a⁻¹ • ContinuousLinearMap.id ℝ _
  have hF : ContDiff ℝ j F := contDiff_slice_profile j us a
  have hFL : ContDiff ℝ j (fun q => F (a⁻¹ • q)) := hF.comp L.contDiff
  rw [iteratedFDeriv_const_smul_apply' hFL.contDiffAt,
    congrFun (iteratedFDeriv_comp_const_smul a⁻¹ hF) p, norm_smul, norm_smul]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (zpow_pos ha _),
    abs_of_pos (pow_pos (inv_pos.mpr ha) _), ← mul_assoc, inv_pow, ← zpow_natCast a j, ← zpow_neg,
    ← zpow_add₀ ha.ne']
  simp only [sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_slice_profile j us a (a⁻¹ • p))
    (by positivity)

/-- The rescaled derivatives in the smooth annular estimate are bounded uniformly in scale. -/
theorem greenAnnulus_derivative_bounds (us : List (Fin 2 × Bool)) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ j ≤ N,
      ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) →
        ‖iteratedFDeriv ℝ j (greenAnnulus us a) p‖ ≤
          B * a ^ ((us.length : ℤ) - 2 - (j : ℤ)) := by
  classical
  let K : Set (ℝ × (Fin 2 → ℝ)) := Icc 0 1 ×ˢ Metric.closedBall 0 2
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hBd (j : Fin (N + 1)) :
      ∃ C : ℝ, ∀ v ∈ K, ‖iteratedFDeriv ℝ (j : ℕ) (profile us) v‖ ≤ C :=
    hK.exists_bound_of_continuousOn
      ((contDiff_profile (j : ℕ) us).continuous_iteratedFDeriv (by rfl)).continuousOn
  choose C hC using hBd
  let B : ℝ := 1 + ∑ j : Fin (N + 1), |C j|
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun a ha ha₁ j hj p hp => ?_⟩
  by_cases hpa : 2 * a < ‖p‖
  · rw [annulus_iteratedFDeriv_zero us ha p (omega_gt_scale_outside ha p hp hpa), norm_zero]
    positivity
  · have hm : (a, a⁻¹ • p) ∈ K := by
      refine ⟨⟨ha.le, ha₁⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div, div_le_iff₀ ha]
      exact le_of_not_gt hpa
    let i : Fin (N + 1) := ⟨j, by omega⟩
    have hCi : C i ≤ B := by
      have h := Finset.single_le_sum (f := fun l : Fin (N + 1) => |C l|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ i)
      have hn := le_abs_self (C i)
      dsimp [B]
      linarith only [h, hn]
    refine (norm_iteratedFDeriv_greenAnnulus j us ha p).trans ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left ((hC i _ hm).trans hCi) (by positivity)

private theorem latticeOmega_periodic (i : Fin 2) (p : Fin 2 → ℝ) :
    latticeOmega (Function.update p i (p i + 2 * Real.pi)) = latticeOmega p := by
  unfold latticeOmega
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j = i
  · subst j
    rw [Function.update_self, add_div, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      Real.sin_add_pi, neg_sq]
  · rw [Function.update_of_ne hji]

private theorem latticeWave_periodic_real (i : Fin 2) (p : Fin 2 → ℝ) (z : Lattice) :
    latticeWave (fun j => (Function.update p i (p i + 2 * Real.pi) j : ℂ)) z =
      latticeWave (fun j => (p j : ℂ)) z := by
  rw [wave_phaseDot, wave_phaseDot]
  have h : phaseDot (Function.update p i (p i + 2 * Real.pi)) z =
      phaseDot p z + 2 * Real.pi * (z i : ℝ) := by
    fin_cases i
    · simp [phaseDot, Fin.sum_univ_two, Function.update]
      ring
    · simp [phaseDot, Fin.sum_univ_two, Function.update]
      ring
  rw [h, expPhase, expPhase]
  push_cast
  rw [mul_add, Complex.exp_add,
    show Complex.I * (2 * (Real.pi : ℂ) * (z i : ℂ)) =
      (z i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem differenceMultiplier_periodic (us : List (Fin 2 × Bool))
    (i : Fin 2) (p : Fin 2 → ℝ) :
    differenceMultiplier us (Function.update p i (p i + 2 * Real.pi)) =
      differenceMultiplier us p := by
  simp only [differenceMultiplier, latticeOmega_periodic, latticeWave_periodic_real]

theorem greenAnnulus_periodic (us : List (Fin 2 × Bool)) (a : ℝ) (i : Fin 2) (p : Fin 2 → ℝ) :
    greenAnnulus us a (Function.update p i (p i + 2 * Real.pi)) = greenAnnulus us a p := by
  simp only [greenAnnulus, greenCutoff, latticeOmega_periodic, differenceMultiplier_periodic]

/-- The smooth part of the differentiated Green multiplier outside the initial cutoff. -/
@[expose] noncomputable def greenExterior (us : List (Fin 2 × Bool)) (p : Fin 2 → ℝ) : ℂ :=
  ((1 - greenCutoff 1 p : ℝ) : ℂ) * differenceMultiplier us p

private noncomputable def exteriorRatio (q : ℝ) : ℝ := (1 - bandBump q) / q

private theorem contDiff_exteriorRatio (n : ℕ) : ContDiff ℝ n exteriorRatio := by
  have hB : ContDiff ℝ n (bandBump : ℝ → ℝ) := bandBump.contDiff
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hq : q = 0
  · subst q
    have he : exteriorRatio =ᶠ[𝓝 (0 : ℝ)] (fun _ => 0) := by
      have hn : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| < 1 / 16 :=
        continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
      filter_upwards [hn] with t ht
      rw [exteriorRatio, bandBump_one ht.le, sub_self, zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · unfold exteriorRatio
    exact (contDiffAt_const.sub hB.contDiffAt).div contDiffAt_id hq

theorem contDiff_greenExterior (n : ℕ) (us : List (Fin 2 × Bool)) :
    ContDiff ℝ n (greenExterior us) := by
  have hω : ContDiff ℝ n latticeOmega := by
    unfold latticeOmega
    fun_prop
  have hProd : ContDiff ℝ n (fun p : Fin 2 → ℝ =>
      (us.map fun u => latticeWave (fun i => (p i : ℂ)) (signedStep u) - 1).prod) := by
    induction us with
    | nil => exact contDiff_const
    | cons u us ih =>
      have hW : ContDiff ℝ n (fun p : Fin 2 → ℝ =>
          latticeWave (fun i => (p i : ℂ)) (signedStep u)) := by
        simp only [wave_phaseDot, expPhase]
        exact ((contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (contDiff_phaseDot n (signedStep u)))).cexp)
      simpa only [List.map_cons, List.prod_cons] using (hW.sub contDiff_const).mul ih
  have hEq : greenExterior us = fun p => (exteriorRatio (latticeOmega p) : ℂ) *
      (us.map fun u => latticeWave (fun i => (p i : ℂ)) (signedStep u) - 1).prod := by
    funext p
    simp [greenExterior, greenCutoff, differenceMultiplier, exteriorRatio, div_eq_mul_inv,
      mul_assoc, mul_comm]
  rw [hEq]
  exact (Complex.ofRealCLM.contDiff.comp ((contDiff_exteriorRatio n).comp hω)).mul hProd

theorem greenExterior_periodic (us : List (Fin 2 × Bool)) (i : Fin 2) (p : Fin 2 → ℝ) :
    greenExterior us (Function.update p i (p i + 2 * Real.pi)) = greenExterior us p := by
  simp only [greenExterior, greenCutoff, latticeOmega_periodic, differenceMultiplier_periodic]

/-- The dyadic scales of the smooth multiplier decomposition. -/
@[expose] noncomputable def greenScale (j : ℕ) : ℝ := (1 / 2) ^ j

theorem greenScale_pos (j : ℕ) : 0 < greenScale j := by unfold greenScale; positivity

theorem greenScale_le_one (j : ℕ) : greenScale j ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

private theorem greenScale_succ (j : ℕ) : greenScale (j + 1) = greenScale j / 2 := by
  rw [greenScale, pow_succ, ← greenScale, mul_one_div]

private theorem greenCutoff_eventually_zero (p : Fin 2 → ℝ) (hω : 0 < latticeOmega p) :
    ∀ᶠ j in Filter.atTop, greenCutoff (greenScale j) p = 0 := by
  have h : Filter.Tendsto (fun j => greenScale j ^ 2) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [greenScale, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).pow 2
  have ht : ∀ᶠ j in Filter.atTop, greenScale j ^ 2 < 4 * latticeOmega p :=
    h.eventually_lt (g := fun _ => 4 * latticeOmega p) tendsto_const_nhds (by positivity)
  filter_upwards [ht] with j hj
  apply bandBump_zero
  refine (le_abs_self _).trans' ((le_div_iff₀ (pow_pos (greenScale_pos j) 2)).mpr ?_)
  linarith only [hj]

/-- At each frequency the annular contributions telescope to the cutoff multiplier. -/
theorem hasSum_greenAnnulus (us : List (Fin 2 × Bool)) (p : Fin 2 → ℝ) :
    HasSum (fun j => greenAnnulus us (greenScale j) p)
      (differenceMultiplier us p - greenExterior us p) := by
  by_cases hω : latticeOmega p = 0
  · simp [differenceMultiplier, hω, greenExterior, greenAnnulus]
  · have hω₀ : 0 < latticeOmega p :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (Ne.symm hω)
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (greenCutoff_eventually_zero p hω₀)
    let f (j : ℕ) := (greenCutoff (greenScale j) p : ℂ) * differenceMultiplier us p
    have hf (j : ℕ) : greenAnnulus us (greenScale j) p = f j - f (j + 1) := by
      simp only [f, greenAnnulus, greenScale_succ, Complex.ofReal_sub, sub_mul]
    have hz (j : ℕ) (hj : j ∉ Finset.range n) : greenAnnulus us (greenScale j) p = 0 := by
      have hj' : n ≤ j := by simpa only [Finset.mem_range, not_lt] using hj
      rw [hf, show f j = 0 by simp [f, hn j hj'],
        show f (j + 1) = 0 by simp [f, hn (j + 1) (by omega)], sub_self]
    have hsum : (∑ j ∈ Finset.range n, greenAnnulus us (greenScale j) p) =
        differenceMultiplier us p - greenExterior us p := by
      simp_rw [hf]
      rw [Finset.sum_range_sub', show f n = 0 by simp [f, hn n le_rfl], sub_zero]
      simp only [f, greenScale, pow_zero, greenExterior, Complex.ofReal_sub,
        Complex.ofReal_one, sub_mul, one_mul]
      ring
    exact hsum ▸ hasSum_sum_of_ne_finset_zero hz

end SigmaModel.Bg.GreenBounds
