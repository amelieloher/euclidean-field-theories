module

public import SigmaModel.Statements.JoinCont.PathAssembly
public import SigmaModel.Statements.JoinCont.Variation
public import SigmaModel.Statements.Join.Cutoff

/-! # A5 and C2 drift, P2:L4162–4171
The energy, trace and time-weighted means from the Taylor estimates.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace SigmaModel

namespace JoinContMean

theorem polar_norm (ρ θ : ℝ) : ‖joinPolar ρ θ‖ = Real.exp ρ := by
  simp [joinPolar, norm_smul, EuclideanSpace.norm_eq]

theorem polar_cont (ρ : ℝ) : ContDiff ℝ 2 (joinPolar ρ) := by
  rw [contDiff_euclidean]
  intro i; fin_cases i <;> simp [joinPolar] <;> fun_prop

theorem angular_cont {R ρ : ℝ} (hρ : Real.exp ρ < R + 2) {v : JoinContField}
    (hv : JoinContRegular R v) : Continuous (joinAngularDeriv v ρ) := by
  have h : ContDiff ℝ 2 (fun t => v (joinPolar ρ t)) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have : joinPolar ρ t ∈ joinContRegion R := by
      simp only [joinContRegion, Metric.mem_ball, dist_zero_right, polar_norm]; exact hρ
    exact (hv.1.contDiffAt (Metric.isOpen_ball.mem_nhds this)).comp t (polar_cont ρ).contDiffAt
  exact h.continuous_deriv (by norm_num)

theorem mean_add (f g : Fin 3 → ℝ → ℝ) (ε : ℝ) :
    joinMean (fun a τ => f a τ + g a τ) ε = joinMean f ε + joinMean g ε := by
  simp only [joinMean, Finset.sum_add_distrib]; ring

theorem mean_mul (k : ℝ) (f : Fin 3 → ℝ → ℝ) (ε : ℝ) :
    joinMean (fun a τ => k * f a τ) ε = k * joinMean f ε := by
  simp only [joinMean, ← mul_add, ← Finset.mul_sum]; ring

theorem mean_const (k : ℝ) (ε : ℝ) : joinMean (fun _ _ => k) ε = k := by
  simp [joinMean]; ring

theorem mean_integral {S : Set E2} (g : Fin 3 → ℝ → E2 → ℝ) (ε : ℝ)
    (h : ∀ a τ, IntegrableOn (g a τ) S) :
    joinMean (fun a τ => ∫ x in S, g a τ x) ε = ∫ x in S, joinMean (fun a τ => g a τ x) ε := by
  simp only [joinMean, Fin.sum_univ_three]
  rw [integral_div]
  congr 1
  have i := fun a => (h a ε).add (h a (-ε))
  refine Eq.symm ((integral_add ((i 0).add (i 1)) (i 2)).trans ?_)
  refine (congrArg₂ (· + ·) (integral_add (i 0) (i 1)) (integral_add (h 2 ε) (h 2 (-ε)))).trans ?_
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (integral_add (h 0 ε) (h 0 (-ε)))
    (integral_add (h 1 ε) (h 1 (-ε)))) rfl

theorem weight_meas (T : ℝ) : Measurable fun χ : ℝ => joinTimeWeight χ T := by
  unfold joinTimeWeight
  exact Measurable.ite (measurableSet_eq) measurable_const (by fun_prop)

theorem weight_bd (χ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ joinTimeWeight χ T ∧ joinTimeWeight χ T ≤ T := by
  unfold joinTimeWeight
  split_ifs with h
  · exact ⟨hT, le_rfl⟩
  · have hp : 0 < χ ^ 2 := by positivity
    have h1 : Real.exp (-χ ^ 2 * T) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    refine ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).2 ?_⟩
    linarith [Real.add_one_le_exp (-χ ^ 2 * T)]

theorem defect_nn {c : Sph 3} {w : Amb 3} (hw : ‖w‖ = 1) :
    0 ≤ joinDefect c w ∧ joinDefect c w ≤ 2 := by
  have hx : ‖(c : Amb 3)‖ = 1 := by simp
  have := abs_real_inner_le_norm (c : Amb 3) w
  rw [hx, hw, one_mul, abs_le] at this
  unfold joinDefect joinBond
  constructor <;> linarith [this.1, this.2]

theorem defect_contOn {R : ℝ} {v : JoinContField} (hv : JoinContRegular R v) (c : Sph 3) (η : ℝ) :
    ContinuousOn (fun x => Real.sqrt (joinDefect c (v x) + η)) (joinContRegion R) := by
  unfold joinDefect joinBond
  exact Real.continuous_sqrt.comp_continuousOn
    ((continuousOn_const.sub (continuousOn_const.inner hv.1.continuousOn)).add continuousOn_const)

/-- integrability of the density term -/
theorem dens_int {R T η k : ℝ} (hT : 0 ≤ T) {v : JoinContField} (hv : JoinContRegular R v)
    (c : Sph 3) {χ : E2 → ℝ} (hχ : ContDiff ℝ 2 χ) :
    IntegrableOn (fun x => k * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) T *
      Real.sqrt (joinDefect c (v x) + η)) (joinContDisk R) := by
  have hsub : joinContDisk R ⊆ joinContRegion R := Metric.closedBall_subset_ball (by linarith)
  have hd : Continuous fun x => ‖fderiv ℝ χ x‖ ^ 2 :=
    (hχ.continuous_fderiv (by norm_num)).norm.pow 2
  have h1 : IntegrableOn (fun x => k * ‖fderiv ℝ χ x‖ ^ 2 * Real.sqrt (joinDefect c (v x) + η))
      (joinContDisk R) := ((continuousOn_const.mul hd.continuousOn).mul
        ((defect_contOn hv c η).mono hsub)).integrableOn_compact (isCompact_closedBall _ _)
  have h2 : AEStronglyMeasurable (fun x => joinTimeWeight (χ x) T)
      (volume.restrict (joinContDisk R)) :=
    ((weight_meas T).comp hχ.continuous.measurable).aestronglyMeasurable
  refine (h1.bdd_mul (c := T) h2 (ae_of_all _ fun x => ?_)).congr (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (weight_bd _ hT).1]; exact (weight_bd _ hT).2
  · ring

theorem joinContWeightMean_of_parts (h1 : JoinDefectVariation.Stmt) (h2 : JoinStepTaylor.Stmt)
    (h3 : JoinTimeWeight.Stmt) : JoinContWeightMean.Stmt := by
  obtain ⟨-, -, -, -, h2⟩ := h2
  intro t η ht hη hη1
  obtain ⟨C, hC, h2⟩ := h2 η hη
  refine ⟨t * C + 2, by positivity, ?_⟩
  intro c w χ hχ T hT ε hε hεT
  obtain ⟨s0, s2, -, -, h1⟩ := h1 c w χ hχ
  have h1 := h1 η hη
  have h2 := h2 c w χ hχ ε hε
  simp only at h1 h2 ⊢
  set f := Real.sqrt (joinDefect c w + η) with hf
  set S := joinSecond (fun a τ => Real.sqrt (joinDefect c (joinCurve c w a χ τ) + η))
  set m := joinMean (fun a τ => Real.sqrt (joinDefect c (joinCurve c w a χ τ) + η)) ε
  set h := ε ^ 2 / 6 with hh
  have hh0 : 0 ≤ h := by positivity
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.1 hε.2
  have e3 : 0 ≤ ε ^ 3 := by have := hε.1; positivity
  have hh1 : h ≤ 1 / 6 := by rw [hh]; linarith
  have hh2 : h ^ 2 ≤ ε ^ 3 := by
    rw [hh]; nlinarith [mul_le_mul_of_nonneg_left hε.2 e3, hε.1]
  have f0 : 0 ≤ f := Real.sqrt_nonneg _
  have f2 : f ≤ 2 := by rw [hf, Real.sqrt_le_left (by norm_num)]; linarith
  have q0 := Real.sqrt_nonneg η
  have χ2 : χ ^ 2 ≤ 1 := pow_le_one₀ hχ.1 hχ.2
  have χ0 : 0 ≤ χ ^ 2 := by positivity
  -- the weight
  set w0 := joinTimeWeight χ (T - h) with hw0
  set w1 := joinTimeWeight χ T with hw1
  have hTh : 0 ≤ T - h := by linarith
  obtain ⟨a1, a2, a3, -, -⟩ := h3 χ (T - h) hTh
  have a2' : w0 ≤ t := a2.trans (by linarith [hT.2])
  have a4 : χ ^ 2 * w0 ≤ 1 := by
    by_cases hz : χ = 0
    · simp [hz]
    · calc χ ^ 2 * w0 ≤ χ ^ 2 * (χ ^ 2)⁻¹ := by gcongr; exact a3 hz
        _ = 1 := by field_simp
  have a5 : w0 ≤ w1 - h * (1 - χ ^ 2 * w1) := by
    by_cases hz : χ = 0
    · simp [hw0, hw1, joinTimeWeight, hz]
    · have hp : 0 < χ ^ 2 := by positivity
      have e : ∀ T, χ ^ 2 * joinTimeWeight χ T = 1 - Real.exp (-χ ^ 2 * T) := fun T => by
        simp only [joinTimeWeight, hz, ite_false]; field_simp
      have x1 := e T
      have x2 := e (T - h)
      have x3 : Real.exp (-χ ^ 2 * (T - h)) = Real.exp (-χ ^ 2 * T) * Real.exp (χ ^ 2 * h) := by
        rw [← Real.exp_add]; ring_nf
      have x4 := Real.add_one_le_exp (χ ^ 2 * h)
      have x5 := Real.exp_pos (-χ ^ 2 * T)
      have : χ ^ 2 * w0 ≤ χ ^ 2 * (w1 - h * (1 - χ ^ 2 * w1)) := by
        rw [mul_sub, hw0, hw1, x2, ← mul_assoc, x1, x3]
        nlinarith [mul_le_mul_of_nonneg_left x4 x5.le]
      exact le_of_mul_le_mul_left this hp
  have m1 : m ≤ f + h * (-χ ^ 2 * f + 2 * χ ^ 2 * Real.sqrt η) + C * ε ^ 3 := by
    have := (abs_le.1 h2).2
    have := mul_le_mul_of_nonneg_left h1 hh0
    linarith
  have g1 : 0 ≤ (1 - h * χ ^ 2) * f := by
    refine mul_nonneg ?_ f0
    nlinarith
  calc w0 * m ≤ w0 * (f + h * (-χ ^ 2 * f + 2 * χ ^ 2 * Real.sqrt η) + C * ε ^ 3) := by gcongr
    _ = w0 * ((1 - h * χ ^ 2) * f) + 2 * h * Real.sqrt η * (χ ^ 2 * w0) +
        w0 * (C * ε ^ 3) := by ring
    _ ≤ (w1 - h * (1 - χ ^ 2 * w1)) * ((1 - h * χ ^ 2) * f) + 2 * h * Real.sqrt η * 1 +
        t * (C * ε ^ 3) := by gcongr
    _ = w1 * f - h * f + 2 * h * Real.sqrt η + t * C * ε ^ 3 +
        h ^ 2 * (χ ^ 2 * (1 - χ ^ 2 * w1)) * f := by
        ring
    _ ≤ w1 * f - h * f + ε ^ 2 / 3 * Real.sqrt η + (t * C + 2) * ε ^ 3 := by
        have y1 : χ ^ 2 * (1 - χ ^ 2 * w1) ≤ 1 := by
          have : 0 ≤ w1 := (h3 χ T hT.1).1
          have : 1 - χ ^ 2 * w1 ≤ 1 := by nlinarith
          calc χ ^ 2 * (1 - χ ^ 2 * w1) ≤ χ ^ 2 * 1 := by gcongr
            _ ≤ 1 := by linarith
        have y2 : h ^ 2 * (χ ^ 2 * (1 - χ ^ 2 * w1)) * f ≤ ε ^ 3 * 1 * 2 := by
          have : h ^ 2 * (χ ^ 2 * (1 - χ ^ 2 * w1)) ≤ ε ^ 3 * 1 := by
            calc _ ≤ h ^ 2 * 1 := by gcongr
              _ ≤ _ := by gcongr
          calc _ ≤ ε ^ 3 * 1 * f := by gcongr
            _ ≤ _ := by gcongr
        have y3 : ε ^ 2 / 3 = 2 * h := by rw [hh]; ring
        rw [y3]; linarith

/-- the operator norm of a linear functional on the plane in coordinates -/
theorem dual_norm_sq (L : E2 →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = ∑ i : Fin 2, (L (EuclideanSpace.single i 1)) ^ 2 := by
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ E2).surjective L
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [EuclideanSpace.inner_single_right]

theorem second_half (f : Fin 3 → ℝ → ℝ) :
    joinSecond (fun a τ => f a τ / 2) = joinSecond f / 2 := by
  simp only [joinSecond, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : deriv (fun τ => f a τ / 2) = fun τ => deriv (f a) τ / 2 := by
    funext τ; exact deriv_div_const _
  rw [this]; exact deriv_div_const _

theorem sigma_bd {σ : ℝ} (h0 : 0 ≤ σ) (h2 : σ ≤ 2) :
    2 * σ + σ ^ 2 ≤ 4 * Real.sqrt 2 * Real.sqrt σ := by
  have a := Real.sq_sqrt h0
  have b : Real.sqrt σ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h2
  have c := Real.sqrt_nonneg σ
  have : σ ≤ Real.sqrt 2 * Real.sqrt σ := by nlinarith
  nlinarith

theorem joinContEnergyMean_of_parts (hs : JoinContStepRegular.Stmt) (hV : JoinContVariation.Stmt)
    (hT : JoinContTaylor.Stmt) : JoinContEnergyMean.Stmt := by
  obtain ⟨_, _, hs⟩ := hs
  obtain ⟨C, hC, hT⟩ := hT
  refine ⟨C, hC, ?_⟩
  intro R v hv c χ hχ hχ01 S mS hS X
  have hsub : S ⊆ joinContRegion R := hS.trans (Metric.closedBall_subset_ball (by linarith))
  have hreg : ∀ a τ, JoinContRegular R (joinContStep v c χ a τ) := fun a τ =>
    (hs R v hv c χ hχ hχ01 a).2.1 τ
  have iS : ∀ a τ, IntegrableOn (insertionEnergyDensity (joinContStep v c χ a τ)) S := fun a τ =>
    joinCont_density_int (by linarith) (hreg a τ) hS
  have iv : IntegrableOn (insertionEnergyDensity v) S := joinCont_density_int (by linarith) hv hS
  have hd : Continuous fun x => ‖fderiv ℝ χ x‖ ^ 2 :=
    (hχ.continuous_fderiv (by norm_num)).norm.pow 2
  have iX : IntegrableOn (fun x => ‖fderiv ℝ χ x‖ ^ 2) S :=
    (hd.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E2) R)).mono_set hS
  have iσ : IntegrableOn (fun x => 4 * Real.sqrt 2 * ‖fderiv ℝ χ x‖ ^ 2 *
      Real.sqrt (joinDefect c (v x))) S := by
    have h := ((continuousOn_const (c := 4 * Real.sqrt 2)).mul hd.continuousOn).mul
      ((defect_contOn hv c 0).mono (Metric.closedBall_subset_ball (x := 0) (ε₁ := R)
        (by linarith)))
    simp only [add_zero] at h
    exact (h.integrableOn_compact (μ := volume) (isCompact_closedBall (0 : E2) R)).mono_set hS
  -- pointwise facts
  have pt : ∀ x ∈ S, ∀ ε ∈ Icc (0 : ℝ) 1,
      joinMean (fun a τ => insertionEnergyDensity (joinContStep v c χ a τ) x) ε ≤
        insertionEnergyDensity v x + ε ^ 2 / 6 * (4 * Real.sqrt 2 * ‖fderiv ℝ χ x‖ ^ 2 *
          Real.sqrt (joinDefect c (v x))) +
        C * ε ^ 3 * (insertionEnergyDensity v x + ‖fderiv ℝ χ x‖ ^ 2) := by
    intro x hx ε hε
    have t := fun i : Fin 2 => (abs_le.1 ((hT R v hv c χ hχ hχ01 x (hsub hx)
      (EuclideanSpace.single i 1)).1 ε hε)).2
    have w := fun i : Fin 2 => (hV R v hv c χ hχ hχ01 x (hsub hx) (EuclideanSpace.single i 1)).1
    simp only [second_half] at w
    have n := dual_norm_sq (fderiv ℝ χ x)
    have σ := defect_nn (c := c) (hv.2 x (hsub hx))
    have sb := sigma_bd σ.1 σ.2
    have e3 : 0 ≤ C * ε ^ 3 := by have := hε.1; positivity
    have w0 := w 0; have w1 := w 1; have t0 := t 0; have t1 := t 1
    simp only [Fin.sum_univ_two] at n
    have mm : joinMean (fun a τ => insertionEnergyDensity (joinContStep v c χ a τ) x) ε =
        (joinMean (fun a τ => ‖fderiv ℝ (joinContStep v c χ a τ) x
          (EuclideanSpace.single 0 1)‖ ^ 2) ε +
        joinMean (fun a τ => ‖fderiv ℝ (joinContStep v c χ a τ) x
          (EuclideanSpace.single 1 1)‖ ^ 2) ε)
          / 2 := by
      simp only [joinMean, insertionEnergyDensity, Fin.sum_univ_two, Fin.sum_univ_three]; ring
    have dv : insertionEnergyDensity v x = (‖fderiv ℝ v x (EuclideanSpace.single 0 1)‖ ^ 2 +
        ‖fderiv ℝ v x (EuclideanSpace.single 1 1)‖ ^ 2) / 2 := by
      simp only [insertionEnergyDensity, Fin.sum_univ_two]
    have sb' := mul_le_mul_of_nonneg_left sb (show 0 ≤ ε ^ 2 / 6 * ‖fderiv ℝ χ x‖ ^ 2 by positivity)
    have n0 : 0 ≤ C * ε ^ 3 * ‖fderiv ℝ χ x‖ ^ 2 := by positivity
    rw [mm, dv]
    rw [n] at sb' n0 ⊢
    set s := joinDefect c (v x)
    have k0 : ε ^ 2 / 6 * _ = ε ^ 2 / 6 * _ := congrArg (fun z => ε ^ 2 / 6 * z) w0
    have k1 : ε ^ 2 / 6 * _ = ε ^ 2 / 6 * _ := congrArg (fun z => ε ^ 2 / 6 * z) w1
    linarith
  have pl : ∀ x ∈ S, ∀ a, ∀ τ ∈ Icc (-1 : ℝ) 1,
      ‖insertionEnergyDensity (joinContStep v c χ a τ) x - insertionEnergyDensity v x‖ ≤
        C * |τ| * (insertionEnergyDensity v x + ‖fderiv ℝ χ x‖ ^ 2) := by
    intro x hx a τ hτ
    have t := fun i : Fin 2 => abs_le.1 ((hT R v hv c χ hχ hχ01 x (hsub hx)
      (EuclideanSpace.single i 1)).2.1 a τ hτ)
    have t0 := t 0; have t1 := t 1
    have n := dual_norm_sq (fderiv ℝ χ x)
    simp only [Fin.sum_univ_two] at n
    have n0 : 0 ≤ C * |τ| * ‖fderiv ℝ χ x‖ ^ 2 := by positivity
    rw [n] at n0
    rw [Real.norm_eq_abs, abs_le, n]
    unfold insertionEnergyDensity
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    constructor <;> linarith [t0.1, t0.2, t1.1, t1.2]
  refine ⟨fun ε hε => ?_, fun a τ hτ => ?_⟩
  · unfold joinContEnergy
    rw [mean_integral _ ε iS]
    have iM : IntegrableOn (fun x => joinMean (fun a τ =>
        insertionEnergyDensity (joinContStep v c χ a τ) x) ε) S := by
      unfold joinMean
      exact (integrable_finsetSum _ fun a _ => (iS a ε).add (iS a (-ε))).div_const _
    refine (setIntegral_mono_on iM ((iv.add (iσ.const_mul (ε ^ 2 / 6))).add
      ((iv.add iX).const_mul (C * ε ^ 3))) mS fun x hx => pt x hx ε hε).trans (le_of_eq ?_)
    refine (integral_add (iv.add (iσ.const_mul _)) ((iv.add iX).const_mul _)).trans ?_
    refine (congrArg₂ (· + ·) (integral_add iv (iσ.const_mul _)) rfl).trans ?_
    show _ + _ + _ = _
    rw [integral_const_mul, integral_const_mul]
    refine congrArg₂ (· + ·) rfl (congrArg _ (integral_add iv iX))
  · unfold joinContEnergy
    rw [← integral_sub (iS a τ) iv, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((iv.add iX).const_mul (C * |τ|))
      ((ae_restrict_iff' mS).2 (ae_of_all _ fun x hx => pl x hx a τ hτ))).trans (le_of_eq ?_)
    rw [integral_const_mul]
    exact congrArg _ (integral_add iv iX)

theorem angular_eq {R ρ : ℝ} (hρ : Real.exp ρ < R + 2) {v : JoinContField}
    (hv : JoinContRegular R v) (θ : ℝ) :
    joinAngularDeriv v ρ θ = fderiv ℝ v (joinPolar ρ θ) (deriv (joinPolar ρ) θ) := by
  have hr : joinPolar ρ θ ∈ joinContRegion R := by
    simp only [joinContRegion, Metric.mem_ball, dist_zero_right, polar_norm]; exact hρ
  have h1 : HasDerivAt (joinPolar ρ) (deriv (joinPolar ρ) θ) θ :=
    ((polar_cont ρ).differentiable (by norm_num) θ).hasDerivAt
  have h2 : HasFDerivAt v (fderiv ℝ v (joinPolar ρ θ)) (joinPolar ρ θ) :=
    ((hv.1.differentiableOn (by norm_num) _ hr).differentiableAt
      (Metric.isOpen_ball.mem_nhds hr)).hasFDerivAt
  exact (h2.comp_hasDerivAt θ h1).deriv

theorem mean_interval (g : Fin 3 → ℝ → ℝ → ℝ) (ε L : ℝ) (h : ∀ a τ, Continuous (g a τ)) :
    joinMean (fun a τ => ∫ θ in (0 : ℝ)..L, g a τ θ) ε =
      ∫ θ in (0 : ℝ)..L, joinMean (fun a τ => g a τ θ) ε := by
  simp only [joinMean, Fin.sum_univ_three]
  rw [intervalIntegral.integral_div]
  congr 1
  have i := fun a τ => (h a τ).intervalIntegrable (μ := volume) 0 L
  have j := fun a => (i a ε).add (i a (-ε))
  refine Eq.symm ((intervalIntegral.integral_add ((j 0).add (j 1)) (j 2)).trans ?_)
  refine (congrArg₂ (· + ·) (intervalIntegral.integral_add (j 0) (j 1))
    (intervalIntegral.integral_add (i 2 ε) (i 2 (-ε)))).trans ?_
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (intervalIntegral.integral_add (i 0 ε) (i 0 (-ε)))
    (intervalIntegral.integral_add (i 1 ε) (i 1 (-ε)))) rfl

theorem joinContTraceMean_of_parts (hs : JoinContStepRegular.Stmt) (hV : JoinContVariation.Stmt)
    (hT : JoinContTaylor.Stmt) (hD : JoinDefectVariation.Stmt) (hJ : JoinStepTaylor.Stmt) :
    JoinContTraceMean.Stmt := by
  obtain ⟨_, _, hs⟩ := hs
  obtain ⟨C, hC, hT⟩ := hT
  obtain ⟨_, _, _, _, hJ⟩ := hJ
  intro η hη hη1
  obtain ⟨D, hD0, hJ⟩ := hJ η hη
  have hπ := Real.pi_pos
  have hp' : 0 ≤ 2 * Real.pi * (C + D) := by positivity
  refine ⟨1 + C + 2 * Real.pi * (C + D), by linarith, ?_⟩
  set C' := 1 + C + 2 * Real.pi * (C + D) with hC'
  have hp : 0 ≤ 2 * Real.pi * (C + D) := by positivity
  have hC'1 : 1 ≤ C' := by linarith
  have hCC : C ≤ C' := by linarith
  intro R ρ hρ v hv c χ hχ hχ01 hc ε hε
  have hreg : ∀ a τ, JoinContRegular R (joinContStep v c χ a τ) := fun a τ =>
    (hs R v hv c χ hχ hχ01 a).2.1 τ
  have hr : ∀ θ, joinPolar ρ θ ∈ joinContRegion R := fun θ => by
    simp only [joinContRegion, Metric.mem_ball, dist_zero_right, polar_norm]; exact hρ
  have hε1 : ε ≤ 1 := hε.2.trans (by rw [div_le_one (by linarith)]; exact hC'1)
  have hε2 : ε ≤ 1 / C := hε.2.trans (one_div_le_one_div_of_le hC hCC)
  have e3 : 0 ≤ ε ^ 3 := by have := hε.1; positivity
  have h0 : 0 ≤ ε ^ 2 / 6 := by positivity
  have cont : ∀ {w : JoinContField}, JoinContRegular R w → Continuous fun θ =>
      ‖joinAngularDeriv w ρ θ‖ ^ 2 := fun hw => (angular_cont hρ hw).norm.pow 2
  have T1 := fun θ => hT R v hv c χ hχ hχ01 _ (hr θ) (deriv (joinPolar ρ) θ)
  have V1 := fun θ => hV R v hv c χ hχ hχ01 _ (hr θ) (deriv (joinPolar ρ) θ)
  simp only [(hc _).1, (hc _).2, zero_apply, ← angular_eq hρ hv,
    ← fun a τ θ => angular_eq hρ (hreg a τ) θ, forall_const, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, zero_mul] at T1 V1
  have trdef : joinTraceEnergy v ρ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖joinAngularDeriv v ρ θ‖ ^ 2 := rfl
  have tr0 : 0 ≤ joinTraceEnergy v ρ :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
  constructor
  · show joinMean (fun a τ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖joinAngularDeriv (joinContStep v c χ a τ) ρ θ‖ ^ 2) ε ≤ _
    rw [mean_interval _ _ _ fun a τ => cont (hreg a τ), trdef,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity) (Continuous.intervalIntegrable ?_ _ _)
      ((continuous_const.mul (cont hv)).intervalIntegrable _ _) fun θ _ => ?_
    · simp only [joinMean, Fin.sum_univ_three]
      have := fun a τ => cont (hreg a τ)
      exact ((((this 0 _).add (this 0 _)).add ((this 1 _).add (this 1 _))).add
        ((this 2 _).add (this 2 _))).div_const _
    · have t := (abs_le.1 ((T1 θ).1 ε ⟨hε.1, hε1⟩)).2
      rw [(V1 θ).2.1, mul_zero, sub_zero] at t
      have : C * ε ^ 3 * ‖joinAngularDeriv v ρ θ‖ ^ 2 ≤
          C' * ε ^ 3 * ‖joinAngularDeriv v ρ θ‖ ^ 2 := by
        gcongr
      linarith
  · have ci : ∀ {w : JoinContField}, JoinContRegular R w → Continuous fun θ =>
        Real.sqrt (‖joinAngularDeriv w ρ θ‖ ^ 2 + η) +
          Real.sqrt (joinDefect c (w (joinPolar ρ θ)) + η) := fun hw =>
      (((cont hw).add (continuous_const (y := η))).sqrt).add
        ((defect_contOn hw c η).comp_continuous (polar_cont ρ).continuous hr)
    show joinMean (fun a τ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Real.sqrt (‖joinAngularDeriv (joinContStep v c χ a τ) ρ θ‖ ^ 2 + η) +
      Real.sqrt (joinDefect c (joinContStep v c χ a τ (joinPolar ρ θ)) + η))) ε ≤ _
    rw [mean_interval (fun a τ θ =>
      Real.sqrt (‖joinAngularDeriv (joinContStep v c χ a τ) ρ θ‖ ^ 2 + η) +
      Real.sqrt (joinDefect c (joinContStep v c χ a τ (joinPolar ρ θ)) + η)) _ _
        fun a τ => ci (hreg a τ)]
    have bound : ∀ θ, joinMean (fun a τ =>
        Real.sqrt (‖joinAngularDeriv (joinContStep v c χ a τ) ρ θ‖ ^ 2 + η) +
        Real.sqrt (joinDefect c (joinContStep v c χ a τ (joinPolar ρ θ)) + η)) ε ≤
        (1 - ε ^ 2 / 6) * (Real.sqrt (‖joinAngularDeriv v ρ θ‖ ^ 2 + η) +
          Real.sqrt (joinDefect c (v (joinPolar ρ θ)) + η)) +
        ((ε ^ 2 / 6 * (4 * Real.sqrt η) + (C + D) * ε ^ 3) +
          C * ε ^ 3 * ‖joinAngularDeriv v ρ θ‖ ^ 2) := by
      intro θ
      rw [mean_add]
      have t := (abs_le.1 ((T1 θ).2.2 η hη ε ⟨hε.1, hε2⟩)).2
      have w := mul_le_mul_of_nonneg_left ((V1 θ).2.2.2 η hη) h0
      have hx1 : ‖v (joinPolar ρ θ)‖ = 1 := hv.2 _ (hr θ)
      have hxs : ∀ a τ, joinContStep v c χ a τ (joinPolar ρ θ) =
          joinCurve c ⟨v (joinPolar ρ θ), by
            simpa [Metric.mem_sphere, dist_zero_right] using hx1⟩ a 1 τ := fun a τ => by
        unfold joinContStep; rw [dite_eq_left hx1, (hc θ).1]
      have t' := (abs_le.1 (hJ c ⟨v (joinPolar ρ θ), by
            simpa [Metric.mem_sphere, dist_zero_right] using hx1⟩ 1 (by simp) ε ⟨hε.1, hε1⟩)).2
      have w' := mul_le_mul_of_nonneg_left ((hD c ⟨v (joinPolar ρ θ), by
            simpa [Metric.mem_sphere, dist_zero_right] using hx1⟩ 1 (by simp)).2.2.2.2 η hη) h0
      simp only [one_pow, mul_one, ← hxs] at t' w'
      have sq : Real.sqrt (‖joinAngularDeriv v ρ θ‖ ^ 2) ≤ 1 + ‖joinAngularDeriv v ρ θ‖ ^ 2 := by
        rw [Real.sqrt_sq (norm_nonneg _)]
        nlinarith [sq_nonneg (‖joinAngularDeriv v ρ θ‖ - 1)]
      have sq' := mul_le_mul_of_nonneg_left sq (show 0 ≤ C * ε ^ 3 by positivity)
      linarith
    have cR : Continuous fun θ => (1 - ε ^ 2 / 6) * (Real.sqrt (‖joinAngularDeriv v ρ θ‖ ^ 2 + η) +
          Real.sqrt (joinDefect c (v (joinPolar ρ θ)) + η)) := continuous_const.mul (ci hv)
    have cS : Continuous fun θ => (ε ^ 2 / 6 * (4 * Real.sqrt η) + (C + D) * ε ^ 3) +
          C * ε ^ 3 * ‖joinAngularDeriv v ρ θ‖ ^ 2 :=
      continuous_const.add (continuous_const.mul (cont hv))
    refine (intervalIntegral.integral_mono_on (by positivity) (Continuous.intervalIntegrable ?_ _ _)
      ((cR.add cS).intervalIntegrable _ _) fun θ _ => bound θ).trans ?_
    · simp only [joinMean, Fin.sum_univ_three]
      have := fun a τ => ci (hreg a τ)
      exact ((((this 0 _).add (this 0 _)).add ((this 1 _).add (this 1 _))).add
        ((this 2 _).add (this 2 _))).div_const _
    · refine (le_of_eq (intervalIntegral.integral_add (cR.intervalIntegrable _ _)
        (cS.intervalIntegrable _ _))).trans ?_
      have cT : Continuous fun θ => C * ε ^ 3 * ‖joinAngularDeriv v ρ θ‖ ^ 2 :=
        continuous_const.mul (cont hv)
      have e2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((ε ^ 2 / 6 * (4 * Real.sqrt η) + (C + D) * ε ^ 3) +
          C * ε ^ 3 * ‖joinAngularDeriv v ρ θ‖ ^ 2)) =
          2 * Real.pi * (ε ^ 2 / 6 * (4 * Real.sqrt η) + (C + D) * ε ^ 3) +
            C * ε ^ 3 * joinTraceEnergy v ρ := by
        refine (intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
          (cT.intervalIntegrable _ _)).trans ?_
        rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, ← trdef]
        simp
      rw [intervalIntegral.integral_const_mul, e2]
      show (1 - ε ^ 2 / 6) * joinTraceDefect v c ρ η + _ ≤ _
      have q1 : C * ε ^ 3 * joinTraceEnergy v ρ ≤ C' * ε ^ 3 * joinTraceEnergy v ρ := by gcongr
      have q2 : 2 * Real.pi * (C + D) * ε ^ 3 ≤ C' * ε ^ 3 := by gcongr; linarith
      linarith

end JoinContMean
end SigmaModel
