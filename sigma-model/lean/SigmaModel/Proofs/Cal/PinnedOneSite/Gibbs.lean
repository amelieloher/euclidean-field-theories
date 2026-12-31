module

public import SigmaModel.Proofs.Grad.CompactLift.Poincare

/-!
# Derivatives of Gibbs averages with a smooth potential (P2:L4672–4691)

The weight is `exp (-b Φ (p, x))` against a finite measure `μ` carried by a compact set, with
`Φ` smooth in the parameter `p` and the variable `x`. The average of an indicator is smooth in
`p` and its derivative is minus `b` times a covariance. For a parameter `(t, y)` with `y`
integrated against a second measure, the derivative in `t` of the joint probability splits into the
mean of the conditional covariance and the covariance of the conditional mean.
-/

public section

namespace SigmaModel.CalPinnedOneSite

open MeasureTheory Set

variable {X Y P : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y]
  [BorelSpace Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A finite measure carried by a compact set. -/
structure CompactCarrier (μ : Measure X) (K : Set X) : Prop where
  finite : IsFiniteMeasure μ
  compact : IsCompact K
  restrict : μ.restrict K = μ

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem CompactCarrier.integrable {μ : Measure X} {K : Set X} (h : CompactCarrier μ K)
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ := by
  have := h.finite
  have h1 : IntegrableOn f K μ := hf.continuousOn.integrableOn_compact h.compact
  rwa [IntegrableOn, h.restrict] at h1

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem CompactCarrier.onSet {μ : Measure X} {K : Set X} (h : CompactCarrier μ K)
    (E : Set X) : CompactCarrier (μ.restrict E) K := by
  have := h.finite
  refine ⟨inferInstance, h.compact, ?_⟩
  rw [Measure.restrict_restrict h.compact.measurableSet, inter_comm,
    ← Measure.restrict_restrict' h.compact.measurableSet, h.restrict]

theorem CompactCarrier.contDiff {μ : Measure X} {K : Set X} (h : CompactCarrier μ K)
    {G : P × X → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => ∫ x, G (p, x) ∂μ) := by
  have := h.finite
  have h1 := GradCompactLift.contDiff_setIntegral_param μ h.compact hG
  rwa [h.restrict] at h1

theorem CompactCarrier.fderiv {μ : Measure X} {K : Set X} (h : CompactCarrier μ K)
    {G : P × X → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (p w : P) :
    _root_.fderiv ℝ (fun p => ∫ x, G (p, x) ∂μ) p w =
      ∫ x, _root_.fderiv ℝ G (p, x) (w, 0) ∂μ := by
  have := h.finite
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have h1 := GradCompactLift.fderiv_setIntegral_param μ h.compact
    (hG.of_le (by exact_mod_cast le_top)) p w
  rwa [h.restrict] at h1

/-! ## One Gibbs law with a parameter -/

variable (b : ℝ) (Φ : P × X → ℝ) (μ : Measure X)

/-- The Boltzmann weight. -/
@[expose] noncomputable def wt (p : P) (x : X) : ℝ := Real.exp (-b * Φ (p, x))

/-- The partition function. -/
@[expose] noncomputable def mass (p : P) : ℝ := ∫ x, wt b Φ p x ∂μ

/-- The average of `f` in the law at `p`. -/
@[expose] noncomputable def avg (p : P) (f : X → ℝ) : ℝ :=
  (∫ x, f x * wt b Φ p x ∂μ) / mass b Φ μ p

/-- The variance in the law at `p`. -/
@[expose] noncomputable def var (p : P) (f : X → ℝ) : ℝ :=
  avg b Φ μ p (fun x => f x ^ 2) - avg b Φ μ p f ^ 2

/-- The derivative of the potential in the parameter direction `w`. -/
@[expose] noncomputable def dpot (p w : P) (x : X) : ℝ := _root_.fderiv ℝ Φ (p, x) (w, 0)

variable {b Φ μ} {K : Set X}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ P] in
theorem continuous_wt (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (p : P) : Continuous (wt b Φ p) := by
  have := hΦ.continuous
  unfold wt
  fun_prop

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ P] in
theorem continuous_dpot (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (p w : P) :
    Continuous (dpot Φ p w) := by
  have h : Continuous (_root_.fderiv ℝ Φ) := hΦ.continuous_fderiv (by simp)
  unfold dpot
  exact (h.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ P] in
private theorem contDiff_boltzmann (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : P × X => Real.exp (-b * Φ q)) :=
  (contDiff_const.mul hΦ).exp

theorem contDiff_mass (h : CompactCarrier μ K) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) :
    ContDiff ℝ (⊤ : ℕ∞) (mass b Φ μ) :=
  h.contDiff (contDiff_boltzmann hΦ)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ P] in
theorem mass_pos (h : CompactCarrier μ K) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) [NeZero μ] (p : P) :
    0 < mass b Φ μ p :=
  integral_exp_pos (h.integrable (continuous_wt hΦ p))

theorem fderiv_mass (h : CompactCarrier μ K) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (p w : P) :
    _root_.fderiv ℝ (mass b Φ μ) p w = ∫ x, -b * (dpot Φ p w x * wt b Φ p x) ∂μ := by
  have h1 := h.fderiv (contDiff_boltzmann (b := b) hΦ) p w
  refine h1.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  have hd : HasFDerivAt (fun q : P × X => Real.exp (-b * Φ q))
      (Real.exp (-b * Φ (p, x)) • (-b) • _root_.fderiv ℝ Φ (p, x)) (p, x) :=
    (((hΦ.differentiable (by simp)) (p, x)).hasFDerivAt.const_mul (-b)).exp
  dsimp only
  rw [hd.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, dpot, wt]
  ring

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ P] in
/-- A bounded test has a covariance at most the standard deviation of the other function. -/
theorem abs_cov_indicator_le (h : CompactCarrier μ K) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) [NeZero μ]
    (p : P) {E : Set X} (hE : MeasurableSet E) {f : X → ℝ} (hf : Continuous f) :
    |avg b Φ μ p (E.indicator f) - avg b Φ μ p (E.indicator 1) * avg b Φ μ p f| ≤
      Real.sqrt (var b Φ μ p f) := by
  have hm := mass_pos (b := b) h hΦ p
  have hw := continuous_wt (b := b) hΦ p
  set c := avg b Φ μ p f with hc
  set m := mass b Φ μ p with hmdef
  have hint : ∀ g : X → ℝ, Continuous g → Integrable (fun x => g x * wt b Φ p x) μ :=
    fun g hg => h.integrable (hg.mul hw)
  have hg : Continuous fun x => f x - c := hf.sub continuous_const
  have hind : ∀ g : X → ℝ, Continuous g →
      Integrable (fun x => E.indicator g x * wt b Φ p x) μ := by
    intro g hg
    refine ((hint g hg).indicator hE).congr (Filter.Eventually.of_forall fun x => ?_)
    exact indicator_mul_left E g (wt b Φ p)
  -- the covariance is the average of the centred function on the set
  have h1 : avg b Φ μ p (E.indicator f) - avg b Φ μ p (E.indicator 1) * c =
      (∫ x, E.indicator (fun x => f x - c) x * wt b Φ p x ∂μ) / m := by
    have h2 : (∫ x, E.indicator (fun x => f x - c) x * wt b Φ p x ∂μ) =
        (∫ x, E.indicator f x * wt b Φ p x ∂μ) -
          (∫ x, E.indicator 1 x * wt b Φ p x ∂μ) * c := by
      rw [← integral_mul_const, ← integral_sub (hind f hf)
        ((hind 1 continuous_const).mul_const c)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ E
      · simp only [indicator_of_mem hx, Pi.one_apply]
        ring
      · simp [indicator_of_notMem hx]
    unfold avg
    rw [h2, ← hmdef]
    ring
  set a := (∫ x, |f x - c| * wt b Φ p x ∂μ) / m with ha
  have h3 : |(∫ x, E.indicator (fun x => f x - c) x * wt b Φ p x ∂μ) / m| ≤ a := by
    rw [abs_div, abs_of_pos hm]
    refine div_le_div_of_nonneg_right ?_ hm.le
    refine (abs_integral_le_integral_abs).trans
      (integral_mono (hind _ hg).abs (hint _ hg.abs) fun x => ?_)
    have hx : |E.indicator (fun x => f x - c) x| ≤ |f x - c| :=
      norm_indicator_le_norm_self (fun x => f x - c) x
    change |E.indicator (fun x => f x - c) x * wt b Φ p x| ≤ |f x - c| * wt b Φ p x
    rw [abs_mul, abs_of_pos (show 0 < wt b Φ p x from Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
  -- the variance is the average of the square of the centred function
  have h4 : var b Φ μ p f = (∫ x, (f x - c) ^ 2 * wt b Φ p x ∂μ) / m := by
    have h5 : (∫ x, (f x - c) ^ 2 * wt b Φ p x ∂μ) =
        (∫ x, f x ^ 2 * wt b Φ p x ∂μ) - 2 * c * (∫ x, f x * wt b Φ p x ∂μ) + c ^ 2 * m := by
      have i1 : Integrable (fun x => f x ^ 2 * wt b Φ p x) μ := hint _ (hf.pow 2)
      have i2 := (hint f hf).const_mul (2 * c)
      have i3 : Integrable (fun x => c ^ 2 * wt b Φ p x) μ := (h.integrable hw).const_mul _
      rw [hmdef, mass, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2]
      erw [← integral_add (i1.sub i2) i3]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    have h6 : (∫ x, f x * wt b Φ p x ∂μ) = c * m := by
      rw [hc]
      unfold avg
      rw [← hmdef, div_mul_cancel₀ _ hm.ne']
    unfold var avg
    rw [h5, ← hmdef, h6]
    field_simp
    ring
  -- Jensen
  have h7 : a ^ 2 ≤ var b Φ μ p f := by
    have h8 : 0 ≤ ∫ x, (|f x - c| - a) ^ 2 * wt b Φ p x ∂μ :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have h9 : (∫ x, (|f x - c| - a) ^ 2 * wt b Φ p x ∂μ) =
        (∫ x, (f x - c) ^ 2 * wt b Φ p x ∂μ) - 2 * a * (∫ x, |f x - c| * wt b Φ p x ∂μ) +
          a ^ 2 * m := by
      have i1 : Integrable (fun x => (f x - c) ^ 2 * wt b Φ p x) μ := hint _ (hg.pow 2)
      have i2 : Integrable (fun x => 2 * a * (|f x - c| * wt b Φ p x)) μ :=
        (hint _ hg.abs).const_mul (2 * a)
      have i3 : Integrable (fun x => a ^ 2 * wt b Φ p x) μ := (h.integrable hw).const_mul _
      rw [hmdef, mass, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2]
      erw [← integral_add (i1.sub i2) i3]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      rw [← sq_abs (f x - c)]
      ring
    have h10 : (∫ x, |f x - c| * wt b Φ p x ∂μ) = a * m := by
      rw [ha, div_mul_cancel₀ _ hm.ne']
    rw [h4, le_div_iff₀ hm]
    rw [h9, h10] at h8
    nlinarith
  rw [h1]
  exact h3.trans (Real.le_sqrt_of_sq_le h7)

/-- The derivative of the probability of a set in the parameter. -/
theorem fderiv_avg_indicator (h : CompactCarrier μ K) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) [NeZero μ]
    {E : Set X} (hE : MeasurableSet E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => avg b Φ μ p (E.indicator 1)) ∧
      ∀ p w, _root_.fderiv ℝ (fun p => avg b Φ μ p (E.indicator 1)) p w =
        -b * (avg b Φ μ p (E.indicator (dpot Φ p w)) -
          avg b Φ μ p (E.indicator 1) * avg b Φ μ p (dpot Φ p w)) := by
  have hE' := h.onSet E
  have hfun : (fun p => avg b Φ μ p (E.indicator 1)) =
      fun p => mass b Φ (μ.restrict E) p / mass b Φ μ p := by
    funext p
    unfold avg mass
    rw [← integral_indicator hE]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx]
  have h1 := contDiff_mass (b := b) hE' hΦ
  have h2 := contDiff_mass (b := b) h hΦ
  have hne : ∀ p, mass b Φ μ p ≠ 0 := fun p => (mass_pos h hΦ p).ne'
  refine ⟨?_, fun p w => ?_⟩
  · rw [hfun]
    exact h1.div h2 hne
  have hd1 := ((h1.differentiable (by simp)) p).hasFDerivAt
  have hd2 := ((h2.differentiable (by simp)) p).hasFDerivAt
  have hd := hd1.mul ((hasDerivAt_inv (hne p)).comp_hasFDerivAt p hd2)
  have hfd := (congrArg (fun F => _root_.fderiv ℝ F p) hfun).trans hd.fderiv
  have hset : ∀ g : X → ℝ, (∫ x, g x ∂μ.restrict E) = ∫ x, E.indicator g x ∂μ :=
    fun g => (integral_indicator hE).symm
  have e1 : (∫ x, -b * (dpot Φ p w x * wt b Φ p x) ∂μ.restrict E) =
      -b * ∫ x, E.indicator (dpot Φ p w) x * wt b Φ p x ∂μ := by
    rw [integral_const_mul, hset]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      indicator_mul_left E _ _)
  have e2 : (∫ x, E.indicator 1 x * wt b Φ p x ∂μ) = mass b Φ (μ.restrict E) p := by
    unfold mass
    rw [hset]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx]
  refine (congrArg (fun L => L w) hfd).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [fderiv_mass hE' hΦ, fderiv_mass h hΦ, e1, integral_const_mul]
  unfold avg
  rw [e2]
  field_simp [hne p]
  ring

/-! ## The joint probability -/

variable {Y' : Type*} [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [FiniteDimensional ℝ Y']
  [MeasurableSpace Y'] [BorelSpace Y']

/-- The derivative in `t` of the joint probability of `x ∈ E`: the variance bound for the mean
of the conditional covariance plus the covariance of the conditional probability with `∂ₜΦ`. -/
theorem exists_deriv_joint {Φ : (ℝ × Y') × X → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ)
    (h : CompactCarrier μ K) [NeZero μ] {ν : Measure Y'} {Ky : Set Y'}
    (hν : CompactCarrier ν Ky) [NeZero ν] {E : Set X} (hE : MeasurableSet E) (b t : ℝ)
    {V : ℝ} (hV : ∀ y ∈ Ky, var b Φ μ (t, y) (dpot Φ (t, y) (1, 0)) ≤ V) :
    let G := fun y => avg b Φ μ (t, y) (E.indicator 1)
    let F := fun y => avg b Φ μ (t, y) (dpot Φ (t, y) (1, 0))
    let Z := ∫ y, mass b Φ μ (t, y) ∂ν
    let M := fun f : Y' → ℝ => (∫ y, mass b Φ μ (t, y) * f y ∂ν) / Z
    ∃ D : ℝ, HasDerivAt
        (fun s => (∫ y, mass b Φ μ (s, y) * avg b Φ μ (s, y) (E.indicator 1) ∂ν) /
          ∫ y, mass b Φ μ (s, y) ∂ν) D t ∧
      |D| ≤ |b| * Real.sqrt V + |b * (M (fun y => F y * G y) - M F * M G)| := by
  intro G F Z M
  have := hν.finite
  have hmass := contDiff_mass (b := b) h hΦ
  have hG := (fderiv_avg_indicator (b := b) h hΦ hE).1
  have hmne : ∀ p, mass b Φ μ p ≠ 0 := fun p => (mass_pos h hΦ p).ne'
  -- the numerator as an integral of a smooth function
  set N : (ℝ × Y') → ℝ := fun p => mass b Φ μ p * avg b Φ μ p (E.indicator 1) with hNdef
  have hN : ContDiff ℝ (⊤ : ℕ∞) N := hmass.mul hG
  have hasD : ∀ (H : ℝ × Y' → ℝ), ContDiff ℝ (⊤ : ℕ∞) H →
      HasDerivAt (fun s => ∫ y, H (s, y) ∂ν) (∫ y, _root_.fderiv ℝ H (t, y) (1, 0) ∂ν) t := by
    intro H hH
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s => ∫ y, H (s, y) ∂ν) := hν.contDiff hH
    have h2 := (h1.differentiable (by simp) t).hasDerivAt
    rwa [← fderiv_apply_one_eq_deriv, hν.fderiv hH] at h2
  have hZ := hasD _ hmass
  have hNd := hasD _ hN
  have hZpos : 0 < Z := by
    refine integral_exp_pos (μ := ν) (f := fun y => Real.log (mass b Φ μ (t, y))) ?_ |>.trans_eq ?_
    · refine (hν.integrable (f := fun y => mass b Φ μ (t, y))
        (hmass.continuous.comp (by fun_prop))).congr (Filter.Eventually.of_forall fun y => ?_)
      exact (Real.exp_log (mass_pos h hΦ _)).symm
    · exact integral_congr_ae (Filter.Eventually.of_forall fun y =>
        Real.exp_log (mass_pos h hΦ _))
  -- the derivatives of the two integrands
  have dm : ∀ y, _root_.fderiv ℝ (mass b Φ μ) (t, y) (1, 0) =
      -b * (mass b Φ μ (t, y) * F y) := by
    intro y
    rw [fderiv_mass h hΦ, integral_const_mul]
    simp only [F, avg]
    rw [mul_div_cancel₀ _ (hmne _)]
  set R : Y' → ℝ := fun y => avg b Φ μ (t, y) (E.indicator (dpot Φ (t, y) (1, 0))) -
    G y * F y with hR
  have dN : ∀ y, _root_.fderiv ℝ N (t, y) (1, 0) =
      -b * (mass b Φ μ (t, y) * R y) + -b * (mass b Φ μ (t, y) * (F y * G y)) := by
    intro y
    have d1 := ((hmass.differentiable (by simp)) (t, y)).hasFDerivAt
    have d2 := ((hG.differentiable (by simp)) (t, y)).hasFDerivAt
    have d : HasFDerivAt N _ (t, y) := d1.mul d2
    rw [d.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [(fderiv_avg_indicator (b := b) h hΦ hE).2, dm]
    simp only [hR, G, F]
    ring
  have cm : Continuous fun y => mass b Φ μ (t, y) := hmass.continuous.comp (by fun_prop)
  have cG : Continuous G := hG.continuous.comp (by fun_prop)
  have cdm : Continuous fun y => _root_.fderiv ℝ (mass b Φ μ) (t, y) (1, 0) :=
    ((hmass.continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun y : Y' => (t, y))).clm_apply continuous_const
  have cdN : Continuous fun y => _root_.fderiv ℝ N (t, y) (1, 0) :=
    ((hN.continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun y : Y' => (t, y))).clm_apply continuous_const
  have icm : Integrable (fun y => mass b Φ μ (t, y)) ν := hν.integrable cm
  have icF : Integrable (fun y => mass b Φ μ (t, y) * F y) ν := by
    by_cases hb : b = 0
    · have cF : Continuous F := by
        have h1 : F = fun y => (∫ x, dpot Φ (t, y) (1, 0) x * wt b Φ (t, y) x ∂μ) /
            mass b Φ μ (t, y) := rfl
        rw [h1]
        refine Continuous.div ?_ cm fun y => hmne _
        have hd : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × Y') × X =>
            _root_.fderiv ℝ Φ q ((1, 0), 0) * Real.exp (-b * Φ q)) :=
          ((hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).mul
            (contDiff_const.mul hΦ).exp
        exact (h.contDiff hd).continuous.comp (by fun_prop : Continuous fun y : Y' => (t, y))
      exact hν.integrable (cm.mul cF)
    · refine ((hν.integrable cdm).const_mul (-b)⁻¹).congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [dm, inv_mul_cancel_left₀ (neg_ne_zero.mpr hb)]
  have cF : Continuous F := by
    have h1 : F = fun y => (∫ x, dpot Φ (t, y) (1, 0) x * wt b Φ (t, y) x ∂μ) /
        mass b Φ μ (t, y) := rfl
    rw [h1]
    refine Continuous.div ?_ cm fun y => hmne _
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × Y') × X =>
        _root_.fderiv ℝ Φ q ((1, 0), 0) * Real.exp (-b * Φ q)) :=
      ((hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).mul
        (contDiff_const.mul hΦ).exp
    exact (h.contDiff hd).continuous.comp (by fun_prop : Continuous fun y : Y' => (t, y))
  have icFG : Integrable (fun y => mass b Φ μ (t, y) * (F y * G y)) ν :=
    hν.integrable (cm.mul (cF.mul cG))
  have icR : Integrable (fun y => mass b Φ μ (t, y) * R y) ν := by
    have cR : Continuous R := by
      have cE : Continuous fun y =>
          avg b Φ μ (t, y) (E.indicator (dpot Φ (t, y) (1, 0))) := by
        have h1 : (fun y => avg b Φ μ (t, y) (E.indicator (dpot Φ (t, y) (1, 0)))) =
            fun y => (∫ x, dpot Φ (t, y) (1, 0) x * wt b Φ (t, y) x ∂μ.restrict E) /
              mass b Φ μ (t, y) := by
          funext y
          unfold avg
          rw [← integral_indicator hE]
          congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
            (indicator_mul_left E _ _).symm)
        rw [h1]
        refine Continuous.div ?_ cm fun y => hmne _
        have hd : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × Y') × X =>
            _root_.fderiv ℝ Φ q ((1, 0), 0) * Real.exp (-b * Φ q)) :=
          ((hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const).mul
            (contDiff_const.mul hΦ).exp
        exact ((h.onSet E).contDiff hd).continuous.comp
          (by fun_prop : Continuous fun y : Y' => (t, y))
      exact cE.sub (cG.mul cF)
    exact hν.integrable (cm.mul cR)
  have eZ : (∫ y, _root_.fderiv ℝ (mass b Φ μ) (t, y) (1, 0) ∂ν) = -b * (M F * Z) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall dm), integral_const_mul]
    simp only [M]
    rw [div_mul_cancel₀ _ hZpos.ne']
  have eN : (∫ y, _root_.fderiv ℝ N (t, y) (1, 0) ∂ν) =
      -b * (M R * Z) + -b * (M (fun y => F y * G y) * Z) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall dN),
      integral_add (icR.const_mul _) (icFG.const_mul _), integral_const_mul, integral_const_mul]
    simp only [M]
    rw [div_mul_cancel₀ _ hZpos.ne', div_mul_cancel₀ _ hZpos.ne']
  have eN0 : (∫ y, N (t, y) ∂ν) = M G * Z := by
    simp only [M]
    rw [div_mul_cancel₀ _ hZpos.ne']
  have hD := hNd.div hZ (show (∫ y, mass b Φ μ (t, y) ∂ν) ≠ 0 from hZpos.ne')
  refine ⟨_, hD, ?_⟩
  have hMR : |M R| ≤ Real.sqrt V := by
    have hb : ∀ y ∈ Ky, |R y| ≤ Real.sqrt V := fun y hy =>
      (abs_cov_indicator_le h hΦ (t, y) hE (continuous_dpot hΦ _ _)).trans
        (Real.sqrt_le_sqrt (hV y hy))
    simp only [M]
    rw [abs_div, abs_of_pos hZpos, div_le_iff₀ hZpos]
    have hae : ∀ᵐ y ∂ν, y ∈ Ky := by
      rw [← hν.restrict]
      exact ae_restrict_mem hν.compact.measurableSet
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_ae icR.abs (icm.const_mul (Real.sqrt V)) ?_).trans_eq
      (integral_const_mul _ _)
    filter_upwards [hae] with y hy
    rw [abs_mul, abs_of_pos (mass_pos h hΦ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb y hy) (mass_pos h hΦ _).le
  have hid : ((∫ y, _root_.fderiv ℝ N (t, y) (1, 0) ∂ν) * (∫ y, mass b Φ μ (t, y) ∂ν) -
      (∫ y, N (t, y) ∂ν) * ∫ y, _root_.fderiv ℝ (mass b Φ μ) (t, y) (1, 0) ∂ν) /
        (∫ y, mass b Φ μ (t, y) ∂ν) ^ 2 =
      -b * M R + -(b * (M (fun y => F y * G y) - M F * M G)) := by
    rw [eN, eZ, eN0]
    change (_ * Z - _) / Z ^ 2 = _
    have := hZpos.ne'
    field_simp
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_neg _).le)
  rw [abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left hMR (abs_nonneg _)

end SigmaModel.CalPinnedOneSite
