module

public import KPZ.Statements.Foundations
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Sanity lemmas for the definitions

Short proofs that the definitions behave as the paper says and can be used: the plane case of
the torus objects, symmetry and mass one of `ρ`, `w^l(0) = w(0)`, `A = 1` on `[1, 2]`, the two forms
of `ε/R_e`, unfolding of the two-ended mass, restricted masses as tube masses, closedness of the
sets of paths that stay in a tube of closed sets, and a proof of `Foundations.Monotonicity`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Convolution

namespace KPZ

/-- For `l = ∞` the lattice is `{0}`. -/
theorem lattice_top : lattice ⊤ = {0} := by
  ext x; simp [lattice]

theorem toLp_intCast_zero : (WithLp.toLp 2 (fun i => ((0 : Fin 2 → ℤ) i : ℝ)) : Plane) = 0 := by
  rw [show (fun i : Fin 2 => ((0 : Fin 2 → ℤ) i : ℝ)) = 0 from funext fun _ => by simp]
  rfl

theorem zero_mem_lattice (l : ℝ≥0∞) : (0 : Plane) ∈ lattice l :=
  ⟨0, by simp only [toLp_intCast_zero, smul_zero]⟩

/-- `|x|_∞ = |x|`. -/
theorem torusNorm_top (x : Plane) : torusNorm ⊤ x = ‖x‖ := by
  simp [torusNorm, lattice_top, Metric.infDist_singleton]

/-- `f^∞ = f`: on the plane, periodisation keeps only the zero translate. -/
theorem periodize_top (f : Plane → ℝ) : periodize ⊤ f = f := by
  funext x
  rw [periodize, lattice_top]
  exact (tsum_singleton (0 : Plane) fun β => f (x - β)).trans (by rw [sub_zero])

/-- `𝕋_∞ = ℝ²`. -/
theorem cell_top : cell ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ => ENNReal.ofReal_lt_top

theorem spaceTimeMeasure_top : spaceTimeMeasure ⊤ = volume := by
  simp [spaceTimeMeasure, cell_top]

namespace Mollifier

variable (η : Mollifier)

/-- `η` is even, `η̌ = η`. -/
theorem apply_neg (x : Plane) : η (-x) = η x := η.radial _ _ (norm_neg x)

/-- Symmetry: `ρ(-x) = ρ(x)`. -/
theorem autocorr_neg (x : Plane) : η.autocorr (-x) = η.autocorr x :=
  convolution_neg_of_neg_eq _ (Filter.Eventually.of_forall η.apply_neg)
    (Filter.Eventually.of_forall fun y => by simp [η.apply_neg])

theorem integrable : Integrable (η : Plane → ℝ) :=
  η.contDiff.continuous.integrable_of_hasCompactSupport <|
    HasCompactSupport.intro' (isCompact_closedBall 0 (1 / 8)) Metric.isClosed_closedBall
      fun _ hx => Function.notMem_support.mp fun h => hx (η.support_subset h)

/-- Mass one: `∫ ρ = 1`. -/
theorem integral_autocorr : ∫ x, η.autocorr x = 1 := by
  have h : (fun x : Plane => η (-x)) = η := funext η.apply_neg
  rw [autocorr, h, integral_convolution _ η.integrable η.integrable, η.integral_eq_one]
  simp

/-- `ρ` vanishes outside `B_{1/4}`. -/
theorem autocorr_eq_zero_of_lt {y : Plane} (hy : 1 / 4 < ‖y‖) : η.autocorr y = 0 := by
  have h2 : Function.support (fun x : Plane => η (-x)) ⊆ Metric.closedBall 0 (1 / 8) := by
    intro x hx
    simpa using η.support_subset (show -x ∈ Function.support η from hx)
  have hsupp : Function.support η.autocorr ⊆ Metric.closedBall 0 (1 / 4) := by
    refine (support_convolution_subset _).trans ((Set.add_subset_add η.support_subset h2).trans ?_)
    rw [closedBall_add_closedBall (by norm_num) (by norm_num)]
    norm_num
  by_contra h
  have := hsupp h
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

end Mollifier

/-- `w^l(0) = w(0)` when `d ≤ l` (Section 8.2): the other lattice points lie outside the
support `B_{d/4}` of `ρ_d`. -/
theorem periodize_pairPotential_zero (η : Mollifier) {d : ℝ} (v : ℝ) (hd : 0 < d) {l : ℝ≥0∞}
    (hl : ENNReal.ofReal d ≤ l) :
    periodize l (pairPotential η d v) 0 = pairPotential η d v 0 := by
  rw [periodize, tsum_eq_single ⟨0, zero_mem_lattice l⟩ (fun b hb => ?_)]
  · simp
  obtain ⟨β, m, rfl⟩ := b
  have hβ : l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ)) ≠ 0 := fun h => hb (Subtype.ext h)
  have hm : m ≠ 0 := by rintro rfl; exact hβ (by simp only [toLp_intCast_zero, smul_zero])
  have hlt : l ≠ ⊤ := by rintro rfl; exact hβ (by simp)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  have hdl : d ≤ l.toReal := by
    simpa [ENNReal.toReal_ofReal hd.le] using ENNReal.toReal_mono hlt hl
  have h1 : (1 : ℝ) ≤ ‖WithLp.toLp 2 (fun i => (m i : ℝ))‖ := by
    refine le_trans ?_ (PiLp.norm_apply_le (WithLp.toLp 2 (fun i => (m i : ℝ))) i)
    have h' : (1 : ℝ) ≤ |(m i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    simpa [Real.norm_eq_abs] using h'
  have hnorm : 1 / 4 < ‖d⁻¹ • (0 - l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ)))‖ := by
    rw [zero_sub, norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.2 hd).le,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have : 1 ≤ d⁻¹ * (l.toReal * ‖WithLp.toLp 2 (fun i => (m i : ℝ))‖) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hd]
      nlinarith
    linarith
  show v * ((d ^ 2)⁻¹ * η.autocorr (d⁻¹ • (0 - l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ)))))
    = 0
  rw [η.autocorr_eq_zero_of_lt hnorm, mul_zero, mul_zero]

section Growth

variable (η : Mollifier) (v uStar : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  (ξ : NoiseSpace ⊤ → Ω → ℝ)

/-- `A(T) = 1` for `1 ≤ T < 2` in the source (Section 2.3); the total Lean definition
returns `1` for every `T < 2`. -/
theorem growthSize_of_lt_two {T : ℝ} (hT : T < 2) : growthSize η v uStar P ξ T = 1 := by
  simp [growthSize, hT]

/-- `A ≥ 1`: an algebraic check of the definition, not an integrability result. -/
theorem one_le_growthSize (T : ℝ) : 1 ≤ growthSize η v uStar P ξ T := by
  unfold growthSize; split_ifs <;> simp [Real.sqrt_nonneg]

/-- `A(2) = 1`, since `H^•_1 = log p_1` is deterministic (Section 2.3). -/
theorem growthSize_two [IsProbabilityMeasure P] : growthSize η v uStar P ξ 2 = 1 := by
  have h : (2 : ℝ) - 1 = 1 := by norm_num
  simp [growthSize, pointHeight, h, variance, evariance]

theorem one_le_twoEndedGrowthSize (d : ℝ) {l : ℝ≥0∞} (ξ' : NoiseSpace l → Ω → ℝ) (r : ℝ) :
    1 ≤ twoEndedGrowthSize η d v P ξ' r := by
  simp [twoEndedGrowthSize, Real.sqrt_nonneg]

end Growth

/-- `ε/R_e = exp{2π/u⋆ - 2π/𝔞(v)}` (Section 2.2). -/
theorem exitCutoff_eq_div (η : Mollifier) (v uStar : ℝ) {ε : ℝ} (hε : 0 < ε) :
    exitCutoff η v uStar = ε / exitRadius η v uStar ε := by
  rw [exitCutoff, exitRadius, div_mul_eq_div_div, div_self hε.ne', one_div, ← Real.exp_neg,
    neg_sub]

section Products

variable (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]
  (ξ : NoiseSpace l → Ω → ℝ)

/-- The two-ended mass is the bridge expectation of the weight on `[s+1, t-1]`. -/
theorem twoEndedMass_eq (s t : ℝ) (x y : Plane) (ω : Ω) :
    twoEndedMass η d v ξ s t x y ω = ∫⁻ X, ENNReal.ofReal
      (weight η d v ξ (Set.Icc (s + 1) (t - 1) ∩ Set.Icc s t) X ω) ∂bridge s t x y := by
  simp [twoEndedMass, mass]

/-- The mass restricted to `B = ℝ²` is the mass. -/
theorem restrictedMass_univ (I : Set ℝ) (s t : ℝ) (ν : Kernel Ω (Plane × Plane)) :
    restrictedMass η d v ξ I s t ν Set.univ = mass η d v ξ I s t ν := by
  funext ω; simp [restrictedMass, mass]

/-- The mass restricted to a closed `B` is the mass restricted to the constant tube `B`. -/
theorem tubeMass_const (I : Set ℝ) (s t : ℝ) (ν : Kernel Ω (Plane × Plane)) (B : Set Plane) :
    tubeMass η d v ξ I s t ν (fun _ => B) = restrictedMass η d v ξ I s t ν B :=
  rfl

/-- The paths that stay in a tube of closed sets during `J` form a closed set. -/
theorem isClosed_setOf_mem_tube (J : Set ℝ) (B : ℝ → Set Plane) (hB : ∀ r, IsClosed (B r)) :
    IsClosed {X : Path | ∀ r ∈ J, X r ∈ B r} := by
  have h : {X : Path | ∀ r ∈ J, X r ∈ B r} = ⋂ r ∈ J, (fun X : Path => X r) ⁻¹' B r := by
    ext; simp
  rw [h]
  exact isClosed_biInter fun r _ => (hB r).preimage (continuous_eval_const r)

/-- The paths that stay in a tube of closed sets during `J` form a measurable set, so its indicator
is a measurable path factor (`Statements/PathMass.lean`). -/
theorem measurableSet_setOf_mem_tube (J : Set ℝ) (B : ℝ → Set Plane) (hB : ∀ r, IsClosed (B r)) :
    MeasurableSet {X : Path | ∀ r ∈ J, X r ∈ B r} :=
  (isClosed_setOf_mem_tube J B hB).measurableSet

theorem pathProfileFun_nonneg (I : Set ℝ) (X : Path) (p : ℝ × Plane) :
    0 ≤ pathProfileFun η d v l I X p :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg v) (Set.indicator_nonneg (by simp) _))
    (tsum_nonneg fun _ => mul_nonneg (inv_nonneg.2 (sq_nonneg d)) (η.nonneg _))

theorem inner_pathProfile_nonneg (f : NoiseSpace l)
    (hf : 0 ≤ᵐ[spaceTimeMeasure l] f) (I : Set ℝ) (X : Path) :
    0 ≤ ⟪f, pathProfile η d v l I X⟫_ℝ := by
  unfold pathProfile
  split_ifs with h
  · rw [MeasureTheory.L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf, h.coeFn_toLp] with p hp hp'
    rw [hp', Real.inner_apply]
    exact mul_nonneg hp (pathProfileFun_nonneg η d v I X p)
  · simp

end Products

/-- Proof of `Foundations.Monotonicity`. -/
theorem monotonicity : Foundations.Monotonicity.Stmt := by
  intro η d v l _ _ Ω _ ξ f hf I ω
  have hweight (J : Set ℝ) (X : Path) : weight η d v ξ J X ω ≤ weight η d v (shiftNoise ξ f) J X ω := by
    refine Real.exp_le_exp.mpr ?_
    have := inner_pathProfile_nonneg η d v f hf J X
    simp only [shiftNoise]
    linarith
  exact ⟨hweight I, fun s t ν B => lintegral_mono fun z => lintegral_mono fun X =>
    Set.indicator_le_indicator (ENNReal.ofReal_le_ofReal (hweight (I ∩ Set.Icc s t) X))⟩

end KPZ
