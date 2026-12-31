module

public import SigmaModel.Proofs.Stiff.WallDerivatives.Profile
public import SigmaModel.Proofs.Stiff.Convexity.Site
public import SigmaModel.Proofs.Stiff.Convexity.Blocks
public import SigmaModel.Proofs.Stiff.Convexity.RegularJets
public import SigmaModel.Proofs.Euclid.Radius.Penalty
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Analysis.Convex.Deriv

/-!
# ConditionalWallDerivatives: moments of the wall terms

P2:L2552–2557. Uniform moments of the site radius from its Gaussian tail, the radial force of
one site term, and the penalty moment, polynomial in the strength.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.ConditionalWallDerivatives

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalConvexity

/-- Every moment of a radius with a Gaussian tail is bounded, uniformly in the strength. -/
theorem tail_moment {Ct ct : ℝ} (hct : 0 < ct) (m : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Ω → ℝ)
      (b : ℝ), 1 ≤ b → Measurable r → (∀ z, 0 ≤ r z) →
      (∀ u, 0 ≤ u → μ {z | u < r z} ≤ ENNReal.ofReal (Ct * Real.exp (-ct * b * u^2))) →
      ∫⁻ z, ENNReal.ofReal ((1 + r z)^m) ∂μ ≤ ENNReal.ofReal M := by
  set f : ℕ → ℝ := fun n => ((n : ℝ) + 2)^m * (|Ct| * Real.exp (-ct * n)) with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hsum : Summable f := by
    have h := (Real.summable_pow_mul_exp_neg_nat_mul m hct).comp_injective
      (add_left_injective 2)
    refine (h.mul_left (|Ct| * Real.exp (2 * ct))).congr fun n => ?_
    have he : Real.exp (-ct * ((n + 2 : ℕ) : ℝ)) = Real.exp (-ct * n) / Real.exp (2 * ct) := by
      rw [← Real.exp_sub]
      congr 1
      push_cast
      ring
    simp only [Function.comp, hf]
    rw [he]
    push_cast
    field_simp
  refine ⟨1 + ∑' n, f n, add_nonneg zero_le_one (tsum_nonneg hf0),
    fun Ω _ μ _ r b hb hr hr0 htail => ?_⟩
  have hpt : ∀ z, ENNReal.ofReal ((1 + r z)^m) ≤
      1 + ∑' n : ℕ, {z | (n : ℝ) < r z}.indicator
        (fun _ => ENNReal.ofReal (((n : ℝ) + 2)^m)) z := by
    intro z
    rcases eq_or_lt_of_le (hr0 z) with h | h
    · rw [← h, add_zero, one_pow, ENNReal.ofReal_one]
      exact le_self_add
    set N := ⌈r z⌉₊ - 1 with hN
    have h1 : 1 ≤ ⌈r z⌉₊ := Nat.ceil_pos.mpr h
    have hNr : (N : ℝ) < r z := by
      refine Nat.lt_ceil.mp ?_
      omega
    have hrN : r z ≤ (N : ℝ) + 1 := by
      refine (Nat.le_ceil _).trans ?_
      have : ⌈r z⌉₊ = N + 1 := by omega
      rw [this]
      push_cast
      rfl
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (ENNReal.le_tsum N)
    rw [indicator_of_mem (show z ∈ {z | (N : ℝ) < r z} from hNr)]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) ?_ m)
    linarith
  have hmeas : ∀ n : ℕ, MeasurableSet {z | (n : ℝ) < r z} := fun n =>
    measurableSet_lt measurable_const hr
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_one, measure_univ,
    lintegral_tsum fun n => (measurable_const.indicator (hmeas n)).aemeasurable,
    ENNReal.ofReal_add zero_le_one (tsum_nonneg hf0), ENNReal.ofReal_one,
    ENNReal.ofReal_tsum_of_nonneg hf0 hsum]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => ?_)
  rw [lintegral_indicator_const (hmeas n), hf]
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl ((htail n (Nat.cast_nonneg _)).trans (ENNReal.ofReal_le_ofReal ?_))
  refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (abs_nonneg _)
  have h1 : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have h2 : (n : ℝ)^2 ≤ b * (n : ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) hb
  nlinarith

/-- The Lp form of `tail_moment` for a power of `1 + r`. -/
theorem tail_lp {Ct ct : ℝ} (hct : 0 < ct) (k p : ℕ) (hp : p ≠ 0) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (r : Ω → ℝ)
      (b : ℝ), 1 ≤ b → Measurable r → (∀ z, 0 ≤ r z) →
      (∀ u, 0 ≤ u → μ {z | u < r z} ≤ ENNReal.ofReal (Ct * Real.exp (-ct * b * u^2))) →
      eLpNorm (fun z => (1 + r z)^k) (p : ℝ≥0∞) μ ≤ ENNReal.ofReal M := by
  obtain ⟨M, hM, h⟩ := tail_moment (Ct := Ct) hct (k * p)
  refine ⟨M ^ (1 / (p : ℝ)), Real.rpow_nonneg hM _, fun Ω _ μ _ r b hb hr hr0 htail => ?_⟩
  have hp' : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
  have hm : AEStronglyMeasurable (fun z => (1 + r z)^k) μ :=
    ((measurable_const.add hr).pow_const k).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp' (ENNReal.natCast_ne_top p) hm,
    ENNReal.toReal_natCast, ← ENNReal.ofReal_rpow_of_nonneg hM (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  refine le_of_eq_of_le (lintegral_congr fun z => ?_) (h Ω μ r b hb hr hr0 htail)
  have h0 : 0 ≤ (1 + r z)^k := pow_nonneg (by linarith [hr0 z]) _
  rw [Real.enorm_of_nonneg h0, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow h0, ← pow_mul]

section Chord

variable (χ : PassProfile (1/4) (1/2)) {d : ℕ}

theorem chordFun_self {v : Amb d} (hv : ‖v‖ ≤ 1/4) : chordFun χ v v = 0 := by
  have h1 : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  rw [chordFun, radialNorm, radialSmooth_small χ (norm_nonneg _) hv,
    real_inner_self_eq_norm_sq]
  linear_combination (-1 : ℝ) * Real.sq_sqrt h1

/-- The chord to a small centre has its minimum at the centre. -/
theorem chordFun_nonneg {v : Amb d} (hv : ‖v‖ < 1/4) (w : Amb d) : 0 ≤ chordFun χ v w := by
  have hloc : IsLocalMin (chordFun χ v) v := by
    have h : Metric.ball (0 : Amb d) (1/4) ∈ nhds v :=
      Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hv)
    filter_upwards [h] with z hz
    rw [mem_ball_zero_iff] at hz
    rw [chordFun_self χ hv.le, chordFun, radialNorm,
      radialSmooth_small χ (norm_nonneg _) hz.le]
    set a := Real.sqrt (1 - ‖v‖ ^ 2)
    set c := Real.sqrt (1 - ‖z‖ ^ 2)
    have ha : a ^ 2 = 1 - ‖v‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg v])
    have hc : c ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
    have h1 := real_inner_le_norm v z
    nlinarith [sq_nonneg (a - c), sq_nonneg (‖v‖ - ‖z‖)]
  have h := IsMinOn.of_isLocalMin_of_convex_univ hloc (chordFun_convex χ v) w
  rwa [chordFun_self χ hv.le] at h

/-- The chord grows at most quadratically. -/
theorem chordFun_upper : ∃ C : ℝ, 0 ≤ C ∧ ∀ v w : Amb d, ‖v‖ ≤ 1/4 →
    chordFun χ v w ≤ C * (1 + ‖w‖^2) := by
  obtain ⟨K, hK, hb⟩ := radialKernel_bounded χ
  refine ⟨2 + K, by linarith, fun v w hv => ?_⟩
  set r := ‖w‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hk := (radialKernel_contDiff χ).continuous
  have htp : twicePrim (radialKernel χ) r ≤ K * r^2 := by
    have h1 : twicePrim (radialKernel χ) r ≤ ∫ _t in (0 : ℝ)..r, r * K := by
      unfold twicePrim
      refine intervalIntegral.integral_mono_on hr0
        (((continuous_const.sub continuous_id).mul hk).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht => ?_
      exact mul_le_mul (sub_le_self _ ht.1) (hb t) (radialKernel_nonneg χ t) hr0
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    exact h1.trans_eq (by ring)
  have hG : radialNorm χ w ≤ r^2/2 + K * r^2 := by
    change r^2/2 + twicePrim (radialKernel χ) r ≤ _
    linarith
  have hG0 : 0 ≤ radialNorm χ w :=
    le_trans (by positivity) (half_sq_le_radialSmooth χ (norm_nonneg w))
  have ha0 := Real.sqrt_nonneg (1 - ‖v‖ ^ 2)
  have ha1 : Real.sqrt (1 - ‖v‖ ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖v‖])
  have hin : -(inner ℝ v w) ≤ r/4 := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [← hr]
    nlinarith
  have h1 := mul_le_mul ha1 (le_refl (radialNorm χ w)) hG0 zero_le_one
  rw [chordFun]
  nlinarith [sq_nonneg (r - 1)]

end Chord

/-- The tangent inequality of a convex function. -/
theorem convex_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ}
    (hF : ConvexOn ℝ univ F) (hd : Differentiable ℝ F) (x y : E) :
    fderiv ℝ F y (x - y) ≤ F x - F y := by
  set L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap y x
  have hc : ConvexOn ℝ univ (F ∘ L) := by
    have h := hF.comp_affineMap L
    rwa [preimage_univ] at h
  have hder : HasDerivAt (F ∘ L) (fderiv ℝ F y (x - y)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => L t) (x - y) 0 := AffineMap.hasDerivAt_lineMap
    have h2 : HasFDerivAt F (fderiv ℝ F y) (L 0) := by
      rw [show L 0 = y from AffineMap.lineMap_apply_zero _ _]
      exact (hd y).hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have h := hc.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hder
  rw [slope_def_field] at h
  simpa [L] using h

/-- The radial force of one site term: it dominates the term and it is controlled by the first
primitive and the chord at the reflected point. -/
theorem site_force (χ : PassProfile (1/4) (1/2)) {d : ℕ} {k : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hk : Density k s₀ s₁) {v : Amb d} (hv : ‖v‖ < 1/4) (w : Amb d) :
    0 ≤ siteFun χ k v w ∧ siteFun χ k v w ≤ fderiv ℝ (siteFun χ k v) w (w - v) ∧
      |fderiv ℝ (siteFun χ k v) w (w - v)| ≤
        prim k (chordFun χ v w) * chordFun χ v ((2 : ℝ) • w - v) := by
  have hself : siteFun χ k v v = 0 := by
    rw [siteFun, chordFun_self χ hv.le]
    exact hk.twice_low hk.pos.le
  have hd : Differentiable ℝ (siteFun χ k v) :=
    (siteFun_contDiff χ hk v).differentiable (by simp)
  have h0 : 0 ≤ siteFun χ k v w := by
    have h := hk.twice_monotone (chordFun_nonneg χ hv w)
    rwa [hk.twice_low hk.pos.le] at h
  have h1 := convex_tangent (siteFun_convex χ hk v) hd v w
  rw [hself, ← neg_sub w v, map_neg] at h1
  have h2 : siteFun χ k v w ≤ fderiv ℝ (siteFun χ k v) w (w - v) := by linarith
  refine ⟨h0, h2, ?_⟩
  rw [abs_of_nonneg (h0.trans h2)]
  have hc : Differentiable ℝ (chordFun χ v) := (chordFun_contDiff χ v).differentiable (by simp)
  have he : fderiv ℝ (siteFun χ k v) w =
      prim k (chordFun χ v w) • fderiv ℝ (chordFun χ v) w :=
    ((hasDerivAt_twicePrim hk.smooth.continuous (chordFun χ v w)).comp_hasFDerivAt w
      (hc w).hasFDerivAt).fderiv
  rw [he, _root_.smul_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hk.prim_nonneg _)
  have h3 := convex_tangent (chordFun_convex χ v) hc ((2 : ℝ) • w - v) w
  have h4 : (2 : ℝ) • w - v - w = w - v := by
    rw [two_smul]
    abel
  rw [h4] at h3
  have := chordFun_nonneg χ hv w
  linarith

/-- A density, also for the index zero of the wall. -/
theorem wall_density {D : Tests} (hD : D.Valid) (ψ : PassProfile 1 2) (N : ℕ) :
    ∃ s₀ s₁, Density (wallDensity D ψ N) s₀ s₁ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, 1, ?_⟩
    rw [wallDensity_zero]
    exact ⟨contDiff_const, fun _ => le_rfl, one_pos, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨_, _, wallDensity_density D hD ψ hN⟩

/-- The radial pairing of `EuclidPenaltyMoment` is the derivative on one site. -/
theorem dot_eq {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (F : EuclidCoords ι d → ℝ) (z z0 : EuclidCoords ι d) (x : ι) :
    ∑ k, (z (x,k) - z0 (x,k)) * euclidGrad F z (x,k) =
      fderiv ℝ F z (insL x (euclidSite (z - z0) x)) := by
  have h : insL x (euclidSite (z - z0) x) =
      ∑ k, (z (x,k) - z0 (x,k)) • (Pi.single (x,k) 1 : EuclidCoords ι d) := by
    rw [sum_smul_single_eq_insL x (fun k => z (x,k) - z0 (x,k))]
    rfl
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- The derivative of a function of one site. -/
theorem fderiv_site {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {F : Amb d → ℝ}
    (hF : Differentiable ℝ F) (x y : ι) (z : EuclidCoords ι d) (u : Amb d) :
    fderiv ℝ (fun z => F (siteL x z)) z (insL y u) =
      fderiv ℝ F (euclidSite z x) (if x = y then u else 0) := by
  have h : HasFDerivAt (fun z : EuclidCoords ι d => F (siteL x z))
      ((fderiv ℝ F (siteL x z)).comp (siteL x)) z :=
    (hF (siteL x z)).hasFDerivAt.comp z (siteL x).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, siteL_insL, siteL_apply]

/-- The penalty moment with the constant of the wall profile. P2:L2552–2557. -/
theorem wall_penalty (χ : PassProfile (1/4) (1/2)) (d j : ℕ) {D : Tests} (hD : D.Valid)
    (ψ : PassProfile 1 2) (penCut : PassProfile (2*D.σ^2) (4*D.σ^2)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (b γ : ℝ) (N : ℕ)
      (W : EuclidCoords ι d → ℝ) (x : ι) (z0 : EuclidCoords ι d), 0 < b →
      EuclidPotential W γ → ‖euclidSite z0 x‖ < 1/4 →
      let f := fun z : EuclidCoords ι d =>
        wallApprox D ψ N (radialChord χ (euclidSite z x) (euclidSite z0 x))
      let G := fun z : EuclidCoords ι d => W z - b⁻¹ * f z -
        penExtension D penCut (radialChord χ (euclidSite z x) (euclidSite z0 x))
      let μ := euclidLaw b W
      let R := fun z : EuclidCoords ι d => ‖euclidSite (z - z0) x‖
      let L := fun z => (d : ℝ) + 1 + b * R z * ‖euclidSite (euclidGrad G z) x‖
      let C := ((2*j : ℕ) + 1 : ℝ)^(j+1) +
        2*j*((2*j : ℕ) + 1 : ℝ)^j*A*(1+∫ z, R z ^ 2 ∂μ)
      MemLp (fun z => 1 + f z) ((j+1 : ℕ) : ℝ≥0∞) μ ∧
      euclidLp μ ((j+1 : ℕ) : ℝ≥0) (fun z => 1 + f z) ≤
        2 * euclidLp μ ((j+1 : ℕ) : ℝ≥0) L + C ^ (1 / ((j+1 : ℕ) : ℝ)) := by
  obtain ⟨Aw, hAw, hfirst⟩ := wall_first hD ψ
  obtain ⟨Cc, hCc, hup⟩ := chordFun_upper χ (d := d)
  refine ⟨Aw * (1 + 2*j)^2 * (Cc * 9), by positivity,
    fun ι _ _ b γ N W x z0 hb hW hv => ?_⟩
  intro f G μ R L C
  set v : Amb d := euclidSite z0 x with hv0
  obtain ⟨s₀, s₁, hw⟩ := wall_density hD ψ N
  have hp := penDensity_density D penCut (show 0 < D.ζ from hD.2.2.1)
    (mul_pos hD.2.1 hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hf : f = fun z => siteFun χ (wallDensity D ψ N) v (siteL x z) := by
    funext z
    change wallApprox D ψ N _ = _
    rw [wallApprox_eq D ψ, radialChord_eq]
    rfl
  have hpen : (fun z : EuclidCoords ι d =>
      penExtension D penCut (radialChord χ (euclidSite z x) v)) =
      fun z => siteFun χ (penDensity D penCut) v (siteL x z) := by
    funext z
    rw [penExtension_eq D penCut, radialChord_eq]
    rfl
  have hfj : Bg.HasPolynomialJets f := by
    rw [hf]
    exact polynomialJets_of_temperate
      ((siteFun_temperate χ hw v).comp (siteL x).hasTemperateGrowth)
  have hGj : Bg.HasPolynomialJets G := by
    have h1 : Bg.HasPolynomialJets (fun z => b⁻¹ * f z) := by
      refine polynomialJets_of_temperate ?_
      rw [hf]
      exact (Function.HasTemperateGrowth.const _).mul
        ((siteFun_temperate χ hw v).comp (siteL x).hasTemperateGrowth)
    have h2 : Bg.HasPolynomialJets
        (fun z => siteFun χ (penDensity D penCut) v (siteL x z)) :=
      polynomialJets_of_temperate
        ((siteFun_temperate χ hp v).comp (siteL x).hasTemperateGrowth)
    have h := Bg.Homotopy.jets_sub (Bg.Homotopy.jets_sub hW.2.1 h1) h2
    have he : G = W - (fun z => b⁻¹ * f z) -
        fun z => siteFun χ (penDensity D penCut) v (siteL x z) := by
      funext z
      change W z - b⁻¹ * f z - penExtension D penCut _ = _
      rw [congrFun hpen z]
      rfl
    rw [he]
    exact h
  have hfderiv : ∀ {k : ℝ → ℝ} {t₀ t₁ : ℝ}, Density k t₀ t₁ → ∀ z,
      fderiv ℝ (fun z : EuclidCoords ι d => siteFun χ k v (siteL x z)) z
        (insL x (euclidSite (z - z0) x)) =
      fderiv ℝ (siteFun χ k v) (euclidSite z x) (euclidSite z x - v) := by
    intro k t₀ t₁ hk z
    rw [fderiv_site ((siteFun_contDiff χ hk v).differentiable (by simp)), ite_eq_left rfl]
    rfl
  have hR : ∀ z, R z = ‖euclidSite z x - v‖ := fun z => rfl
  refine EuclidPenaltyMoment.proof d j γ b _ W f G z0 x hb (by positivity) hW hfj hGj
    (fun z => ?_) (fun z => ?_) (fun z hz => ?_)
  · have h := site_force χ hw hv (euclidSite z x)
    dsimp only
    rw [dot_eq, hf, hfderiv hw]
    exact ⟨h.1, h.2.1⟩
  · have h := site_force χ hp hv (euclidSite z x)
    dsimp only
    have he : (fun u => W u - b⁻¹ * f u - G u) =
        fun z => siteFun χ (penDensity D penCut) v (siteL x z) := by
      rw [← hpen]
      funext u
      change W u - b⁻¹ * f u - (W u - b⁻¹ * f u - _) = _
      ring
    rw [dot_eq, he, hfderiv hp]
    exact h.1.trans h.2.1
  · have h := site_force χ hw hv (euclidSite z x)
    dsimp only
    rw [dot_eq, hf, hfderiv hw]
    refine h.2.2.trans ?_
    set w : Amb d := euclidSite z x with hwz
    have hfz : f z = siteFun χ (wallDensity D ψ N) v w := congrFun hf z
    have hs : wallApprox D ψ N (chordFun χ v w) = f z := by
      change _ = wallApprox D ψ N (radialChord χ w v)
      rw [radialChord_eq]
    have hprim : prim (wallDensity D ψ N) (chordFun χ v w) ≤ Aw * (1 + 2*j)^2 := by
      refine (hfirst N _).2.trans (mul_le_mul_of_nonneg_left ?_ hAw)
      rw [hs]
      refine pow_le_pow_left₀ ?_ (by linarith) 2
      rw [hfz]
      linarith [h.1]
    have hchord : chordFun χ v ((2 : ℝ) • w - v) ≤ Cc * 9 * (1 + R z ^ 2) := by
      refine (hup v _ hv.le).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCc
      have h1 : ‖(2 : ℝ) • w - v‖ ≤ 2 * ‖w - v‖ + ‖v‖ := by
        have he : (2 : ℝ) • w - v = (2 : ℝ) • (w - v) + v := by
          rw [smul_sub, two_smul ℝ v]
          abel
        rw [he]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_two]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [hR, ← hwz]
      nlinarith [sq_nonneg (2 * ‖w - v‖ - ‖v‖), norm_nonneg v, norm_nonneg (w - v)]
    have h0 : 0 ≤ chordFun χ v ((2 : ℝ) • w - v) := chordFun_nonneg χ hv _
    refine (mul_le_mul hprim hchord h0 (by positivity)).trans_eq ?_
    ring

end SigmaModel.ConditionalWallDerivatives
