module

public import SigmaModel.Proofs.Stiff.Convexity.Primitives
public import SigmaModel.Defs.Stiff.Potential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv

/-!
# The densities of the extended penalty and of the approximate wall

P2:L2483–2486. Both second derivatives are smooth, nonnegative and supported in a compact
part of the positive half line, so that the two site terms are twice primitives.
-/

public section

namespace SigmaModel.ConditionalConvexity

open MeasureTheory Set Filter intervalIntegral SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

/-- The second derivative of the extended penalty. -/
@[expose] noncomputable def penDensity (D : Tests)
    (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) (r : ℝ) : ℝ :=
  χ.f r * deriv (deriv fun r => D.ζ * D.B (D.kpen*D.δ) (Real.sqrt (2*r))) r

/-- The second derivative of the approximate wall. -/
@[expose] noncomputable def wallDensity (D : Tests) (ψ : PassProfile 1 2) (M : ℕ)
    (r : ℝ) : ℝ :=
  if r < 2*D.σ^2 then deriv (deriv D.wall) r * (1-ψ.f (M*(2*D.σ^2-r))) else 0

theorem penExtension_eq (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2)) :
    penExtension D χ = twicePrim (penDensity D χ) := by
  funext s
  unfold penExtension twicePrim
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [penDensity, mul_assoc]

theorem wallApprox_eq (D : Tests) (ψ : PassProfile 1 2) (M : ℕ) :
    wallApprox D ψ M = twicePrim (wallDensity D ψ M) := rfl

/-- The growth integrand of the penalty is smooth, nonnegative and flat below one. -/
private theorem rate_facts (p : PassProfile 1 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => (1 - p.f v) / v) ∧ (∀ v, 0 ≤ (1 - p.f v) / v) ∧
      ∀ v ≤ 1, (1 - p.f v) / v = 0 := by
  have h0 : ∀ v ≤ 1, (1 - p.f v) / v = 0 := fun v hv => by
    rw [p.one v hv, sub_self, zero_div]
  refine ⟨?_, fun v => ?_, h0⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv : v < 1
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hv] with w hw
      exact h0 w hw.le
    · have hv0 : v ≠ 0 := (lt_of_lt_of_le one_pos (not_lt.mp hv)).ne'
      exact (contDiffAt_const.sub p.smooth.contDiffAt).div contDiffAt_id hv0
  · rcases le_total v 1 with hv | hv
    · exact (h0 v hv).ge
    · exact div_nonneg (sub_nonneg.mpr (p.bounds v).2) (zero_le_one.trans hv)

/-- The penalty density is supported above its radius. -/
theorem penDensity_density (D : Tests) (χ : PassProfile (2*D.σ^2) (4*D.σ^2))
    (hζ : 0 < D.ζ) (hs : 0 < D.kpen*D.δ) :
    Density (penDensity D χ) (D.kpen*D.δ) (max (D.kpen*D.δ) (4*D.σ^2)) := by
  set s := D.kpen*D.δ with hsdef
  set ρ : ℝ → ℝ := fun v => (1 - D.penProfile.f v) / v with hρ
  obtain ⟨hρs, hρ0, hρz⟩ := rate_facts D.penProfile
  set Γ : ℝ → ℝ := fun u => Real.exp ((1/4) * prim ρ u) with hΓ
  have hΓs : ContDiff ℝ (⊤ : ℕ∞) Γ := (contDiff_const.mul (contDiff_prim hρs)).exp
  have hΓd : ∀ u, HasDerivAt Γ (Γ u * ((1/4) * ρ u)) u := fun u =>
    ((hasDerivAt_prim hρs.continuous u).const_mul (1/4)).exp
  have hprim : ∀ u ≤ 1, prim ρ u = 0 := by
    intro u hu
    unfold prim
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro v hv
      exact hρz v (hv.2.trans (max_le zero_le_one hu))
  set g : ℝ → ℝ := fun v => Γ (v/s) - 1 with hg
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := (hΓs.comp (contDiff_id.div_const s)).sub contDiff_const
  have hgd : ∀ v, HasDerivAt g (Γ (v/s) * ((1/4) * ρ (v/s)) * (1/s)) v := by
    intro v
    have h1 : HasDerivAt (fun x : ℝ => x/s) (1/s) v := (hasDerivAt_id v).div_const s
    have h2 : HasDerivAt (Γ ∘ fun x : ℝ => x/s) (Γ (v/s) * ((1/4) * ρ (v/s)) * (1/s)) v :=
      (hΓd (v/s)).comp v h1
    exact h2.sub_const 1
  have hg0 : ∀ v ≤ s, g v = 0 := by
    intro v hv
    have : v/s ≤ 1 := (div_le_one hs).mpr hv
    simp only [hg, hΓ, hprim _ this, mul_zero, Real.exp_zero, sub_self]
  have hf : (fun r => D.ζ * D.B s (Real.sqrt (2*r))) = fun r => D.ζ * prim g r := by
    funext r
    congr 1
    change (∫ v in (0 : ℝ)..(Real.sqrt (2*r))^2/2, g v) = prim g r
    rcases le_total 0 r with hr | hr
    · rw [Real.sq_sqrt (by linarith), mul_div_cancel_left₀ _ two_ne_zero]
      rfl
    · rw [Real.sqrt_eq_zero'.mpr (by linarith)]
      have : prim g r = 0 := by
        unfold prim
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
        · simp
        · intro v hv
          exact hg0 v (hv.2.trans (max_le hs.le (hr.trans hs.le)))
      rw [this]
      simp
  have hdd : deriv (deriv fun r => D.ζ * D.B s (Real.sqrt (2*r))) =
      fun v => D.ζ * (Γ (v/s) * ((1/4) * ρ (v/s)) * (1/s)) := by
    have e1 : deriv (fun r => D.ζ * D.B s (Real.sqrt (2*r))) = fun r => D.ζ * g r := by
      rw [hf]
      funext r
      exact ((hasDerivAt_prim hgs.continuous r).const_mul D.ζ).deriv
    rw [e1]
    funext v
    exact ((hgd v).const_mul D.ζ).deriv
  have heq : penDensity D χ =
      fun r => χ.f r * (D.ζ * (Γ (r/s) * ((1/4) * ρ (r/s)) * (1/s))) := by
    funext r
    rw [penDensity, ← hsdef, hdd]
  rw [heq]
  refine ⟨?_, fun t => ?_, hs, le_max_left _ _, fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) fun r : ℝ => r/s := contDiff_id.div_const s
    exact χ.smooth.mul (contDiff_const.mul
      (((hΓs.comp h1).mul (contDiff_const.mul (hρs.comp h1))).mul contDiff_const))
  · have := hρ0 (t/s)
    have hΓ0 : 0 ≤ Γ (t/s) := (Real.exp_pos _).le
    exact mul_nonneg (χ.bounds t).1 (mul_nonneg hζ.le (mul_nonneg
      (mul_nonneg hΓ0 (mul_nonneg (by norm_num) this)) (one_div_pos.mpr hs).le))
  · have : ρ (t/s) = 0 := hρz _ ((div_le_one hs).mpr ht)
    simp [this]
  · rw [χ.zero t ((le_max_right _ _).trans ht), zero_mul]

/-- The wall density is supported between a quarter and twice the square radius. -/
theorem wallDensity_density (D : Tests) (hD : D.Valid) (ψ : PassProfile 1 2) {M : ℕ}
    (hM : 1 ≤ M) : Density (wallDensity D ψ M) (D.σ^2/4) (2*D.σ^2) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hσ, _, _, _, hws, hwm, hwc, hw0, _⟩ := hD
  have hσ2 : 0 < D.σ^2 := pow_pos hσ 2
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set A := 2*D.σ^2 with hA
  have hd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv D.wall) (Iio A) :=
    hws.deriv_of_isOpen isOpen_Iio le_rfl
  have hd2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv D.wall)) (Iio A) :=
    hd1.deriv_of_isOpen isOpen_Iio le_rfl
  have hdiff : ∀ x ∈ Iio A, DifferentiableAt ℝ D.wall x := fun x hx =>
    (hws.differentiableOn (by simp) x hx).differentiableAt (isOpen_Iio.mem_nhds hx)
  have hmono : MonotoneOn (deriv D.wall) (Iio A) := hwc.monotoneOn_deriv hdiff
  have hpos : ∀ x < A, 0 ≤ deriv (deriv D.wall) x := by
    intro x hx
    rw [← derivWithin_of_isOpen isOpen_Iio hx]
    exact hmono.derivWithin_nonneg
  have hzero : ∀ x < D.σ^2/2, deriv (deriv D.wall) x = 0 := by
    intro x hx
    have h1 : ∀ y < D.σ^2/2, deriv D.wall y = 0 := by
      intro y hy
      have : D.wall =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds hy] with z hz
        exact hw0 z hz.le
      rw [this.deriv_eq]
      simp
    have : deriv D.wall =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_lt_nhds hx] with z hz
      exact h1 z hz
    rw [this.deriv_eq]
    simp
  have hcut : ∀ t, A - 1/(M : ℝ) ≤ t → 1 - ψ.f (M*(A-t)) = 0 := by
    intro t ht
    have : (M : ℝ) * (A - t) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (show A - t ≤ 1/(M : ℝ) by linarith) hM0.le
      rwa [mul_one_div_cancel hM0.ne'] at h
    rw [ψ.one _ this, sub_self]
  refine ⟨?_, fun t => ?_, by positivity, by linarith, fun t ht => ?_, fun t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < A
    · have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun r => deriv (deriv D.wall) r * (1 - ψ.f (M*(A-r)))) x := by
        refine (hd2.contDiffAt (isOpen_Iio.mem_nhds hx)).mul (contDiffAt_const.sub ?_)
        exact ψ.smooth.contDiffAt.comp x
          (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_lt_nhds hx] with r hr
      rw [wallDensity, ← hA, ite_eq_left hr]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : A - 1/(M : ℝ) < x :=
        lt_of_lt_of_le (sub_lt_self _ (one_div_pos.mpr hM0)) (not_lt.mp hx)
      filter_upwards [eventually_gt_nhds this] with r hr
      rw [wallDensity, ← hA]
      split_ifs
      · rw [hcut r hr.le, mul_zero]
      · rfl
  · rw [wallDensity, ← hA]
    split_ifs with h
    · exact mul_nonneg (hpos t h) (sub_nonneg.mpr (ψ.bounds _).2)
    · exact le_rfl
  · rw [wallDensity, ← hA]
    split_ifs
    · rw [hzero t (by linarith), zero_mul]
    · rfl
  · rw [wallDensity, ← hA, ite_eq_right (not_lt.mpr ht)]

/-- The sum of the penalty and the divided wall. -/
theorem Density.add_div {k l : ℝ → ℝ} {a₀ a₁ c₀ c₁ b : ℝ} (hk : Density k a₀ a₁)
    (hl : Density l c₀ c₁) (hb : 0 < b) :
    Density (fun t => k t + l t / b) (min a₀ c₀) (max a₁ c₁) where
  smooth := hk.smooth.add (hl.smooth.div_const b)
  nonneg t := add_nonneg (hk.nonneg t) (div_nonneg (hl.nonneg t) hb.le)
  pos := lt_min hk.pos hl.pos
  le := (min_le_left _ _).trans (hk.le.trans (le_max_left _ _))
  low t ht := by
    simp [hk.low t (ht.trans (min_le_left _ _)), hl.low t (ht.trans (min_le_right _ _))]
  high t ht := by
    simp [hk.high t ((le_max_left _ _).trans ht), hl.high t ((le_max_right _ _).trans ht)]

end SigmaModel.ConditionalConvexity
