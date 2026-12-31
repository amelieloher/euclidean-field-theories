module

public import Phi44Eps.Statements.S20.ChainStatements
public import Phi44Eps.Statements.S20.DerivativeStatements
import Phi44Eps.Proofs.S20.Derivatives.Bounds
import Phi44Eps.Proofs.S20.Derivatives.Pathwise
import Phi44Eps.Proofs.S20.Derivatives.Smooth
import Phi44Eps.Proofs.S20.Derivatives.Steps
import Phi44Eps.Proofs.S20.Identity.Flow
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Tangent.Driver
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Truncated
import Phi44Eps.Proofs.S9.ChainEquation.Unique

/-!
# Derivatives of the mean cubic function `ψ̄` in the coarse field

Paper `paper/phi44eps.tex`, Lemma 20.14, e.lower.dpsibar, line 9268. The mean of `u_t(x)³` given `h_0 = k` is a mean over the paths of the noise. For one path the first and the second difference in `k` are bounded in `Pathwise`. With e.lower.usize and
e.lower.size this gives the bounds for the differences of `ψ̄` with errors of higher order in the steps. `ψ̄` is of class `C²` (`Smooth`), so the derivatives have the same bounds.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs

namespace CoarseDeriv

open LowerTangent LowerIdentity Reversible.Wiener

variable {B : LowerBlock} {E : ℝ}

/-- For every level the mean of `u_t(x)³` is a mean over the paths, and the solutions are continuous in the path. -/
private theorem exists_paths (H : PathBounds B E) : ∃ F : B.Fld → WienerPath (TorusSite B.N) → ℝ → B.Fld,
    (∀ z k, IsChainPath B.N B.ε B.g B.lam (B.len 0) (pathOf z) k (F k z)) ∧
    ∀ t, 0 ≤ t → ∀ k, (Continuous fun z => F k z (B.len t)) ∧ (wienerMeasure (TorusSite B.N)).map (fun z => F k z (B.len t)) = B.stepLaw 0 t k := by
  choose F hF _ using fun (k : B.Fld) (z : WienerPath (TorusSite B.N)) => observationChainUnique B.N B.ε B.g B.lam (B.len 0) H.ε_pos.le H.ε_le H.param (B.len_pos H.r_pos 0) (pathOf z) (continuous_pathOf z) k
  refine ⟨F, fun z k => hF k z, fun t ht k => ⟨?_, ?_⟩⟩
  · exact continuous_solution H.ε_pos.le H.ε_le H.param (B.len_pos H.r_pos 0) (hF k) (LowerTangent.len_mem H.r_pos ht)
  · exact map_solution H.ε_pos.le H.ε_le H.param (B.len_pos H.r_pos 0) (hF k) (LowerTangent.len_mem H.r_pos ht)

/-- The mean of the function of the level `t`. -/
private noncomputable def level (B : LowerBlock) (x : TorusSite B.N) (t : ℝ) (k : B.Fld) : ℝ := B.σ t * ∫ k', B.u t k' x ^ 3 ∂B.stepLaw 0 t k

private theorem continuous_u_level (H : PathBounds B E) (t : ℝ) (x : TorusSite B.N) : Continuous fun k : B.Fld => B.u t k x :=
  (continuous_u H.ε_pos H.ε_le H.r_pos x).comp (continuous_const.prodMk continuous_id)

private theorem level_eq (H : PathBounds B E) {F : B.Fld → WienerPath (TorusSite B.N) → ℝ → B.Fld}
    (hF : ∀ t, 0 ≤ t → ∀ k, (Continuous fun z => F k z (B.len t)) ∧ (wienerMeasure (TorusSite B.N)).map (fun z => F k z (B.len t)) = B.stepLaw 0 t k) {t : ℝ} (ht : 0 ≤ t) (htl : t ≤ B.last)
    (x : TorusSite B.N) (k : B.Fld) : Integrable (fun z => B.σ t * B.u t (F k z (B.len t)) x ^ 3) (wienerMeasure (TorusSite B.N)) ∧
      level B x t k = ∫ z, B.σ t * B.u t (F k z (B.len t)) x ^ 3 ∂wienerMeasure (TorusSite B.N) := by
  obtain ⟨h1, h2⟩ := hF t ht k
  have hc : Continuous fun k : B.Fld => B.σ t * B.u t k x ^ 3 := continuous_const.mul ((continuous_u_level H t x).pow 3)
  obtain ⟨K, hK, hu⟩ := exists_u_bound H.ε_pos H.ε_le H.r_pos 0 B.last x
  have hi : Integrable (fun k' : B.Fld => B.σ t * B.u t k' x ^ 3) (B.stepLaw 0 t k) := by
    refine integrable_obsLaw H.param.1 _ _ k hc.measurable (C := |B.σ t| * K ^ 3) (m := 3) fun v => ?_
    rw [abs_mul, abs_pow, mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ((hu t ⟨ht, htl⟩ v).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) hK)) 3) (abs_nonneg _)
  rw [← h2] at hi
  refine ⟨(integrable_map_measure hc.aestronglyMeasurable h1.measurable.aemeasurable).1 hi, ?_⟩
  rw [level, ← integral_const_mul, ← h2, integral_map h1.measurable.aemeasurable hc.aestronglyMeasurable]

/-- A pointwise bound with the weight `ρ_t(x)²` gives a bound for the mean. -/
private theorem mean_rho_le (H : PathBounds B E) {F : B.Fld → WienerPath (TorusSite B.N) → ℝ → B.Fld}
    (hF : ∀ t, 0 ≤ t → ∀ k, (Continuous fun z => F k z (B.len t)) ∧ (wienerMeasure (TorusSite B.N)).map (fun z => F k z (B.len t)) = B.stepLaw 0 t k) {t : ℝ} (ht : 0 ≤ t) (htl : t ≤ B.last)
    (x : TorusSite B.N) (k : B.Fld) {Y : WienerPath (TorusSite B.N) → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ z, |Y z| ≤ c * B.ρ t (F k z (B.len t)) x ^ 2) :
    |∫ z, Y z ∂wienerMeasure (TorusSite B.N)| ≤ c * (E * B.ρ 0 k x ^ 2) := by
  obtain ⟨h1, h2⟩ := hF t ht k
  obtain ⟨h3, h4⟩ := H.size t ⟨ht, htl⟩ k x
  have hm : AEStronglyMeasurable (fun k' : B.Fld => B.ρ t k' x ^ 2) ((wienerMeasure (TorusSite B.N)).map fun z => F k z (B.len t)) :=
    ((MovingWeights.measurable_rho B t x).pow_const 2).aestronglyMeasurable
  rw [← h2] at h3 h4
  rw [integral_map h1.measurable.aemeasurable hm] at h4
  have h5 : Integrable (fun z => B.ρ t (F k z (B.len t)) x ^ 2) (wienerMeasure (TorusSite B.N)) := (integrable_map_measure hm h1.measurable.aemeasurable).1 h3
  refine (norm_integral_le_of_norm_le (h5.const_mul c) (.of_forall fun z => (Real.norm_eq_abs _).trans_le (h z))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h4 hc

/-- From the levels to `ψ̄`. -/
private theorem psiBar_eq (H : PathBounds B E) (x : TorusSite B.N) (k : B.Fld) : B.psiBar k x = -(1 / 3) * ∫ t in Ioc 0 B.last, level B x t k := by
  rw [LowerBlock.psiBar, intervalIntegral.integral_of_le (last_nonneg H.ε_pos)]
  rfl

private theorem third_integral_le (H : PathBounds B E) {f : ℝ → ℝ} {M : ℝ} (h : ∀ t ∈ Ioc 0 B.last, |f t| ≤ M) : |-(1 / 3) * ∫ t in Ioc 0 B.last, f t| ≤ M * B.last := by
  have hl := last_nonneg H.ε_pos
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 B.last) (f := f) (C := M) measure_Ioc_lt_top fun t ht => h t ht
  rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hl] at h1
  rw [abs_mul]
  refine (mul_le_mul (by norm_num : |(-(1 / 3) : ℝ)| ≤ 1) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem sigma_bound (H : PathBounds B E) : ∃ sig : ℝ, 0 ≤ sig ∧ ∀ t ∈ Icc 0 B.last, B.σ t ≤ sig := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuous_sigma (B := B) H.ε_pos H.r_pos).continuousOn (s := Icc 0 B.last)
  exact ⟨|C|, abs_nonneg C, fun t ht => (le_abs_self _).trans ((hC t ht).trans (le_abs_self C))⟩

/-- **The first bound.** -/
private theorem grad_psiBar_le (H : PathBounds B E) (x : TorusSite B.N) (k : B.Fld) (y : TorusSite B.N) :
    |B.grad 0 (fun k' => B.psiBar k' x) k y| ≤ 3 * E ^ 5 * B.ε * B.last * B.ρ 0 k x ^ 2 * B.lZero (x - y) := by
  have hE := one_pos.trans_le H.one_le
  have hε := H.ε_pos
  have hl := last_nonneg H.ε_pos
  obtain ⟨F, hV, hF⟩ := exists_paths H
  obtain ⟨sig, hsig0, hsig⟩ := sigma_bound H
  have hΛ : 0 < B.lZero (x - y) := (slow_lZero H.ε_pos H.ε_le H.r_pos y).pos x
  set L := E ^ 3 * B.lZero (x - y) with hL
  have hL0 : 0 < L := by positivity
  set Q := 3 * L ^ 2 + L ^ 3 with hQ
  have hQ0 : 0 < Q := by positivity
  refine lineDeriv_le_of_step (Q := Q * (sig + E * B.ε) * (E * B.ρ 0 k x ^ 2) * B.last) ((contDiff_psiBar H.ε_pos H.ε_le H.param H.r_pos x).differentiable two_ne_zero k) fun s hs => ?_
  have hi (k : B.Fld) : IntegrableOn (fun t => level B x t k) (Ioc 0 B.last) := integrableOn_cube H.ε_pos H.ε_le H.param H.r_pos x k
  rw [psiBar_eq H, psiBar_eq H, ← mul_sub, ← integral_sub (hi _) (hi _)]
  have hs0 := hs.1
  refine (third_integral_le H (M := (s * (3 * L * (E * B.ε)) + s ^ 2 * (Q * (sig + E * B.ε))) * (E * B.ρ 0 k x ^ 2)) fun t ht => ?_).trans_eq (by rw [hL]; ring)
  have ht' := Ioc_subset_Icc_self ht
  obtain ⟨i1, e1⟩ := level_eq H hF ht'.1 ht'.2 x (k + s • cutColumn B.N B.ε (B.len 0) y)
  obtain ⟨i2, e2⟩ := level_eq H hF ht'.1 ht'.2 x k
  obtain ⟨hσ, hsq⟩ := H.square t ht'
  rw [e1, e2, ← integral_sub i1 i2]
  refine mean_rho_le H hF ht'.1 ht'.2 x k (by positivity) fun z => ?_
  set w := B.u t (F k z (B.len t)) x
  set A := B.u t (F (k + s • cutColumn B.N B.ε (B.len 0) y) z (B.len t)) x - w with hA
  have h1 : |A| ≤ s * L := step_one H (continuous_pathOf z) (hV z) ht'.1 ht'.2 k y x hs0.le
  have h2 := cube_step_one (w := w) hs hL0.le h1
  have hρ := MovingWeights.one_le_rho H.r_pos t (F k z (B.len t)) x
  have h3 := (hsq (F k z (B.len t)) x).2
  have h4 : B.σ t * (1 + w ^ 2) ≤ (sig + E * B.ε) * B.ρ t (F k z (B.len t)) x ^ 2 := by
    have h5 : B.σ t ≤ sig * B.ρ t (F k z (B.len t)) x ^ 2 := (hsig t ht').trans (le_mul_of_one_le_right hsig0 (one_le_pow₀ hρ))
    calc _ = B.σ t + B.σ t * w ^ 2 := by ring
      _ ≤ _ := (add_le_add h5 h3).trans_eq (by ring)
  have e : B.u t (F (k + s • cutColumn B.N B.ε (B.len 0) y) z (B.len t)) x = w + A := by rw [hA]; ring
  rw [e, ← mul_sub, abs_mul, abs_of_nonneg hσ]
  calc _ ≤ B.σ t * (s * (3 * L * w ^ 2) + s ^ 2 * (Q * (1 + w ^ 2))) := mul_le_mul_of_nonneg_left h2 hσ
    _ = s * (3 * L) * (B.σ t * w ^ 2) + s ^ 2 * Q * (B.σ t * (1 + w ^ 2)) := by ring
    _ ≤ s * (3 * L) * (E * B.ε * B.ρ t (F k z (B.len t)) x ^ 2) + s ^ 2 * Q * ((sig + E * B.ε) * B.ρ t (F k z (B.len t)) x ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) (mul_le_mul_of_nonneg_left h4 (by positivity))
    _ = _ := by ring

/-- **The second bound.** -/
private theorem gradTwo_psiBar_le (H : PathBounds B E) (x : TorusSite B.N) (k : B.Fld) (y y' : TorusSite B.N) :
    |B.gradTwo (fun k' => B.psiBar k' x) k y y'| ≤ 12 * E ^ 11 * B.ε * B.last * B.r₀ ^ ((3 - B.α) / 2) * B.ρ 0 k x ^ 2 * B.lZero (x - y) * B.lZero (x - y') := by
  have hE := one_pos.trans_le H.one_le
  have hε := H.ε_pos
  have hr := H.r_pos
  have hα := LowerKernel.alpha_bounds H.ε_pos H.ε_le
  have hl := last_nonneg H.ε_pos
  obtain ⟨F, hV, hF⟩ := exists_paths H
  obtain ⟨sig, hsig0, hsig⟩ := sigma_bound H
  have hΛ : 0 < B.lZero (x - y) := (slow_lZero H.ε_pos H.ε_le H.r_pos y).pos x
  have hΛ' : 0 < B.lZero (x - y') := (slow_lZero H.ε_pos H.ε_le H.r_pos y').pos x
  have hγ : 0 < B.r₀ ^ ((3 - B.α) / 2) := Real.rpow_pos_of_pos hr _
  set γ := B.r₀ ^ ((3 - B.α) / 2) with hγe
  set L := E ^ 3 * B.lZero (x - y) with hL
  set L' := E ^ 3 * B.lZero (x - y') with hL'
  set M := 2 * E ^ 9 * γ * (B.lZero (x - y) * B.lZero (x - y')) with hM
  have hL0 : 0 < L := by positivity
  have hL0' : 0 < L' := by positivity
  have hM0 : 0 < M := by positivity
  set Q := 3 * (L * L') * (L + L') + 3 * M * (2 * (L + L') + 2 * (L + L') ^ 2) + 3 * M ^ 2 * (1 + 2 * (L + L')) + M ^ 3 with hQ
  have hQ0 : 0 < Q := by positivity
  refine lineDeriv_two_le_of_step (Q := Q * (sig + E * B.ε) * (E * B.ρ 0 k x ^ 2) * B.last) (contDiff_psiBar H.ε_pos H.ε_le H.param H.r_pos x) fun s hs s' hs' => ?_
  have hi (k : B.Fld) : IntegrableOn (fun t => level B x t k) (Ioc 0 B.last) := integrableOn_cube H.ε_pos H.ε_le H.param H.r_pos x k
  have hi2 (k k' : B.Fld) : IntegrableOn (fun t => level B x t k - level B x t k') (Ioc 0 B.last) := (hi k).sub (hi k')
  rw [psiBar_eq H, psiBar_eq H, psiBar_eq H, psiBar_eq H, ← mul_sub, ← mul_sub, ← mul_sub, ← integral_sub (hi _) (hi _), ← integral_sub (hi _) (hi _), ← integral_sub (hi2 _ _) (hi2 _ _)]
  have hs0 := hs.1
  have hs0' := hs'.1
  have hρ0 := one_pos.trans_le (MovingWeights.one_le_rho hr 0 k x)
  have hmain : E ^ 6 + E ^ 9 ≤ 2 * E ^ 9 := by linarith [pow_le_pow_right₀ H.one_le (show 6 ≤ 9 by norm_num)]
  refine (third_integral_le H (M := (s * s' * (6 * (L * L') * (E * B.ε * γ) + 3 * M * (E * B.ε)) + s * s' * (s + s') * (Q * (sig + E * B.ε))) * (E * B.ρ 0 k x ^ 2)) fun t ht => ?_).trans ?_
  · have ht' := Ioc_subset_Icc_self ht
    obtain ⟨i1, e1⟩ := level_eq H hF ht'.1 ht'.2 x (k + s • cutColumn B.N B.ε (B.len 0) y + s' • cutColumn B.N B.ε (B.len 0) y')
    obtain ⟨i2, e2⟩ := level_eq H hF ht'.1 ht'.2 x (k + s • cutColumn B.N B.ε (B.len 0) y)
    obtain ⟨i3, e3⟩ := level_eq H hF ht'.1 ht'.2 x (k + s' • cutColumn B.N B.ε (B.len 0) y')
    obtain ⟨i4, e4⟩ := level_eq H hF ht'.1 ht'.2 x k
    obtain ⟨hσ, hsq⟩ := H.square t ht'
    have i5 : Integrable (fun z => B.σ t * B.u t (F (k + s • cutColumn B.N B.ε (B.len 0) y + s' • cutColumn B.N B.ε (B.len 0) y') z (B.len t)) x ^ 3 -
        B.σ t * B.u t (F (k + s • cutColumn B.N B.ε (B.len 0) y) z (B.len t)) x ^ 3) (wienerMeasure (TorusSite B.N)) := i1.sub i2
    have i6 : Integrable (fun z => B.σ t * B.u t (F (k + s' • cutColumn B.N B.ε (B.len 0) y') z (B.len t)) x ^ 3 - B.σ t * B.u t (F k z (B.len t)) x ^ 3) (wienerMeasure (TorusSite B.N)) := i3.sub i4
    rw [e1, e2, e3, e4, ← integral_sub i1 i2, ← integral_sub i3 i4, ← integral_sub i5 i6]
    refine mean_rho_le H hF ht'.1 ht'.2 x k (by positivity) fun z => ?_
    set w := B.u t (F k z (B.len t)) x
    set a := B.u t (F (k + s • cutColumn B.N B.ε (B.len 0) y) z (B.len t)) x - w with ha
    set b := B.u t (F (k + s' • cutColumn B.N B.ε (B.len 0) y') z (B.len t)) x - w with hb
    set d := (B.u t (F (k + s • cutColumn B.N B.ε (B.len 0) y + s' • cutColumn B.N B.ε (B.len 0) y') z (B.len t)) x - B.u t (F (k + s • cutColumn B.N B.ε (B.len 0) y) z (B.len t)) x) - b with hd
    have h1 : |a| ≤ s * L := step_one H (continuous_pathOf z) (hV z) ht'.1 ht'.2 k y x hs0.le
    have h1' : |b| ≤ s' * L' := step_one H (continuous_pathOf z) (hV z) ht'.1 ht'.2 k y' x hs0'.le
    have h1'' : |d| ≤ s * (s' * M) := step_two H (continuous_pathOf z) (hV z) ht'.1 ht'.2 k y y' x hs0.le hs0'
    have h2 := cube_step_two (w := w) hs hs' hL0.le hL0'.le hM0.le h1 h1' h1''
    have hρ := MovingWeights.one_le_rho H.r_pos t (F k z (B.len t)) x
    obtain ⟨h6, h3⟩ := hsq (F k z (B.len t)) x
    set ρ := B.ρ t (F k z (B.len t)) x
    have h4 : B.σ t * (1 + w ^ 2) ≤ (sig + E * B.ε) * ρ ^ 2 := by
      have h5 : B.σ t ≤ sig * ρ ^ 2 := (hsig t ht').trans (le_mul_of_one_le_right hsig0 (one_le_pow₀ hρ))
      calc _ = B.σ t + B.σ t * w ^ 2 := by ring
        _ ≤ _ := (add_le_add h5 h3).trans_eq (by ring)
    have h7 : B.σ t * |w| ≤ E * B.ε * γ * ρ ^ 2 := by
      have h8 : B.len t ^ ((3 - B.α) / 2) ≤ γ := by
        refine Real.rpow_le_rpow (B.len_pos hr t).le ?_ (by linarith [hα.2])
        have h9 := LowerKernel.len_anti hr ht'.1
        rwa [show B.len 0 = B.r₀ by rw [LowerBlock.len, neg_zero, Real.exp_zero, mul_one]] at h9
      have h10 : ρ ≤ ρ ^ 2 := le_self_pow₀ hρ two_ne_zero
      have hρ1 : 0 ≤ ρ := zero_le_one.trans hρ
      refine h6.trans ?_
      gcongr
    have e : B.σ t * B.u t (F (k + s • cutColumn B.N B.ε (B.len 0) y + s' • cutColumn B.N B.ε (B.len 0) y') z (B.len t)) x ^ 3 - B.σ t * B.u t (F (k + s • cutColumn B.N B.ε (B.len 0) y) z (B.len t)) x ^ 3 -
        (B.σ t * B.u t (F (k + s' • cutColumn B.N B.ε (B.len 0) y') z (B.len t)) x ^ 3 - B.σ t * w ^ 3) = B.σ t * (((w + a + b + d) ^ 3 - (w + a) ^ 3) - ((w + b) ^ 3 - w ^ 3)) := by
      rw [hd, ha, hb]
      ring
    rw [e, abs_mul, abs_of_nonneg hσ]
    calc _ ≤ B.σ t * (s * s' * (6 * (L * L') * |w| + 3 * M * w ^ 2) + s * s' * (s + s') * (Q * (1 + w ^ 2))) := mul_le_mul_of_nonneg_left h2 hσ
      _ = s * s' * (6 * (L * L') * (B.σ t * |w|) + 3 * M * (B.σ t * w ^ 2)) + s * s' * (s + s') * Q * (B.σ t * (1 + w ^ 2)) := by ring
      _ ≤ s * s' * (6 * (L * L') * (E * B.ε * γ * ρ ^ 2) + 3 * M * (E * B.ε * ρ ^ 2)) + s * s' * (s + s') * Q * ((sig + E * B.ε) * ρ ^ 2) := by gcongr
      _ = _ := by ring
  · have e : (s * s' * (6 * (L * L') * (E * B.ε * γ) + 3 * M * (E * B.ε)) + s * s' * (s + s') * (Q * (sig + E * B.ε))) * (E * B.ρ 0 k x ^ 2) * B.last =
        s * s' * (6 * (E ^ 6 + E ^ 9) * (E ^ 2 * B.ε * B.last * γ * B.ρ 0 k x ^ 2 * B.lZero (x - y) * B.lZero (x - y'))) + s * s' * (s + s') * (Q * (sig + E * B.ε) * (E * B.ρ 0 k x ^ 2) * B.last) := by
      rw [hM, hL, hL']
      ring
    rw [e]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    calc _ ≤ 6 * (2 * E ^ 9) * (E ^ 2 * B.ε * B.last * γ * B.ρ 0 k x ^ 2 * B.lZero (x - y) * B.lZero (x - y')) := by gcongr
      _ = _ := by ring

end CoarseDeriv

open CoarseDeriv

/-- **Lemma 20.14, the mean cubic function** (`Phi44Eps.LowerDerivatives.partCubic.Stmt`, e.lower.dpsibar, line 9268). -/
theorem lowerDerivativesCubic_of (_h1 : Phi44Eps.LowerResponse.Stmt) (_h2 : Phi44Eps.LowerFluctuation.Stmt) (h3 : Phi44Eps.LowerSquareSize.Stmt) : Phi44Eps.LowerDerivatives.partCubic.Stmt := by
  refine (eventually_pathBounds h3).mono fun Cw h G => (h G).mono fun S _ h => ?_
  obtain ⟨C, hC, h⟩ := h
  refine ⟨11 * C + 4, by positivity, fun cΞ hcΞ => ?_⟩
  obtain ⟨e, he, h⟩ := h cΞ hcΞ
  refine ⟨e, he, fun B R hBc hB x => ?_⟩
  obtain ⟨hΞ, H⟩ := h B R hBc hB
  have hΞ0 : 0 < B.Ξ := two_pos.trans_le hΞ
  have hE := one_pos.trans_le H.one_le
  have hε := H.ε_pos
  have hl := LowerIdentity.last_nonneg H.ε_pos
  have hK : B.last ≤ B.K := by rw [LowerBlock.last]; linarith
  have hc : 12 * (B.Ξ ^ C) ^ 11 ≤ B.Ξ ^ (11 * C + 4) := by
    rw [Real.rpow_add hΞ0, mul_comm (12 : ℝ), ← Real.rpow_natCast, ← Real.rpow_mul hΞ0.le, show C * ((11 : ℕ) : ℝ) = 11 * C by push_cast; ring]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hΞ0 _).le
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (by norm_num : (12 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ two_pos.le hΞ 4)
  have hc' : 3 * (B.Ξ ^ C) ^ 5 ≤ B.Ξ ^ (11 * C + 4) := by
    refine le_trans ?_ hc
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ H.one_le (by norm_num)) (by positivity) (by norm_num)
  refine ⟨contDiff_psiBar H.ε_pos H.ε_le H.param H.r_pos x, fun k y y' => ⟨(grad_psiBar_le H x k y).trans ?_, (gradTwo_psiBar_le H x k y y').trans ?_⟩⟩
  all_goals
    have hΛ : 0 < B.lZero (x - y) := (slow_lZero H.ε_pos H.ε_le H.r_pos y).pos x
    have hΛ' : 0 < B.lZero (x - y') := (slow_lZero H.ε_pos H.ε_le H.r_pos y').pos x
    have hγ : 0 < B.r₀ ^ ((3 - B.α) / 2) := Real.rpow_pos_of_pos H.r_pos _
    gcongr

end Phi44Eps.Proofs
