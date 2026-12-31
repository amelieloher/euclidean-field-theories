module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Proofs.S1314.InfVol.KernelLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.Finite

/-!
# Response identities and bounds for Lemma 13.7

On each fixed length interval all scale bounds hold at sufficiently large
depth. For convergence of the inverse wave norm, a bound on the derivative
of the response coefficient on this interval suffices.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Phi44.Proofs.InfVol

/-- Identify the scalar of the response family with the dynamical symbol. -/
theorem response_number_eq {L : ℕ} [NeZero L] {mass g : ℝ} (hg : 0 < g)
    {j : TorusSite L} {A : ℝ → ℝ} {Z : ℝ → TorusField L → ℂ}
    {G : ℝ → TorusField L → TorusSite L → ℂ}
    (hU : ResponseFamily.ExistsUnique.Stmt)
    (hA : IsResponseFamily (torusGibbs L mass g) (wave j) (waveCoeff j) A Z G)
    {B : ℝ → ℝ}
    (hB : ∀ R, 0 < R → ∃ z f, IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) R (B R) z f)
    (R : ℝ) (hR : 0 < R) : A R = B R := by
  classical
  have hex (r : ℝ) : ∃ z f, 0 < r → IsResponse (torusGibbs L mass g) (wave j) (waveCoeff j) r (B r) z f := by
    by_cases hr : 0 < r
    · obtain ⟨z, f, hz⟩ := hB r hr
      exact ⟨z, f, fun _ => hz⟩
    · exact ⟨0, 0, fun h => (hr h).elim⟩
  choose z f hf using hex
  exact ((hU L mass g hg j).2.2.2 A B Z z G f hA hf R hR).1

private theorem alpha_bound {α : ℝ → ℝ} {D C R : ℝ} (hR : 1 ≤ R)
    (h₁ : α 1 ≤ D)
    (hd : ∀ r ∈ Icc 1 R, ∃ d : ℝ, HasDerivAt α d r ∧ ‖d‖ ≤ C) :
    α R ≤ D + C * (R - 1) := by
  choose! d hd hbound using hd
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hr => (hd r hr).hasDerivWithinAt)
    (fun r hr => hbound r (Ico_subset_Icc_self hr)) R ⟨hR, le_rfl⟩
  have hle := (Real.le_norm_self (α R - α 1)).trans h
  linarith only [hle, h₁]

/-- At every fixed radius at least one, (e.gradZ) and (e.Wall) give a depth
eventual bound linear in the radius, using a uniform bound on the couplings. -/
theorem eventually_responseCoeff_bound {D : TunedSetup} {g : ℝ} (T : TunedFlow D g)
    (hb : 1 < D.b) (hg : 0 < g) (hI : ResponseIdentities.Stmt)
    {C₀ C₁ U : ℝ}
    (hCoupling : ∀ M, 1 ≤ M → ∀ m ≤ M, 0 ≤ T.coup M m ∧ T.coup M m ≤ U)
    (ks : ∀ M, TorusSite (D.side M)) (A : ℕ → ℝ → ℝ)
    (Z : ∀ M, ℝ → TorusField (D.side M) → ℂ)
    (G : ∀ M, ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
    (hResp : ∀ M, 1 ≤ M → IsResponseFamily (T.gibbs M) (wave (ks M)) (waveCoeff (ks M)) (A M) (Z M) (G M))
    (hsmall : ∀ M, 1 ≤ M →
      1 ≤ responseCoeff (T.gibbs M) (wave (ks M)) (Z M 1) ∧
        responseCoeff (T.gibbs M) (wave (ks M)) (Z M 1) - 1 ≤ C₀ * g ^ 2)
    (hband : ∀ m, ∀ᶠ M in atTop, ∀ r ∈ Icc (D.ell m) (D.ell (m + 1)),
      sqNorm (T.gibbs M) (nonlinearResponse (T.gibbs M) (wave (ks M)) (Z M r)) ≤
        ENNReal.ofReal ((C₁ * T.coup M m * r) ^ 2))
    (hC₁ : 0 ≤ C₁) {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ M in atTop,
      responseCoeff (T.gibbs M) (wave (ks M)) (Z M R) ≤
        1 + C₀ * g ^ 2 + 2 * (C₁ * U) ^ 2 * (R - 1) := by
  have hb' : (1 : ℝ) < D.b := by exact_mod_cast hb
  obtain ⟨m₀, _, hRmax⟩ := exists_nat_pow_near hR hb'
  have hex (r : ℝ) (hr : r ∈ Icc 1 R) :
      ∃ m ∈ Finset.range (m₀ + 1), r ∈ Icc (D.ell m) (D.ell (m + 1)) := by
    obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hr.1 hb'
    have hlt : m < m₀ + 1 := by
      by_contra! h
      exact (not_lt_of_ge ((pow_le_pow_right₀ hb'.le h).trans (hm.trans hr.2))) hRmax
    exact ⟨m, Finset.mem_range.mpr hlt, hm, hm'.le⟩
  have hall := (eventually_all_finset (Finset.range (m₀ + 1))).mpr (fun m _ => hband m)
  filter_upwards [hall, eventually_ge_atTop (m₀ + 1), eventually_ge_atTop (1 : ℕ)] with M hM hMlarge hMpos
  apply alpha_bound hR (by linarith only [(hsmall M hMpos).2])
  intro r hr
  obtain ⟨m, hm, hmr⟩ := hex r hr
  have hmM : m ≤ M := ((Finset.mem_range.mp hm).le.trans hMlarge)
  have hc := hCoupling M hMpos m hmM
  have hr₀ : 0 < r := zero_lt_one.trans_le hr.1
  let W := (sqNorm (T.gibbs M) (nonlinearResponse (T.gibbs M) (wave (ks M)) (Z M r))).toReal
  have hW : W ≤ (C₁ * T.coup M m * r) ^ 2 := by
    simpa only [W, ENNReal.toReal_ofReal (sq_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM m hm r hmr)
  refine ⟨2 * W / r ^ 3,
    (hI (D.side M) (T.lam M) g hg (ks M) (A M) (Z M) (G M) (hResp M hMpos) r hr₀).2.2.2.2.1, ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [W]; positivity)]
  have hs : (C₁ * T.coup M m) ^ 2 ≤ (C₁ * U) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hC₁ hc.1) (mul_le_mul_of_nonneg_left hc.2 hC₁) 2
  apply (div_le_iff₀ (pow_pos hr₀ 3)).mpr
  calc
    2 * W ≤ 2 * (C₁ * T.coup M m * r) ^ 2 := mul_le_mul_of_nonneg_left hW (by norm_num)
    _ = 2 * (C₁ * T.coup M m) ^ 2 * r ^ 2 := by ring
    _ ≤ 2 * (C₁ * U) ^ 2 * r ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (sq_nonneg _)
    _ ≤ 2 * (C₁ * U) ^ 2 * r ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.1 (by norm_num)) (by positivity)

/-- A family with a vanishing large-radius error has the same limit as the
large-radius limit of the limiting symbols. -/
theorem tendsto_of_radius_approximation {a : ℕ → ℝ} {A : ℕ → ℝ → ℝ}
    {B e : ℝ → ℝ} {c : ℝ}
    (hB : Tendsto B atTop (𝓝 c)) (he : Tendsto e atTop (𝓝 0))
    (hAB : ∀ R ≥ 1, Tendsto (fun M => A M R) atTop (𝓝 (B R)))
    (ha : ∀ R ≥ 1, ∀ᶠ M in atTop, dist (a M) (A M R) ≤ e R) :
    Tendsto a atTop (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨R, hR, hBR, heR⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and ((Metric.tendsto_nhds.mp hB _ hε').and
      (he.eventually_lt_const hε'))).exists
  filter_upwards [ha R hR, Metric.tendsto_nhds.mp (hAB R hR) _ hε'] with M hM hA
  have htri := dist_triangle (a M) (A M R) c
  have htri' := dist_triangle (A M R) (B R) c
  linarith only [hM, hA, htri, htri', hBR, heR]

/-- Differentiate the product in (e.identities) with respect to the radius. -/
theorem response_derivative_value {α A : ℝ → ℝ} {x R d w : ℝ} (hR : 0 < R)
    (he : ∀ r, 0 < r → A r = x + (r ^ 2)⁻¹ * α r)
    (hA : HasDerivAt A d R) (hα : HasDerivAt α (2 * w / R ^ 3) R) :
    w = R ^ 3 / 2 * (2 * R * (A R - x) + R ^ 2 * d) := by
  have hprod : HasDerivAt (fun r => r ^ 2 * (A r - x)) (2 * R * (A R - x) + R ^ 2 * d) R := by
    have hr : HasDerivAt (fun r : ℝ => r ^ 2) (2 * R) R := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 R
    exact hr.mul (hA.sub_const x)
  have haeq : (fun r => r ^ 2 * (A r - x)) =ᶠ[𝓝 R] α := by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    rw [he r hr, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (show 0 < r from hr).ne'), one_mul]
  have hid := (hprod.congr_of_eventuallyEq haeq.symm).unique hα
  rw [hid]
  field_simp [hR.ne']

end Phi44.Proofs.InfVol
