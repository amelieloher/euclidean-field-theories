module

public import Phi44Eps.Defs.S16.Response
import Phi44Eps.Proofs.S16.Cost.Growth
import Phi44Eps.Proofs.S16.CostDual.Main
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Order.Moments
import Phi44Eps.Proofs.S16.Response.Freezing
import Phi44Eps.Proofs.S16.Variance.Gradient
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.S17.Sites.Near
import Phi44Eps.Proofs.S18A.Block.CondMean
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# The smoothed gradient of a conditional mean, near and far from the origin

Paper `paper/phi44eps.tex`, lines 7652–7668 (Step 2 of the proof of Proposition 18.1). Let `𝒢(x) = (K_r^{1/2} ∂E_{r,h_r}[F])(x)`.
* `near_le`: on the event `ς_{r,0} ≤ 2l` the sum of `𝒢²` over `|x| ≤ L` is at most `2l log^{1/2}(e+L/r) N_r r^{2α} 𝒟_R(F)` in the mean (e.exist.near).
* `far_le`: a nonnegative random field with small first moments far from the origin, and bounded fourth moments, has a small sum of second moments there. The paper uses Hölder's inequality `E[𝒢²] ≤ E[𝒢]^{2/3}E[𝒢⁴]^{1/3}`; here
  `𝒢² ≤ t𝒢 + t⁻²𝒢⁴` with a `t` that depends on the site.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.BlockCostProof

private theorem sq_le_interpolation {g t : ℝ} (hg : 0 ≤ g) (ht : 0 < t) : g ^ 2 ≤ t * g + (t ^ 2)⁻¹ * g ^ 4 := by
  have h4 : 0 ≤ (t ^ 2)⁻¹ * g ^ 4 := by positivity
  rcases le_total g t with h | h
  · nlinarith
  · have h1 : t ^ 2 * g ^ 2 ≤ g ^ 4 := by nlinarith [mul_nonneg (sq_nonneg g) (sub_nonneg.2 (pow_le_pow_left₀ ht.le h 2))]
    have h2 : g ^ 2 ≤ (t ^ 2)⁻¹ * g ^ 4 := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    nlinarith [mul_nonneg ht.le hg]

/-- **The sites far from the origin** (lines 7661–7668). -/
theorem far_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ} [NeZero N] {G : Ω → TorusField N} {a A B D R L : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 < B) (hR : 0 < R)
    (h0 : ∀ x, ∀ᵐ ω ∂μ, 0 ≤ G ω x) (h1 : ∀ x, Integrable (fun ω => G ω x) μ) (m1 : ∀ x, ∫ ω, G ω x ∂μ ≤ A * Real.exp (-(2 * a * (torusNorm x / R))))
    (h4 : ∀ x, Integrable (fun ω => G ω x ^ 4) μ) (m4 : ∀ x, ∫ ω, G ω x ^ 4 ∂μ ≤ B ^ 2) (h2 : ∀ x, Integrable (fun ω => G ω x ^ 2) μ)
    (hD : ∑ x : TorusSite N, Real.exp (-(a / 2 * (torusNorm x / R))) ≤ D * R ^ 3) :
    ∑ x with L < torusNorm x, ∫ ω, G ω x ^ 2 ∂μ ≤ (√B * A + B) * Real.exp (-(a * L / (2 * R))) * (D * R ^ 3) := by
  have hsB := Real.sqrt_pos.2 hB
  have key (x : TorusSite N) (hx : L < torusNorm x) : ∫ ω, G ω x ^ 2 ∂μ ≤ (√B * A + B) * Real.exp (-(a * L / (2 * R))) * Real.exp (-(a / 2 * (torusNorm x / R))) := by
    obtain ⟨y, hy⟩ : ∃ y, y = torusNorm x / R := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := hy ▸ div_nonneg (FiniteSet.torusNorm_nonneg x) hR.le
    have hE : 0 < Real.exp (a * y) := Real.exp_pos _
    obtain ⟨t, ht⟩ : ∃ t, t = √B * Real.exp (a * y) := ⟨_, rfl⟩
    have ht0 : 0 < t := ht ▸ by positivity
    have e1 : Real.exp (-(2 * a * y)) = (Real.exp (a * y) ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (-(a * y)) = (Real.exp (a * y))⁻¹ := Real.exp_neg _
    have i1 : ∫ ω, G ω x ^ 2 ∂μ ≤ t * ∫ ω, G ω x ∂μ + (t ^ 2)⁻¹ * ∫ ω, G ω x ^ 4 ∂μ := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((h1 x).const_mul _) ((h4 x).const_mul _)]
      refine integral_mono_ae (h2 x) (((h1 x).const_mul _).add ((h4 x).const_mul _)) ?_
      filter_upwards [h0 x] with ω hω
      exact sq_le_interpolation hω ht0
    have i2 : t * ∫ ω, G ω x ∂μ ≤ √B * A * Real.exp (-(a * y)) := by
      refine (mul_le_mul_of_nonneg_left (m1 x) ht0.le).trans_eq ?_
      rw [← hy, e1, e2, ht]
      field_simp
    have i3 : (t ^ 2)⁻¹ * ∫ ω, G ω x ^ 4 ∂μ ≤ B * Real.exp (-(a * y)) := by
      refine (mul_le_mul_of_nonneg_left (m4 x) (by positivity)).trans ?_
      rw [ht, mul_pow, Real.sq_sqrt hB.le, mul_inv, e2]
      have h5 : (Real.exp (a * y) ^ 2)⁻¹ ≤ (Real.exp (a * y))⁻¹ := by
        refine inv_anti₀ hE ?_
        nlinarith [Real.one_le_exp (mul_nonneg ha.le hy0)]
      calc B⁻¹ * (Real.exp (a * y) ^ 2)⁻¹ * B ^ 2 = B * (Real.exp (a * y) ^ 2)⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 hB.le
    have i4 : Real.exp (-(a * y)) ≤ Real.exp (-(a * L / (2 * R))) * Real.exp (-(a / 2 * y)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h6 : L / R ≤ y := hy ▸ div_le_div_of_nonneg_right hx.le hR.le
      have h7 : a * L / (2 * R) = a / 2 * (L / R) := by field_simp
      rw [h7]
      nlinarith
    rw [← hy]
    calc _ ≤ (√B * A + B) * Real.exp (-(a * y)) := by linarith
      _ ≤ (√B * A + B) * (Real.exp (-(a * L / (2 * R))) * Real.exp (-(a / 2 * y))) := mul_le_mul_of_nonneg_left i4 (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ x with L < torusNorm x, (√B * A + B) * Real.exp (-(a * L / (2 * R))) * Real.exp (-(a / 2 * (torusNorm x / R))) := Finset.sum_le_sum fun x hx => key x (Finset.mem_filter.1 hx).2
    _ ≤ ∑ x : TorusSite N, (√B * A + B) * Real.exp (-(a * L / (2 * R))) * Real.exp (-(a / 2 * (torusNorm x / R))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => by positivity
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hD (by positivity)

variable {M : ObsModel} {r R : ℝ}

/-- **The sites near the origin** (e.exist.near, line 7657). -/
theorem near_le (hM : M.IsAdmissible) (hr : 4 * M.s₀ ≤ r) (hrR : r < R) {Nr : ℝ} (hNr0 : 0 ≤ Nr) (hNr : M.cost r ≤ .ofReal Nr) {l L : ℝ} (hl : 0 < l) {F : M.Fld → ℝ} {V : M.Fld → M.Fld}
    (hF4 : MemLp F 4 (M.etaLaw (.ofReal R) 0)) (hF : M.HasGradient (.ofReal R) 0 F V) :
    ∫ k, {k | M.size r 0 k ≤ 2 * l}.indicator (fun k => ∑ x with torusNorm x ≤ L, (M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x ^ 2) k ∂M.obsLaw r (.ofReal R) 0 ≤
      √(Real.log (Real.exp 1 + L / r)) * (2 * l) * (Nr * (r ^ (2 * M.α) * M.energy (.ofReal R) 0 V V)) := by
  have hs := hM.s₀_pos
  have hr1 : M.s₀ < r := by linarith
  have hr0 : 0 < r := hs.trans hr1
  have hle : ENNReal.ofReal r ≤ .ofReal R := ENNReal.ofReal_le_ofReal hrR.le
  have hb := MeanDeriv.isBase_ofReal hM (hr1.trans hrR) (0 : M.Fld)
  obtain ⟨h1, h2, h3⟩ := ObsResponse.energy_freezing hM hb hr1 hle hF
  have hG := memLp_smoothGrad hM hr1 hrR hF4
  obtain ⟨S, hS⟩ : ∃ S, S = √(Real.log (Real.exp 1 + L / r)) * (2 * l) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ by positivity
  have hrα : 0 ≤ r ^ (2 * M.α) := Real.rpow_nonneg hr0.le _
  have hm : MeasurableSet {k : M.Fld | M.size r 0 k ≤ 2 * l} := measurableSet_le (sizeMeasurableSites M r 0) measurable_const
  have hi : Integrable (fun k => ∑ x with torusNorm x ≤ L, (M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x ^ 2) (M.obsLaw r (.ofReal R) 0) := integrable_finsetSum _ fun x _ => (hG x).integrable_sq
  have hE (k : M.Fld) : 0 ≤ M.energy (.ofReal r) k V V := CostDual.energy_nonneg hM (MeanDeriv.isBase_ofReal hM hr1 k) V
  have key : ∀ᵐ k ∂M.obsLaw r (.ofReal R) 0, {k | M.size r 0 k ≤ 2 * l}.indicator (fun k => ∑ x with torusNorm x ≤ L, (M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x ^ 2) k ≤
      S * (Nr * r ^ (2 * M.α)) * M.energy (.ofReal r) k V V := by
    filter_upwards [h1] with k hk
    have h5 : ∑ x, (M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x ^ 2 / M.size r x k ≤ Nr * (r ^ (2 * M.α) * M.energy (.ofReal r) k V V) := by
      have h6 := (costDual M hM r k hr F V hk).trans (mul_le_mul' hNr le_rfl)
      rw [← ENNReal.ofReal_mul hNr0] at h6
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hNr0 (mul_nonneg hrα (hE k)))).1 h6
    by_cases hk' : M.size r 0 k ≤ 2 * l
    · rw [Set.indicator_of_mem (by exact hk')]
      have hsz (x : TorusSite M.N) : 0 < M.size r x k := zero_lt_one.trans_le (one_le_obsSize hr0.le x k)
      have h7 (x : TorusSite M.N) (hx : torusNorm x ≤ L) : (M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x ^ 2 ≤ S * ((M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x ^ 2 / M.size r x k) := by
        have h8 : M.size r x k ≤ S := by
          have h9 := (obsSizeShift M.N M.ε r k x 0 hr0).1
          rw [sub_zero] at h9
          rw [hS]
          refine h9.trans (mul_le_mul (Real.sqrt_le_sqrt (Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos _) (div_nonneg (FiniteSet.torusNorm_nonneg x) hr0.le)) ?_)) hk' (hsz 0).le (Real.sqrt_nonneg _))
          gcongr
        rw [mul_div_assoc', le_div_iff₀ (hsz x), mul_comm]
        exact mul_le_mul_of_nonneg_right h8 (sq_nonneg _)
      calc _ ≤ ∑ x with torusNorm x ≤ L, S * ((M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x ^ 2 / M.size r x k) := Finset.sum_le_sum fun x hx => h7 x (Finset.mem_filter.1 hx).2
        _ ≤ ∑ x, S * ((M.smooth r *ᵥ M.meanGrad (.ofReal r) F k) x ^ 2 / M.size r x k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => mul_nonneg hS0 (div_nonneg (sq_nonneg _) (hsz x).le)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine (mul_le_mul_of_nonneg_left h5 hS0).trans_eq ?_
          ring
    · rw [Set.indicator_of_notMem (by exact hk')]
      exact mul_nonneg (mul_nonneg hS0 (mul_nonneg hNr0 hrα)) (hE k)
  refine (integral_mono_ae (hi.indicator hm) (h2.const_mul _) key).trans ?_
  rw [integral_const_mul, ← hS]
  refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg hS0 (mul_nonneg hNr0 hrα))).trans_eq ?_
  ring

end Phi44Eps.Proofs.BlockCostProof
