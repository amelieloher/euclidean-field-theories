module

public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Phi44Eps.Proofs.S1112.Calculus.ThreeLineIntegral
import Phi44Eps.Proofs.S1112.Free.Flow
import Phi44Eps.Proofs.S1112.Free.Fourier
import Phi44Eps.Proofs.S1112.Free.Increment
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# Powers of the free density and their derivatives in the cutoff

Paper `paper/phi44eps.tex`, lines 4555–4585, at `α = 3/2`. The equation `s ∂_s 𝒢_s = J_s` gives `∫_0^r (n+1) 𝒢_s(x)^n J_s(x) ds/s = 𝒢_r(x)^{n+1}`, and Fubini's theorem gives the same for the integrals against
`cos(p·x) - 1` (`integral_power`), for `n = 1, 2`: two lines and three lines.
-/

public section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open FreeField


theorem rieszKernel_zero (x : Space) : rieszKernel 0 x = (2 * Real.pi * ‖x‖) ^ (-(3 / 2) : ℝ) := by
  have hp := Real.pi_pos
  have ha : alphaExp 0 = 3 / 2 := by norm_num [alphaExp]
  have hg : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg' : Real.Gamma ((3 - 3 / 2) / 2) = Real.Gamma (3 / 4) := by norm_num
  have hg'' : Real.Gamma (3 / 2 / 2) = Real.Gamma (3 / 4) := by norm_num
  rw [rieszKernel, ha, hg', hg'', Real.mul_rpow (by positivity) (norm_nonneg x), Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hp.le]
  norm_num
  field_simp
  exact Or.inl trivial

theorem density_le {s : ℝ} (hs : 0 < s) {x : Space} (hx : x ≠ 0) : freeCutDensity 0 s x ≤ (2 * Real.pi * ‖x‖) ^ (-(3 / 2) : ℝ) := by
  rw [← rieszKernel_zero]
  refine ge_of_tendsto (tendsto_freeCutDensity_atTop le_rfl zero_lt_one hx) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact monotoneOn_freeCutDensity le_rfl zero_lt_one hx hs (hs.trans_le ht) ht

private theorem one_sub_cos_nonneg (a : ℝ) : 0 ≤ 1 - Real.cos a := sub_nonneg.2 (Real.cos_le_one a)

theorem cube_le {s : ℝ} (hs : 0 < s) {x : Space} (hx : x ≠ 0) (p : Space) : freeCutDensity 0 s x ^ 3 * (1 - Real.cos ⟪p, x⟫) ≤ (1 - Real.cos ⟪p, x⟫) / (2 * Real.pi * ‖x‖) ^ (9 / 2 : ℝ) := by
  have h0 := freeCutDensity_nonneg le_rfl zero_lt_one hs hx
  have h1 : 0 < 2 * Real.pi * ‖x‖ := by have := norm_pos_iff.2 hx; positivity
  have h2 : ((2 * Real.pi * ‖x‖) ^ (-(3 / 2) : ℝ)) ^ 3 = ((2 * Real.pi * ‖x‖) ^ (9 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le, ← Real.rpow_neg h1.le]; norm_num
  rw [div_eq_mul_inv, mul_comm, ← h2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (density_le hs hx) 3) (one_sub_cos_nonneg _)

private theorem measurable_wave (p : Space) : AEStronglyMeasurable (fun x : Space => 1 - Real.cos ⟪p, x⟫) volume := Continuous.aestronglyMeasurable (by fun_prop)

theorem integrable_cube {s : ℝ} (hs : 0 < s) (p : Space) : Integrable fun x : Space => freeCutDensity 0 s x ^ 3 * (1 - Real.cos ⟪p, x⟫) := by
  refine (threeLineIntegral p).1.mono' (((integrable_freeCutDensity le_rfl zero_lt_one hs).aestronglyMeasurable.pow 3).mul (measurable_wave p)) ?_
  filter_upwards [ae_ne_zero] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (freeCutDensity_nonneg le_rfl zero_lt_one hs hx) 3) (one_sub_cos_nonneg _))]
  exact cube_le hs hx p

theorem integrable_square {s : ℝ} (hs : 0 < s) (p : Space) : Integrable fun x : Space => freeCutDensity 0 s x ^ 2 * (1 - Real.cos ⟪p, x⟫) := by
  have hi := integrable_freeCutDensity le_rfl zero_lt_one hs
  refine ((integrable_cube hs p).add (hi.const_mul 2)).mono' ((hi.aestronglyMeasurable.pow 2).mul (measurable_wave p)) ?_
  filter_upwards [ae_ne_zero] with x hx
  have h0 := freeCutDensity_nonneg le_rfl zero_lt_one hs hx
  have h1 := one_sub_cos_nonneg ⟪p, x⟫
  have h2 := Real.neg_one_le_cos ⟪p, x⟫
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg h0 2) h1), Pi.add_apply]
  generalize freeCutDensity 0 s x = g at h0 ⊢
  have h3 : g ^ 2 ≤ g ^ 3 + g := by nlinarith [mul_nonneg h0 (sq_nonneg (g - 1)), mul_nonneg h0 (sq_nonneg g)]
  nlinarith [mul_le_mul_of_nonneg_right h3 h1, mul_nonneg h0 (by linarith : 0 ≤ 1 + Real.cos ⟪p, x⟫)]

/-! ### Joint measurability in the cutoff and the point -/

private theorem measurable_multiplier : Measurable fun p : ℝ × Space => cutMultiplier 0 p.1 (‖p.2‖ ^ 2) := by
  have h (p : ℝ × Space) : cutMultiplier 0 p.1 (‖p.2‖ ^ 2) =
      subordConst 0 * ∫ t : ℝ, {z : (ℝ × Space) × ℝ | z.1.1 ^ 2 < z.2}.indicator (fun z => Real.exp (-z.2 * ‖z.1.2‖ ^ 2) * z.2 ^ (-1 - alphaExp 0 / 2)) (p, t) := by
    rw [cutMultiplier, ← integral_indicator measurableSet_Ioi]
    rfl
  simp only [h]
  refine Measurable.const_mul (StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right' (Measurable.stronglyMeasurable ?_))) _
  exact Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))

private theorem measurable_fourier : Measurable fun p : ℝ × Space => freeCutFourier 0 p.1 p.2 := by
  unfold freeCutFourier
  exact (Measurable.add (by fun_prop) measurable_multiplier).inv

private theorem measurable_line : Measurable fun p : ℝ × Space => cutDensityFourier 0 p.1 p.2 := by
  unfold cutDensityFourier cutMass
  fun_prop

private theorem ae_domain (r : ℝ) : ∀ᵐ z : ℝ × Space ∂(volume.restrict (Ioc 0 r)).prod volume, 0 < z.1 ∧ z.2 ≠ 0 := by
  have h1 : ∀ᵐ z : ℝ × Space ∂(volume.restrict (Ioc 0 r)).prod volume, 0 < z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1)
  have h2 : ∀ᵐ z : ℝ × Space ∂(volume.restrict (Ioc 0 r)).prod volume, z.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae ae_ne_zero
  filter_upwards [h1, h2] with z a b using ⟨a, b⟩

private theorem aesm_increment (r : ℝ) : AEStronglyMeasurable (fun z : ℝ × Space => freeCutIncrement 0 z.1 z.2) ((volume.restrict (Ioc 0 r)).prod volume) := by
  have h : StronglyMeasurable fun z : ℝ × Space => (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, cutDensityFourier 0 z.1 q * freeCutFourier 0 z.1 q ^ 2 * Real.cos ⟪q, z.2⟫ := by
    refine StronglyMeasurable.const_mul (StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ × Space) × Space =>
      cutDensityFourier 0 p.1.1 p.2 * freeCutFourier 0 p.1.1 p.2 ^ 2 * Real.cos ⟪p.2, p.1.2⟫) (Measurable.stronglyMeasurable ?_)) _
    have hm : Measurable fun p : (ℝ × Space) × Space => (p.1.1, p.2) := by fun_prop
    exact ((measurable_line.comp hm).mul ((measurable_fourier.comp hm).pow_const 2)).mul (Continuous.measurable (by fun_prop))
  refine h.aestronglyMeasurable.congr ((ae_domain r).mono fun z hz => ?_)
  exact (freeCutIncrement_eq le_rfl zero_lt_one hz.1 z.2).symm

private theorem aesm_density (r : ℝ) : AEStronglyMeasurable (fun z : ℝ × Space => freeCutDensity 0 z.1 z.2) ((volume.restrict (Ioc 0 r)).prod volume) := by
  have hl : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) (z : ℝ × Space) =>
    (2 * Real.pi)⁻¹ ^ 3 * ∫ q : Space, Real.exp (-(1 / ((n : ℝ) + 1) * ‖q‖ ^ 2)) * freeCutFourier 0 z.1 q * Real.cos ⟪q, z.2⟫) (fun n => ?_) ((ae_domain r).mono fun z hz => ?_)
  · refine (StronglyMeasurable.const_mul (StronglyMeasurable.integral_prod_right' (f := fun p : (ℝ × Space) × Space =>
      Real.exp (-(1 / ((n : ℝ) + 1) * ‖p.2‖ ^ 2)) * freeCutFourier 0 p.1.1 p.2 * Real.cos ⟪p.2, p.1.2⟫) (Measurable.stronglyMeasurable ?_)) _).aestronglyMeasurable
    have hm : Measurable fun p : (ℝ × Space) × Space => (p.1.1, p.2) := by fun_prop
    exact ((Continuous.measurable (by fun_prop)).mul (measurable_fourier.comp hm)).mul (Continuous.measurable (by fun_prop))
  · exact ((freeCutoffFieldFourier 0 le_rfl zero_lt_one z.1 hz.1).2.1 z.2 hz.2).2.1.comp hl

/-! ### The integral over the cutoff -/

private theorem power_flow (n : ℕ) {r : ℝ} (hr : 0 < r) {x : Space} (hx : x ≠ 0) :
    IntegrableOn (fun s => (n + 1) * freeCutDensity 0 s x ^ n * freeCutIncrement 0 s x / s) (Ioc 0 r) ∧ ∫ s in Ioc 0 r, (n + 1) * freeCutDensity 0 s x ^ n * freeCutIncrement 0 s x / s = freeCutDensity 0 r x ^ (n + 1) := by
  let g : ℝ → ℝ := fun s => if 0 < s then freeCutDensity 0 s x ^ (n + 1) else 0
  have hg (s : ℝ) (hs : 0 < s) : g =ᶠ[𝓝 s] fun s => freeCutDensity 0 s x ^ (n + 1) := (eventually_gt_nhds hs).mono fun t ht => by simp only [g, ite_eq_left ht]
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt g ((n + 1) * freeCutDensity 0 s x ^ n * freeCutIncrement 0 s x / s) s := by
    refine (((hasDerivAt_freeCutDensity le_rfl zero_lt_one hs hx).fun_pow (n + 1)).congr_deriv ?_).congr_of_eventuallyEq (hg s hs)
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  have h0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_freeCutDensity_zero (ε := 0) le_rfl zero_lt_one hx).pow (n + 1)
    rw [zero_pow n.succ_ne_zero] at h
    exact h.congr' (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) => by simp only [g, ite_eq_left hs])
  have hc : ContinuousOn g (Icc 0 r) := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · subst h
      have h1 : ContinuousWithinAt g (Ioi 0) 0 := by simpa only [ContinuousWithinAt, g, lt_irrefl, ite_false] using h0
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
    · exact (hd s h).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun s => (n + 1) * freeCutDensity 0 s x ^ n * freeCutIncrement 0 s x / s) (Ioc 0 r) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hc (fun s hs => hd s hs.1) fun s hs => by
      have h1 := freeCutDensity_nonneg (ε := 0) le_rfl zero_lt_one hs.1 hx
      have h2 := (freeCutIncrement_pos (ε := 0) le_rfl zero_lt_one hs.1 x).le
      have h3 := hs.1
      positivity
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hr (fun s hs => hd s hs.1) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 hi) h0
    ((hd r hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le hr.le, sub_zero] at h
  simpa only [g, ite_eq_left hr] using h

/-- The integral over the cutoff of the derivative of `∫ 𝒢_s^{n+1} (cos(p·x) - 1) dx`. -/
theorem integral_power (n : ℕ) {r : ℝ} (hr : 0 < r) (p : Space) (hi : Integrable fun x : Space => freeCutDensity 0 r x ^ (n + 1) * (1 - Real.cos ⟪p, x⟫)) :
    IntegrableOn (fun s => (∫ x : Space, (n + 1) * freeCutDensity 0 s x ^ n * freeCutIncrement 0 s x * (Real.cos ⟪p, x⟫ - 1)) / s) (Ioc 0 r) ∧
      ∫ s in Ioc 0 r, (∫ x : Space, (n + 1) * freeCutDensity 0 s x ^ n * freeCutIncrement 0 s x * (Real.cos ⟪p, x⟫ - 1)) / s = ∫ x : Space, freeCutDensity 0 r x ^ (n + 1) * (Real.cos ⟪p, x⟫ - 1) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × Space => (n + 1) * freeCutDensity 0 z.1 z.2 ^ n * freeCutIncrement 0 z.1 z.2 / z.1 * (Real.cos ⟪p, z.2⟫ - 1)) ((volume.restrict (Ioc 0 r)).prod volume) := by
    have h1 : AEStronglyMeasurable (fun z : ℝ × Space => z.1⁻¹) ((volume.restrict (Ioc 0 r)).prod volume) := Measurable.aestronglyMeasurable (by fun_prop)
    have h2 : AEStronglyMeasurable (fun z : ℝ × Space => Real.cos ⟪p, z.2⟫ - 1) ((volume.restrict (Ioc 0 r)).prod volume) := Continuous.aestronglyMeasurable (by fun_prop)
    simp only [div_eq_mul_inv]
    exact ((((aesm_density r).pow n).const_mul _).mul (aesm_increment r) |>.mul h1).mul h2
  have hF : Integrable (fun z : ℝ × Space => (n + 1) * freeCutDensity 0 z.1 z.2 ^ n * freeCutIncrement 0 z.1 z.2 / z.1 * (Real.cos ⟪p, z.2⟫ - 1)) ((volume.restrict (Ioc 0 r)).prod volume) := by
    refine (integrable_prod_iff' hm).2 ⟨ae_ne_zero.mono fun x hx => (power_flow n hr hx).1.mul_const (Real.cos ⟪p, x⟫ - 1), hi.congr ?_⟩
    filter_upwards [ae_ne_zero] with x hx
    rw [← (power_flow n hr hx).2, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have h1 := freeCutDensity_nonneg (ε := 0) le_rfl zero_lt_one hs.1 hx
    have h2 := (freeCutIncrement_pos (ε := 0) le_rfl zero_lt_one hs.1 x).le
    have h3 := hs.1
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonpos (sub_nonpos.2 (Real.cos_le_one _)), neg_sub]
  have e (s : ℝ) : (∫ x : Space, (n + 1) * freeCutDensity 0 s x ^ n * freeCutIncrement 0 s x * (Real.cos ⟪p, x⟫ - 1)) / s = ∫ x : Space, (n + 1) * freeCutDensity 0 s x ^ n * freeCutIncrement 0 s x / s * (Real.cos ⟪p, x⟫ - 1) := by
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun x => by simp only; ring)
  simp only [e]
  refine ⟨hF.integral_prod_left, ?_⟩
  rw [integral_integral_swap hF]
  refine integral_congr_ae (ae_ne_zero.mono fun x hx => ?_)
  simp only
  rw [integral_mul_const, (power_flow n hr hx).2]

end Phi44Eps.Proofs.SmallEps
