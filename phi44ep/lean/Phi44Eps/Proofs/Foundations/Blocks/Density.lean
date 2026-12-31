module

public import Phi44Eps.Proofs.Foundations.Blocks.Profile
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The densities `profile (v/κ) ^ N` and laws with a density

For `N = a κ_N⁴` the functions `profile (v/κ_N) ^ N` converge to `exp (-(a/12) v⁴)`, with a uniform Gaussian bound of any rate. So the integrals against functions with
a Gaussian bound converge. `densityLaw k` is the probability measure with the density proportional to `k`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Blocks

/-! ### The limit of the densities -/

section Limit

variable {a : ℝ} {κ : ℕ → ℝ}

theorem tendsto_scale (ha : 0 < a) (h0 : ∀ N : ℕ, 0 < N → 0 < κ N) (hκ : ∀ N : ℕ, 0 < N → (N : ℝ) = a * κ N ^ 4) : Tendsto κ atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (a * |K| ^ 4)] with N hN h
  rw [hκ N hN] at h
  exact (le_abs_self K).trans (le_of_pow_le_pow_left₀ (by norm_num) (h0 N hN).le (le_of_mul_le_mul_left h ha))

private theorem tendsto_profile_pow (ha : 0 < a) (h0 : ∀ N : ℕ, 0 < N → 0 < κ N) (hκ : ∀ N : ℕ, 0 < N → (N : ℝ) = a * κ N ^ 4) (v : ℝ) :
    Tendsto (fun N : ℕ => profile (v / κ N) ^ N) atTop (𝓝 (Real.exp (-(a / 12 * v ^ 4)))) := by
  have hT := tendsto_scale ha h0 hκ
  have hu : Tendsto (fun N => v / κ N) atTop (𝓝 0) := hT.const_div_atTop v
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * (profile (v / κ N) - 1)) atTop (𝓝 (-(a / 12 * v ^ 4))) := by
    have hm : Tendsto (fun N => -(Real.exp (-((v / κ N) ^ 2 / 2)) * (a / 12 * v ^ 4))) atTop (𝓝 (-(a / 12 * v ^ 4))) := by
      have hc : Continuous fun u : ℝ => -(Real.exp (-(u ^ 2 / 2)) * (a / 12 * v ^ 4)) := by fun_prop
      simpa [Function.comp_def] using (hc.tendsto 0).comp hu
    have he : Tendsto (fun N => a * v ^ 4 * (v / κ N) ^ 2) atTop (𝓝 0) := by simpa using (hu.pow 2).const_mul (a * v ^ 4)
    have hd : Tendsto (fun N : ℕ => (N : ℝ) * (profile (v / κ N) - 1) - -(Real.exp (-((v / κ N) ^ 2 / 2)) * (a / 12 * v ^ 4))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ he
      have hu1 : ∀ᶠ N in atTop, |v / κ N| ≤ 1 := by
        have := hu.abs
        rw [abs_zero] at this
        exact this.eventually_le_const one_pos
      filter_upwards [eventually_gt_atTop 0, hu1] with N hN h
      have hk := (h0 N hN).ne'
      have e1 : (N : ℝ) * (v / κ N) ^ 4 = a * v ^ 4 := by rw [hκ N hN]; field_simp
      have e2 : (N : ℝ) * (profile (v / κ N) - 1) - -(Real.exp (-((v / κ N) ^ 2 / 2)) * (a / 12 * v ^ 4)) =
          N * (profile (v / κ N) - 1 + Real.exp (-((v / κ N) ^ 2 / 2)) * ((v / κ N) ^ 4 / 12)) := by
        linear_combination (-(Real.exp (-((v / κ N) ^ 2 / 2)) / 12)) * e1
      rw [e2, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
      calc (N : ℝ) * _ ≤ N * (v / κ N) ^ 6 := mul_le_mul_of_nonneg_left (abs_profile_sub_le h) (Nat.cast_nonneg N)
        _ = a * v ^ 4 * (v / κ N) ^ 2 := by rw [← e1]; ring
    simpa using hd.add hm
  simpa using Real.tendsto_one_add_pow_exp_of_tendsto h1

/-- The Gaussian bound of the densities, with an arbitrary rate `b`, uniform for large `N`. -/
private theorem exists_profile_pow_le (ha : 0 < a) (h0 : ∀ N : ℕ, 0 < N → 0 < κ N) (hκ : ∀ N : ℕ, 0 < N → (N : ℝ) = a * κ N ^ 4) (b : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ v, profile (v / κ N) ^ N ≤ B * Real.exp (-(b * v ^ 2)) := by
  obtain ⟨c, hc, hp⟩ := exists_profile_le
  have hac : 0 < a * c := mul_pos ha hc
  refine ⟨Real.exp (b ^ 2 / (4 * (a * c))), Real.exp_pos _, ?_⟩
  have hT2 : Tendsto (fun N => a * c * κ N ^ 2) atTop atTop := ((tendsto_pow_atTop two_ne_zero).comp (tendsto_scale ha h0 hκ)).const_mul_atTop hac
  filter_upwards [eventually_gt_atTop 0, hT2.eventually_ge_atTop b] with N hN hb v
  have hk := (h0 N hN).ne'
  refine (pow_le_pow_left₀ (profile_pos _).le (hp _) N).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hB : 0 ≤ b ^ 2 / (4 * (a * c)) := by positivity
  rcases min_choice ((v / κ N) ^ 4) ((v / κ N) ^ 2) with h | h <;> rw [h]
  · have e : (N : ℝ) * -(c * (v / κ N) ^ 4) = -(a * c * v ^ 4) := by rw [hκ N hN]; field_simp
    have hs : 0 ≤ a * c * (v ^ 2 - b / (2 * (a * c))) ^ 2 := by positivity
    have hs' : a * c * (v ^ 2 - b / (2 * (a * c))) ^ 2 = a * c * v ^ 4 - b * v ^ 2 + b ^ 2 / (4 * (a * c)) := by field_simp; ring
    rw [e]
    linarith
  · have e : (N : ℝ) * -(c * (v / κ N) ^ 2) = -(a * c * κ N ^ 2 * v ^ 2) := by rw [hκ N hN]; field_simp
    rw [e]
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg v)]

/-- **Convergence of the integrals** against a continuous function with a Gaussian bound. -/
theorem tendsto_integral_profile_pow (ha : 0 < a) (h0 : ∀ N : ℕ, 0 < N → 0 < κ N) (hκ : ∀ N : ℕ, 0 < N → (N : ℝ) = a * κ N ^ 4) {G : ℝ → ℝ}
    (hG : Continuous G) {C : ℝ} (hC : ∀ s, |G s| ≤ C * Real.exp (C * s ^ 2)) :
    Integrable (fun s => G s * Real.exp (-(a / 12 * s ^ 4))) ∧ (∀ᶠ N : ℕ in atTop, Integrable fun s => G s * profile (s / κ N) ^ N) ∧
      Tendsto (fun N : ℕ => ∫ s, G s * profile (s / κ N) ^ N) atTop (𝓝 (∫ s, G s * Real.exp (-(a / 12 * s ^ 4)))) := by
  obtain ⟨B, hB, hb⟩ := exists_profile_pow_le ha h0 hκ (C + 1)
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hi : Integrable fun s : ℝ => C * B * Real.exp (-1 * s ^ 2) := (integrable_exp_neg_mul_sq one_pos).const_mul _
  have hstep : ∀ (s t : ℝ), 0 ≤ t → t ≤ B * Real.exp (-((C + 1) * s ^ 2)) → ‖G s * t‖ ≤ C * B * Real.exp (-1 * s ^ 2) := by
    intro s t ht h
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ht]
    calc |G s| * t ≤ (C * Real.exp (C * s ^ 2)) * (B * Real.exp (-((C + 1) * s ^ 2))) := by
          gcongr
          exact hC s
      _ = C * B * Real.exp (-1 * s ^ 2) := by
          rw [show -1 * s ^ 2 = C * s ^ 2 + -((C + 1) * s ^ 2) by ring, Real.exp_add]
          ring
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ s, ‖G s * profile (s / κ N) ^ N‖ ≤ C * B * Real.exp (-1 * s ^ 2) :=
    hb.mono fun N h s => hstep s _ (pow_nonneg (profile_pos _).le _) (h s)
  have hmeas : ∀ N : ℕ, AEStronglyMeasurable (fun s => G s * profile (s / κ N) ^ N) volume := fun N =>
    (hG.mul ((continuous_profile.comp (continuous_id.div_const _)).pow N)).aestronglyMeasurable
  refine ⟨?_, hbound.mono fun N h => hi.mono' (hmeas N) (Eventually.of_forall h), ?_⟩
  · refine hi.mono' (by fun_prop) (Eventually.of_forall fun s => hstep s _ (Real.exp_pos _).le ?_)
    exact le_of_tendsto (tendsto_profile_pow ha h0 hκ s) (hb.mono fun N h => h s)
  · exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas) (hbound.mono fun N h => Eventually.of_forall h) hi
      (Eventually.of_forall fun s => (tendsto_profile_pow ha h0 hκ s).const_mul _)

end Limit

/-! ### Laws with a density -/

/-- The measure with the density proportional to `k`. -/
@[expose] noncomputable def densityLaw (k : ℝ → ℝ) : Measure ℝ := (∫⁻ x, ENNReal.ofReal (k x))⁻¹ • volume.withDensity fun x => ENNReal.ofReal (k x)

section Law

variable {k : ℝ → ℝ} (hk : Continuous k) (hpos : ∀ x, 0 < k x) (hi : Integrable k)

include hk hpos hi

theorem integral_density_pos : 0 < ∫ x, k x :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) hk hi (fun x => (hpos x).le) (hpos 0).ne'

omit hk in
private theorem lintegral_density : ∫⁻ x, ENNReal.ofReal (k x) = ENNReal.ofReal (∫ x, k x) :=
  (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => (hpos x).le)).symm

theorem lintegral_density_ne : (∫⁻ x, ENNReal.ofReal (k x)) ≠ 0 ∧ (∫⁻ x, ENNReal.ofReal (k x)) ≠ ⊤ := by
  rw [lintegral_density hpos hi]
  exact ⟨(ENNReal.ofReal_pos.2 (integral_density_pos hk hpos hi)).ne', ENNReal.ofReal_ne_top⟩

theorem isProbabilityMeasure_densityLaw : IsProbabilityMeasure (densityLaw k) := by
  refine ⟨?_⟩
  rw [densityLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (lintegral_density_ne hk hpos hi).1 (lintegral_density_ne hk hpos hi).2

theorem integral_densityLaw (F : ℝ → ℝ) : ∫ x, F x ∂densityLaw k = (∫ x, F x * k x) / ∫ x, k x := by
  rw [densityLaw, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), lintegral_density hpos hi, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_density_pos hk hpos hi).le, smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]

theorem integrable_densityLaw {F : ℝ → ℝ} (hF : Integrable fun x => F x * k x) : Integrable F (densityLaw k) := by
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (lintegral_density_ne hk hpos hi).1)
  refine (integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)).2 (hF.congr (Eventually.of_forall fun x => ?_))
  simp only [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]

end Law

end Phi44Eps.Proofs.Blocks
