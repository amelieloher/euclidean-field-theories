module

public import Phi44.Defs.S7b.HelfferSjostrand
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cutoff estimate for the homogeneous Helffer–Sjöstrand equation

For smooth (u), testing against (chi^2 u) gives the energy of
(chi u) up to the integral of (|partialchi|^2|u|^2).
A sequence of dilated cutoffs makes this error tend to zero.
-/

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Phi44.Proofs

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

private theorem hs_cutoff_pair {W : (X → ℝ) → ℝ} {u : (X → ℝ) → (Fin k → X) → ℝ}
    (hP : IsProbabilityMeasure (gibbsLaw W)) (hW : ContDiff ℝ ∞ W) (hu : ContDiff ℝ ∞ u)
    {χ : (X → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    (∫ y, ∑ I, (χ y * u y I) * hsOperator W (fun z => χ z • u z) y I ∂gibbsLaw W) =
      (∫ y, ∑ I, u y I * hsOperator W (fun z => χ z ^ 2 • u z) y I ∂gibbsLaw W) +
        ∫ y, ∑ I, ∑ x, sitePartial x χ y ^ 2 * u y I ^ 2 ∂gibbsLaw W := by
  let := hP
  let v : (X → ℝ) → (Fin k → X) → ℝ := fun y => χ y • u y
  let w : (X → ℝ) → (Fin k → X) → ℝ := fun y => χ y ^ 2 • u y
  have hv : ContDiff ℝ ∞ v := hχ.smul hu
  have hw : ContDiff ℝ ∞ w := (hχ.pow 2).smul hu
  have hvc : HasCompactSupport v := hc.smul_right
  have hwc : HasCompactSupport w :=
    (hc.comp_left (g := fun r : ℝ => r ^ (2 : ℕ)) (zero_pow (by decide))).smul_right
  change (∫ y, ∑ I, v y I * hsOperator W v y I ∂gibbsLaw W) =
    (∫ y, ∑ I, u y I * hsOperator W w y I ∂gibbsLaw W) + _
  rw [hs_pair_eq hP hW hv hv hvc, hs_pair_eq hP hW hu hw hwc]
  have hH (y : X → ℝ) (I : Fin k → X) :
      v y I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y * v y (Function.update I j x)) =
      u y I * (∑ j, ∑ x, sitePartial (I j) (sitePartial x W) y * w y (Function.update I j x)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
    change (χ y * u y I) * (_ * (χ y * u y (Function.update I j x))) =
      u y I * (_ * (χ y ^ 2 * u y (Function.update I j x)))
    ring
  simp only [hH]
  have hG (x : X) (I : Fin k → X) (y : X → ℝ) :
      sitePartial x (fun z => v z I) y * sitePartial x (fun z => v z I) y =
      sitePartial x (fun z => u z I) y * sitePartial x (fun z => w z I) y +
        sitePartial x χ y ^ 2 * u y I ^ 2 := by
    have huI := smooth_component hu I
    have e₁ : (fun z => v z I) = fun z => χ z * u z I := rfl
    have e₂ : (fun z => w z I) = fun z => (χ z * χ z) * u z I := by
      funext z
      change χ z ^ 2 * u z I = _
      rw [pow_two]
    rw [e₁, e₂, hs_sitePartial_mul hχ huI, hs_sitePartial_mul (hχ.mul hχ) huI,
      hs_sitePartial_mul hχ hχ]
    dsimp only
    ring
  simp only [hG, Finset.sum_add_distrib]
  have h₁ : Integrable (fun y => ∑ I, ∑ x, sitePartial x (fun z => u z I) y *
      sitePartial x (fun z => w z I) y) (gibbsLaw W) := by
    refine integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun x _ => ?_
    exact ((contDiff_sitePartial x (smooth_component hu I)).continuous.mul
      (contDiff_sitePartial x (smooth_component hw I)).continuous)
        |>.integrable_of_hasCompactSupport (compact_sitePartial x (compact_component hwc I)).mul_left
  have h₂ : Integrable (fun y => ∑ I, ∑ x, sitePartial x χ y ^ 2 * u y I ^ 2)
      (gibbsLaw W) := by
    refine integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun x _ => ?_
    have hp : HasCompactSupport (fun y => sitePartial x χ y ^ 2) :=
      (compact_sitePartial x hc).comp_left (g := fun r : ℝ => r ^ (2 : ℕ)) (zero_pow (by decide))
    exact (((contDiff_sitePartial x hχ).continuous.pow 2).mul
      ((smooth_component hu I).continuous.pow 2)).integrable_of_hasCompactSupport hp.mul_right
  rw [integral_add h₁ h₂]
  ring

private noncomputable def centeredBump (X : Type*) [Fintype X] :
    ContDiffBump (0 : X → ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def scaledBump (X : Type*) [Fintype X] (n : ℕ) (y : X → ℝ) : ℝ :=
  centeredBump X (((n : ℝ) + 1)⁻¹ • y)

omit [DecidableEq X] in
private theorem smooth_scaledBump (n : ℕ) : ContDiff ℝ ∞ (scaledBump X n) :=
  (centeredBump X).contDiff.comp (contDiff_id.const_smul _)

omit [DecidableEq X] in
private theorem compact_scaledBump (n : ℕ) : HasCompactSupport (scaledBump X n) := by
  let r : ℝ := n + 1
  have hr : r ≠ 0 := by positivity
  let e : (X → ℝ) ≃L[ℝ] (X → ℝ) := ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 r⁻¹ (inv_ne_zero hr))
  exact (centeredBump X).hasCompactSupport.comp_homeomorph e.toHomeomorph

private theorem scaledBump_deriv_bound :
    ∃ B : X → ℝ, (∀ x, 0 ≤ B x) ∧ ∀ n y x,
      |sitePartial x (scaledBump X n) y| ≤ ((n : ℝ) + 1)⁻¹ * B x := by
  have h (x : X) : ∃ C : ℝ, ∀ y, ‖sitePartial x (centeredBump X) y‖ ≤ C :=
    (contDiff_sitePartial x (centeredBump X).contDiff).continuous.bounded_above_of_compact_support
      (compact_sitePartial x (centeredBump X).hasCompactSupport)
  choose B hB using h
  refine ⟨B, fun x => (norm_nonneg _).trans (hB x 0), ?_⟩
  intro n y x
  let r : ℝ := ((n : ℝ) + 1)⁻¹
  let L : (X → ℝ) →L[ℝ] (X → ℝ) := r • ContinuousLinearMap.id ℝ _
  have hr : 0 ≤ r := by positivity
  have he : sitePartial x (scaledBump X n) y = r * sitePartial x (centeredBump X) (L y) := by
    change fderiv ℝ ((centeredBump X : (X → ℝ) → ℝ) ∘ L) y (Pi.single x 1) = _
    have hb : ContDiff ℝ ∞ (centeredBump X : (X → ℝ) → ℝ) := (centeredBump X).contDiff
    rw [fderiv_comp _ (hb.differentiable (by simp) _) L.differentiableAt,
      ContinuousLinearMap.comp_apply, L.fderiv]
    change fderiv ℝ (centeredBump X : (X → ℝ) → ℝ) (L y) (r • Pi.single x 1) = _
    rw [map_smul]
    rfl
  rw [he, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (hB x (L y)) hr

public theorem hs_homogeneous_smooth_ae_zero {W : (X → ℝ) → ℝ} {c : ℝ}
    {u : (X → ℝ) → (Fin k → X) → ℝ} (hP : IsProbabilityMeasure (gibbsLaw W))
    (hW : ContDiff ℝ ∞ W) (hH : HessianGE c W) (hc : 0 < c) (hk : 1 ≤ k)
    (hu : ContDiff ℝ ∞ u) (hL : ∀ I, MemLp (fun y => u y I) 2 (gibbsLaw W))
    (hweak : ∀ v : (X → ℝ) → (Fin k → X) → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∫ y, ∑ I, u y I * hsOperator W v y I ∂gibbsLaw W = 0) :
    ∀ I, (fun y => u y I) =ᵐ[gibbsLaw W] fun _ => 0 := by
  let := hP
  let μ := gibbsLaw W
  let S : (X → ℝ) → ℝ := fun y => ∑ I, u y I ^ 2
  let χ := scaledBump X
  have hS' (I : Fin k → X) : Integrable (fun y => u y I ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hL I).aestronglyMeasurable).mp (hL I)
  have hS : Integrable S μ := integrable_finsetSum _ fun I _ => hS' I
  have hnn (y : X → ℝ) : 0 ≤ S y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have χ_nonneg (n y) : 0 ≤ χ n y := (centeredBump X).nonneg
  have χ_le_one (n y) : χ n y ≤ 1 := (centeredBump X).le_one
  have χ_one (y) : ∀ᶠ n in atTop, χ n y = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
    filter_upwards [eventually_ge_atTop N] with n hn
    apply (centeredBump X).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change ((n : ℝ) + 1)⁻¹ * ‖y‖ ≤ 1
    rw [← div_eq_inv_mul, div_le_one (by positivity)]
    exact hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨B, hB, hder⟩ := scaledBump_deriv_bound (X := X)
  let a : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ ^ 2 * ∑ x, B x ^ 2
  have hm (n y) : |χ n y ^ 2 * S y| ≤ S y := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hnn y))]
    exact mul_le_of_le_one_left (hnn y) (by nlinarith [χ_nonneg n y, χ_le_one n y])
  have ht : Tendsto (fun n => ∫ y, χ n y ^ 2 * S y ∂μ) atTop (𝓝 (∫ y, S y ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence S
    · exact fun n => (((smooth_scaledBump n).continuous.pow 2).aestronglyMeasurable.mul
          hS.aestronglyMeasurable)
    · exact hS
    · exact fun n => ae_of_all _ (by simpa only [Real.norm_eq_abs] using hm n)
    · exact ae_of_all _ fun y => tendsto_const_nhds.congr' ((χ_one y).mono fun n hn => by simp [hn])
  have htest (n : ℕ) : (k * c) * (∫ y, χ n y ^ 2 * S y ∂μ) ≤ a n * ∫ y, S y ∂μ := by
    have hχ := smooth_scaledBump (X := X) n
    have hχc := compact_scaledBump (X := X) n
    have hv : ContDiff ℝ ∞ (fun y => χ n y • u y) := hχ.smul hu
    have hvc : HasCompactSupport (fun y => χ n y • u y) := hχc.smul_right
    have he := hs_cutoff_pair hP hW hu hχ hχc
    have hw : ContDiff ℝ ∞ (fun y => χ n y ^ 2 • u y) := (hχ.pow 2).smul hu
    have hwc : HasCompactSupport (fun y => χ n y ^ 2 • u y) :=
      (hχc.comp_left (g := fun r : ℝ => r ^ (2 : ℕ)) (zero_pow (by decide))).smul_right
    rw [hweak _ hw hwc, zero_add] at he
    have hh := hsTest_coercive hP hW hH hv hvc
    change (k * c) * (∫ y, ∑ I, (χ n y * u y I) ^ 2 ∂μ) ≤
      ∫ y, ∑ I, (χ n y * u y I) * hsOperator W (fun z => χ n z • u z) y I ∂μ at hh
    change (∫ y, ∑ I, (χ n y * u y I) * hsOperator W (fun z => χ n z • u z) y I ∂μ) =
      ∫ y, ∑ I, ∑ x, sitePartial x (χ n) y ^ 2 * u y I ^ 2 ∂μ at he
    rw [he] at hh
    simp only [mul_pow, ← Finset.mul_sum] at hh
    refine hh.trans ?_
    rw [← integral_const_mul]
    have hi (I : Fin k → X) (x : X) :
        Integrable (fun y => sitePartial x (χ n) y ^ 2 * u y I ^ 2) μ := by
      have hd : HasCompactSupport (fun y => sitePartial x (χ n) y ^ 2) :=
        (compact_sitePartial x hχc).comp_left (g := fun r : ℝ => r ^ (2 : ℕ)) (zero_pow (by decide))
      exact (((contDiff_sitePartial x hχ).continuous.pow 2).mul
        ((smooth_component hu I).continuous.pow 2)).integrable_of_hasCompactSupport hd.mul_right
    refine integral_mono (integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun x _ => hi I x)
      (hS.const_mul _) fun y => ?_
    change ∑ I, ∑ x, sitePartial x (χ n) y ^ 2 * u y I ^ 2 ≤ a n * ∑ I, u y I ^ 2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    dsimp only [a]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← mul_pow, ← sq_abs (sitePartial x (χ n) y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hder n y x) 2
  have ha : Tendsto a atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa only [a, Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      ((tendsto_inv_atTop_zero.comp h₁).pow 2).mul_const (∑ x, B x ^ 2)
  have hle : (k * c) * (∫ y, S y ∂μ) ≤ 0 := by
    have hz : Tendsto (fun n => a n * ∫ y, S y ∂μ) atTop (𝓝 0) := by
      simpa only [zero_mul] using ha.mul_const (∫ y, S y ∂μ)
    exact le_of_tendsto_of_tendsto (ht.const_mul (k * c)) hz (Eventually.of_forall htest)
  have hc' : 0 < (k : ℝ) * c := mul_pos (Nat.cast_pos.mpr hk) hc
  have hzero : (∫ y, S y ∂μ) = 0 :=
    (nonpos_of_mul_nonpos_right hle hc').antisymm (integral_nonneg hnn)
  have hSzero := (integral_eq_zero_iff_of_nonneg hnn hS).mp hzero
  intro I
  filter_upwards [hSzero] with y hy
  have hsq : u y I ^ 2 ≤ S y :=
    Finset.single_le_sum (f := fun J => u y J ^ 2) (fun J _ => sq_nonneg _) (Finset.mem_univ I)
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm (hsq.trans_eq hy) (sq_nonneg _))

end Phi44.Proofs
