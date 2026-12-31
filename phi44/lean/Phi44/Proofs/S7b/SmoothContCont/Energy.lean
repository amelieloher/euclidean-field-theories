module

public import Phi44.Proofs.S7b.Transfer.Scalar
import Phi44.Proofs.S7b.HsInv.Coercivity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A cutoff energy estimate for field derivatives of solutions
to the transfer equations at paper lines 1588–1591. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Phi44.Proofs.SmoothContCont

open TransferRegularity

variable {X : Type*} [Fintype X] [DecidableEq X]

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

/-- If a smooth scalar field and its diffusion are square integrable, each
field derivative is square integrable, by testing with a cutoff times the field. -/
public theorem memLp_partial_of_generator {W u : (X → ℝ) → ℝ}
    (hP : IsProbabilityMeasure (gibbsLaw W)) (hW : ContDiff ℝ ∞ W) (hu : ContDiff ℝ ∞ u)
    (hU : MemLp u 2 (gibbsLaw W)) (hG : MemLp (scalarGenerator W u) 2 (gibbsLaw W)) (x : X) :
    MemLp (sitePartial x u) 2 (gibbsLaw W) := by
  let μ := gibbsLaw W
  let χ := scaledBump X
  obtain ⟨B, hB, hD⟩ := scaledBump_deriv_bound (X := X)
  let A := ∑ j, B j ^ 2
  let K (z : X → ℝ) := |u z * scalarGenerator W u z| + (2 * A) * u z ^ 2
  have hc₀ (n z) : 0 ≤ χ n z := (centeredBump X).nonneg
  have hc₁ (n z) : χ n z ≤ 1 := (centeredBump X).le_one
  have hcb (n z) : χ n z ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (hc₀ n z) (hc₁ n z) 2).trans_eq (one_pow _)
  let E (n : ℕ) (z : X → ℝ) := χ n z ^ 2 * sitePartial x u z ^ 2
  have hE₀ (n z) : 0 ≤ E n z := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE (n : ℕ) : Integrable (E n) μ := by
    have hc := compact_scaledBump (X := X) n
    exact (((smooth_scaledBump n).pow 2).continuous.mul
      ((contDiff_sitePartial x hu).pow 2).continuous).integrable_of_hasCompactSupport
        (hc.comp_left (g := fun r : ℝ => r ^ (2 : ℕ)) (zero_pow (by decide))).mul_right
  have htest (n : ℕ) : (∫ z, E n z ∂μ) ≤ 2 * ∫ z, K z ∂μ := by
    let ψ (z : X → ℝ) := (χ n z * χ n z) * u z
    have hχ := smooth_scaledBump (X := X) n
    have hχc := compact_scaledBump (X := X) n
    have hψ := (hχ.mul hχ).mul hu
    have hψc : HasCompactSupport ψ := hχc.mul_right.mul_right
    let P (z : X → ℝ) := ∑ j, sitePartial j u z * sitePartial j ψ z
    let Q (z : X → ℝ) := ψ z * scalarGenerator W u z
    have hP' : Integrable P μ := integrable_finsetSum _ fun j _ =>
      ((contDiff_sitePartial j hu).continuous.mul (contDiff_sitePartial j hψ).continuous)
        |>.integrable_of_hasCompactSupport (compact_sitePartial j hψc).mul_left
    have hQ : Integrable Q μ := (hψ.continuous.mul (scalarGenerator_continuous hW hu))
      |>.integrable_of_hasCompactSupport hψc.mul_right
    have hpair : (∫ z, Q z ∂μ) = ∫ z, P z ∂μ := scalarGenerator_pair hP hW hu hψ hψc
    have hpoint (z : X → ℝ) : E n z / 2 ≤ P z + (2 * A) * u z ^ 2 := by
      have hterm (j : X) :
          (χ n z ^ 2 * sitePartial j u z ^ 2) / 2 ≤
            sitePartial j u z * sitePartial j ψ z + 2 * (B j ^ 2 * u z ^ 2) := by
        have hd : |sitePartial j (χ n) z| ≤ B j := (hD n z j).trans
          (mul_le_of_le_one_left (hB j) (inv_le_one_of_one_le₀ (by simp)))
        have hsq : (sitePartial j (χ n) z * u z) ^ 2 ≤ B j ^ 2 * u z ^ 2 := by
          rw [mul_pow, ← sq_abs (sitePartial j (χ n) z)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd 2) (sq_nonneg _)
        have hψ' : sitePartial j ψ z =
            2 * χ n z * sitePartial j (χ n) z * u z + χ n z ^ 2 * sitePartial j u z := by
          dsimp only [ψ]
          rw [hs_sitePartial_mul (hχ.mul hχ) hu, hs_sitePartial_mul hχ hχ]
          ring
        rw [hψ']
        nlinarith only [hsq, sq_nonneg (χ n z * sitePartial j u z +
          2 * (sitePartial j (χ n) z * u z))]
      have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
      have hh := Finset.single_le_sum (f := fun j => χ n z ^ 2 * sitePartial j u z ^ 2 / 2)
        (fun j _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
        (Finset.mem_univ x)
      simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hs
      rw [← Finset.sum_div, ← Finset.mul_sum] at hh
      have he : E n z / 2 ≤ P z + 2 * (A * u z ^ 2) := hh.trans hs
      simpa only [mul_assoc] using he
    have hi := (memLp_two_iff_integrable_sq hU.aestronglyMeasurable).mp hU
    have hbound := integral_mono ((hE n).div_const 2) (hP'.add (hi.const_mul (2 * A))) hpoint
    change (∫ z, E n z / 2 ∂μ) ≤ ∫ z, P z + (2 * A) * u z ^ 2 ∂μ at hbound
    rw [integral_div, integral_add hP' (hi.const_mul (2 * A)), ← hpair] at hbound
    have hq : Q ≤ fun z => |u z * scalarGenerator W u z| := fun z => by
      change ψ z * scalarGenerator W u z ≤ _
      have hq' : ψ z * scalarGenerator W u z = χ n z ^ 2 * (u z * scalarGenerator W u z) := by
        dsimp only [ψ]; ring
      rw [hq']
      exact ((le_abs_self _).trans_eq (abs_mul _ _)).trans (by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hcb n z))
    have hqi := integral_mono hQ (hU.integrable_mul hG).abs hq
    change (∫ z, Q z ∂μ) ≤ ∫ z, |u z * scalarGenerator W u z| ∂μ at hqi
    have hki : (∫ z, K z ∂μ) =
        (∫ z, |u z * scalarGenerator W u z| ∂μ) + ∫ z, (2 * A) * u z ^ 2 ∂μ :=
      integral_add (hU.integrable_mul hG).abs (hi.const_mul (2 * A))
    linarith only [hbound, hqi, hki]
  have hlim (z : X → ℝ) : ∀ᶠ n in atTop, E n z = sitePartial x u z ^ 2 := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : χ n z = 1 := by
      apply (centeredBump X).one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      change ((n : ℝ) + 1)⁻¹ * ‖z‖ ≤ 1
      rw [← div_eq_inv_mul, div_le_one (by positivity)]
      exact hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
    simp [E, h]
  have hFatou := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun n z => ENNReal.ofReal (E n z))
    (fun n => (hE n).aemeasurable.ennreal_ofReal)
  have hle : liminf (fun n => ∫⁻ z, ENNReal.ofReal (E n z) ∂μ) atTop ≤
      ENNReal.ofReal (2 * ∫ z, K z ∂μ) := by
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards with n
    rw [← ofReal_integral_eq_lintegral_ofReal (hE n) (ae_of_all _ (hE₀ n))]
    exact ENNReal.ofReal_le_ofReal (htest n)
  apply (memLp_two_iff_integrable_sq (contDiff_sitePartial x hu).continuous.aestronglyMeasurable).mpr
  refine ⟨((contDiff_sitePartial x hu).continuous.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ fun z => sq_nonneg _)]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2 * ∫ z, K z ∂μ))
  apply (le_trans _ hFatou).trans hle
  apply le_of_eq
  apply lintegral_congr
  intro z
  exact ((tendsto_const_nhds.congr' ((hlim z).mono fun n hn =>
    congrArg ENNReal.ofReal hn.symm)).liminf_eq).symm

end Phi44.Proofs.SmoothContCont
