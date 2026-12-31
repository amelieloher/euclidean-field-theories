module

public import Phi44.Defs.S12.WeakCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Differentiation of a linear tilt for (L^2) data, used in both one-step
identities of (e.chain), paper lines 3859–3864. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.EChain

variable {X Y E : Type*} [Fintype X] [Fintype Y]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem expNorm_memLp {μ : Measure (X → ℝ)}
    (hExp : ∀ a : ℝ, Integrable (fun z => Real.exp (a * ‖z‖)) μ)
    (a : ℝ) : MemLp (fun z => Real.exp (a * ‖z‖)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (hExp a).aestronglyMeasurable).2
  convert hExp (2 * a) using 1
  funext z
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- Differentiate the unnormalised integral with respect to the tilt. -/
private theorem tiltRaw {μ : Measure (X → ℝ)}
    (hExp : ∀ a : ℝ, Integrable (fun z => Real.exp (a * ‖z‖)) μ)
    (L : (X → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ))
    {F : (X → ℝ) → E} (hF : MemLp F 2 μ) :
    let N (s : Y → ℝ) := ∫ z, Real.exp (L z s) • F z ∂μ
    let N' (s : Y → ℝ) := ∫ z, (L z).smulRight (Real.exp (L z s) • F z) ∂μ
    (∀ s, Integrable (fun z => Real.exp (L z s) • F z) μ) ∧
    (∀ s, Integrable (fun z => (L z).smulRight (Real.exp (L z s) • F z)) μ) ∧
    ∀ s, HasFDerivAt N (N' s) s := by
  intro N N'
  let A (s : Y → ℝ) (z : X → ℝ) := Real.exp (L z s) • F z
  let B (s : Y → ℝ) (z : X → ℝ) := (L z).smulRight (A s z)
  have hA (s : Y → ℝ) : AEStronglyMeasurable (A s) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ s).continuous.comp L.continuous).rexp
      |>.aestronglyMeasurable.smul hF.aestronglyMeasurable
  have hB (s : Y → ℝ) : AEStronglyMeasurable (B s) μ := by
    have hc : Continuous (fun p : (((Y → ℝ) →L[ℝ] ℝ) × E) => p.1.smulRight p.2) :=
      ((ContinuousLinearMap.smulRightL ℝ (Y → ℝ) E).continuous.comp continuous_fst).clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (L.continuous.aestronglyMeasurable.prodMk (hA s))
  have hbase (r : ℝ) : Integrable (fun z => Real.exp (r * ‖z‖) * ‖F z‖) μ := by
    have hm : MemLp (fun z => Real.exp (r * ‖z‖) * ‖F z‖) 1 μ :=
      (expNorm_memLp hExp r).mul hF.norm
    exact memLp_one_iff_integrable.mp hm
  have hbound {s : Y → ℝ} {r : ℝ} (hs : ‖s‖ ≤ r) (z : X → ℝ) :
      ‖A s z‖ ≤ Real.exp ((‖L‖ * r) * ‖z‖) * ‖F z‖ := by
    have hLs : L z s ≤ (‖L‖ * r) * ‖z‖ := by
      calc
        _ ≤ ‖L z s‖ := le_abs_self _
        _ ≤ ‖L z‖ * ‖s‖ := (L z).le_opNorm s
        _ ≤ (‖L‖ * ‖z‖) * r :=
          mul_le_mul (L.le_opNorm z) hs (norm_nonneg _) (by positivity)
        _ = _ := by ring
    change ‖Real.exp (L z s) • F z‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hLs) (norm_nonneg _)
  let bound (r : ℝ) (z : X → ℝ) :=
    ‖L‖ * (Real.exp ((‖L‖ * r + 1) * ‖z‖) * ‖F z‖)
  have hb (r : ℝ) : Integrable (bound r) μ := (hbase _).const_mul _
  have hbd {s : Y → ℝ} {r : ℝ} (hs : ‖s‖ ≤ r) (z : X → ℝ) : ‖B s z‖ ≤ bound r z := by
    have hz : ‖z‖ ≤ Real.exp ‖z‖ :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    change ‖(L z).smulRight (A s z)‖ ≤ _
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc
      _ ≤ (‖L‖ * Real.exp ‖z‖) * (Real.exp ((‖L‖ * r) * ‖z‖) * ‖F z‖) :=
        mul_le_mul ((L.le_opNorm z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
          (hbound hs z) (norm_nonneg _) (by positivity)
      _ = bound r z := by
        dsimp only [bound]
        rw [show (‖L‖ * r + 1) * ‖z‖ = ‖z‖ + (‖L‖ * r) * ‖z‖ by ring, Real.exp_add]
        ring
  have hi (s : Y → ℝ) : Integrable (A s) μ :=
    (hbase _).mono' (hA s) (ae_of_all _ (hbound (s := s) le_rfl))
  refine ⟨hi, fun s => (hb ‖s‖).mono' (hB s) (ae_of_all _ (hbd (s := s) le_rfl)), fun s => ?_⟩
  have hnear : {t : Y → ℝ | ‖t‖ < ‖s‖ + 1} ∈ 𝓝 s :=
    (continuous_norm.continuousAt : ContinuousAt (fun p : Y → ℝ => ‖p‖) s).eventually
      (gt_mem_nhds (lt_add_one _))
  have hd (t : Y → ℝ) (z : X → ℝ) : HasFDerivAt (fun p => A p z) (B t z) t := by
    convert (((L z).hasFDerivAt.exp).smul_const (F z)) using 1
    ext v
    simp only [B, A, ContinuousLinearMap.smulRight_apply, smul_apply, smul_smul]
    congr 1
    ring
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hnear
    (Eventually.of_forall hA) (hi s) (hB s)
    (ae_of_all _ fun z t ht => hbd (le_of_lt ht) z)
    (hb (‖s‖ + 1)) (ae_of_all _ fun z t _ => hd t z)

/-- The derivative of the normalised posterior is its centered linear score. -/
public theorem tiltGradientL2 [DecidableEq Y] {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ]
    (hExp : ∀ a : ℝ, Integrable (fun z => Real.exp (a * ‖z‖)) μ)
    (L : (X → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ))
    {F : (X → ℝ) → E} (hF : MemLp F 2 μ) :
    let κ (s : Y → ℝ) := μ.tilted (fun z => L z s)
    let T (s : Y → ℝ) := ∫ z, F z ∂κ s
    Differentiable ℝ T ∧ ∀ s y,
      partialAt T y s =
        ∫ z, (L z (Pi.single y 1) - ∫ w, L w (Pi.single y 1) ∂κ s) • F z ∂κ s := by
  intro κ T
  have h1 : MemLp (fun _ : X → ℝ => (1 : ℝ)) 2 μ := memLp_const _
  obtain ⟨_, hi, hd⟩ := tiltRaw hExp L hF
  obtain ⟨hz, hiz, hdz⟩ := tiltRaw hExp L h1
  simp only [smul_eq_mul, mul_one] at hz hiz hdz
  let Z (s : Y → ℝ) := ∫ z, Real.exp (L z s) ∂μ
  let N (s : Y → ℝ) := ∫ z, Real.exp (L z s) • F z ∂μ
  have hZ (s : Y → ℝ) : 0 < Z s := integral_exp_pos (hz s)
  have he (s : Y → ℝ) : T s = (Z s)⁻¹ • N s := by
    change (∫ z, F z ∂μ.tilted (fun z => L z s)) = _
    rw [integral_tilted, ← integral_smul]
    simp only [Z, smul_smul, div_eq_inv_mul]
  have hD (s : Y → ℝ) := ((hasDerivAt_inv (hZ s).ne').comp_hasFDerivAt s (hdz s)).smul (hd s)
  have htEq : T = (fun s => (Z s)⁻¹ • N s) := funext he
  have hT (s : Y → ℝ) :
      HasFDerivAt T
        ((Z s)⁻¹ • (∫ z, (L z).smulRight (Real.exp (L z s) • F z) ∂μ) +
          ((-(Z s ^ 2)⁻¹) • (∫ z, (L z).smulRight (Real.exp (L z s)) ∂μ)).smulRight (N s)) s := by
    rw [htEq]
    exact hD s
  refine ⟨fun s => (hT s).differentiableAt, fun s y => ?_⟩
  let e : Y → ℝ := Pi.single y 1
  let c : ℝ := ∫ w, L w e ∂κ s
  have hc : c = (Z s)⁻¹ * ∫ z, (L z).smulRight (Real.exp (L z s)) e ∂μ := by
    change (∫ w, L w e ∂μ.tilted (fun z => L z s)) = _
    rw [integral_tilted, ← integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ContinuousLinearMap.smulRight_apply, smul_eq_mul, div_eq_inv_mul, Z]
    ring
  have hG : Integrable (fun z => (L z).smulRight (Real.exp (L z s) • F z) e) μ :=
    ((ContinuousLinearMap.apply ℝ E e).integrable_comp (hi s))
  have hn : Integrable (fun z => Real.exp (L z s) • F z) μ := (tiltRaw hExp L hF).1 s
  have hA : (∫ z, (L z e - c) • F z ∂κ s) =
      (Z s)⁻¹ • ((∫ z, (L z).smulRight (Real.exp (L z s) • F z) e ∂μ) - c • N s) := by
    change (∫ z, (L z e - c) • F z ∂μ.tilted (fun z => L z s)) = _
    have hcn : c • N s = ∫ z, c • (Real.exp (L z s) • F z) ∂μ :=
      (integral_smul c _).symm
    have hnc : Integrable (fun z => c • (Real.exp (L z s) • F z)) μ := hn.smul c
    rw [integral_tilted, hcn, ← integral_sub hG hnc, ← integral_smul]
    apply integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [ContinuousLinearMap.smulRight_apply, smul_smul, ← sub_smul, Z]
    congr 1
    ring
  change fderiv ℝ T s e = ∫ z, (L z e - c) • F z ∂κ s
  rw [(hT s).fderiv, hA, hc]
  simp only [add_apply, smul_apply, ContinuousLinearMap.integral_apply (hi s),
    ContinuousLinearMap.integral_apply (hiz s), ContinuousLinearMap.smulRight_apply]
  rw [smul_sub, sub_eq_add_neg, ← neg_smul]
  congr 1
  rw [smul_smul]
  congr 1
  rw [smul_eq_mul, ← inv_pow]
  ring

end Phi44.Proofs.EChain
