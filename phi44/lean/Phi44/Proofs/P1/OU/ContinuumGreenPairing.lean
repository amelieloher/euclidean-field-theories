module

public import Phi44.Proofs.P1.OU.ContinuumHeatConvolution
public import Phi44.Proofs.P1.OU.ContinuumGreenProduct
import Phi44.Proofs.P1.OU.ContinuumGreenHeat
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Free-field covariance as a time integral of the heat orbit

The heat representation of the Green kernel is absolutely integrable
against two Schwartz tests. Fubini turns the covariance in line 206
into an integral of the heat pairing.
-/

open Filter MeasureTheory Set

namespace Phi44.Proofs

/-- The spatial covariance equals the integrated heat pairing.
The pairings under the positive-time integral are integrable. -/
public theorem ou_free_field_green_heat_pairing (hCov : FreeFieldCovarianceIntegrable.Stmt)
    (ν : ℝ) (f h : SchwartzTestFn) (v : ℝ → SchwartzTestFn)
    (hv : ∀ s q, ouAngularFourier (v s) q =
      (Real.exp (-s * euclidNorm q ^ 2) : ℂ) * ouAngularFourier h q) :
    IntegrableOn (fun s => ∫ x, f x * v s x) (Ioi 0) ∧
      freeFieldCovariance ν f h = ν⁻¹ * ∫ s in Ioi (0 : ℝ), ∫ x, f x * v s x := by
  let μ := (volume : Measure Space).prod (volume : Measure Space)
  let τ := (volume : Measure ℝ).restrict (Ioi 0)
  let G := fun z : Space × Space => f z.1 * h z.2 / (4 * Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2)
  let K := fun (z : Space × Space) (s : ℝ) =>
    (f z.1 * h z.2) * ouHeatKernel4 s (z.1 - z.2)
  have hG : Integrable G μ := ou_free_field_green_product_integrable hCov f h
  have ha : ∀ᵐ z ∂μ, z.1 ≠ z.2 := by
    refine (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr ?_
    exact Eventually.of_forall fun x => (volume.ae_ne x).mono fun _ h => h.symm
  have hk (z : Space × Space) (hz : z.1 ≠ z.2) :
      Integrable (fun s => K z s) τ ∧
      (∫ s, K z s ∂τ) = G z ∧ (∫ s, ‖K z s‖ ∂τ) = ‖G z‖ := by
    have hPos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    obtain ⟨hi, he⟩ := ou_continuum_heat_green hPos
    have hi' : Integrable (fun s => ouHeatKernel4 s (z.1 - z.2)) τ := hi
    have he' : (∫ s, ouHeatKernel4 s (z.1 - z.2) ∂τ) =
        (4 * Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2)⁻¹ := he
    refine ⟨hi'.const_mul _, ?_, ?_⟩
    · simp [K, G, he', integral_const_mul, div_eq_mul_inv]
    · have hNonneg (s : ℝ) : 0 ≤ ouHeatKernel4 s (z.1 - z.2) := by
        unfold ouHeatKernel4
        positivity
      simp only [K, norm_mul, Real.norm_of_nonneg (hNonneg _), integral_const_mul, he',
        G, div_eq_mul_inv, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity :
          0 ≤ 4 * Real.pi ^ 2 * ‖z.1 - z.2‖ ^ 2))]
  have hK : Measurable (Function.uncurry K) := by
    unfold K Function.uncurry ouHeatKernel4
    fun_prop
  have hi : Integrable (Function.uncurry K) (μ.prod τ) :=
    (integrable_prod_iff hK.aestronglyMeasurable).mpr
      ⟨ha.mono fun z hz => (hk z hz).1, hG.norm.congr (ha.mono fun z hz => (hk z hz).2.2.symm)⟩
  have he : (fun s => ∫ z, K z s ∂μ) =ᵐ[τ] fun s => ∫ x, f x * v s x := by
    filter_upwards [hi.prod_left_ae, self_mem_ae_restrict measurableSet_Ioi] with s hI hs
    rw [show (∫ z, K z s ∂μ) = ∫ x, ∫ y, K (x, y) s from integral_prod (fun z => K z s) hI]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    obtain ⟨_, hh⟩ := ou_heat_schwartz_convolution h (v s) hs (hv s) x
    change (∫ y, K (x, y) s) = f x * v s x
    rw [hh, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by dsimp [K]; ring
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  unfold freeFieldCovariance
  congr 1
  change (∫ x, ∫ y, G (x, y)) = ∫ s, (∫ x, f x * v s x) ∂τ
  rw [← integral_prod G hG]
  rw [← integral_congr_ae (ha.mono fun z hz => (hk z hz).2.1),
    integral_integral_swap hi]
  exact integral_congr_ae he

end Phi44.Proofs
