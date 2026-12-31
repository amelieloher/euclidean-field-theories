module

public import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! The finite sums and squared norms in (e.oneform), paper lines 4153–4154. -/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.OneForm

variable {X E : Type*} [Fintype X] [MeasurableSpace E] {μ : Measure E}

omit [Fintype X] in
private theorem sumMemLp (S : Finset X) {D : E → X → ℂ}
    (hD : ∀ i, MemLp (fun z => D z i) 2 μ) :
    MemLp (fun z => ∑ i ∈ S, D z i) 2 μ := by
  exact memLp_finsetSum S fun i _ => hD i

omit [Fintype X] in
private theorem integralDouble (S : Finset X) (F : E → X → X → ℂ)
    (hF : ∀ i j, Integrable (fun z => F z i j) μ) :
    (∫ z, ∑ i ∈ S, ∑ j ∈ S, F z i j ∂μ) = ∑ i ∈ S, ∑ j ∈ S, ∫ z, F z i j ∂μ := by
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S fun j _ => hF i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum S (fun j _ => hF i j)

private theorem squareSub (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem assemble (S : Finset X) (v D : E → X → ℂ) (U : E → X → X → ℂ)
    (P : E → X → X → ℝ) (hv : ∀ z i, i ∉ S → v z i = 0)
    (hD : ∀ i, MemLp (fun z => D z i) 2 μ) (hU : ∀ i j, MemLp (fun z => U z i j) 2 μ)
    (hP : ∀ i j, Integrable (fun z => conj (v z i) * (P z i j : ℂ) * v z j) μ)
    (hpair : ∀ i j,
      (∫ z, conj (D z i) * D z j ∂μ) =
        (∫ z, conj (U z i j) * U z j i ∂μ) +
          ∫ z, conj (v z i) * (P z i j : ℂ) * v z j ∂μ) :
    (∑ i ∈ S, ∑ j ∈ S, (∫⁻ z, ‖U z i j‖ₑ ^ 2 ∂μ).toReal) +
        (∫ z, (∑ i, ∑ j, conj (v z i) * (P z i j : ℂ) * v z j).re ∂μ) =
      (∫⁻ z, ‖∑ i ∈ S, D z i‖ₑ ^ 2 ∂μ).toReal +
        1 / 2 * ∑ i ∈ S, ∑ j ∈ S, (∫⁻ z, ‖U z i j - U z j i‖ₑ ^ 2 ∂μ).toReal := by
  classical
  let B := fun z i j => conj (v z i) * (P z i j : ℂ) * v z j
  have hBD z : (∑ i, ∑ j, B z i j) = ∑ i ∈ S, ∑ j ∈ S, B z i j := by
    conv_lhs =>
      arg 2
      ext i
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [B, hv z j hj])]
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [B, hv z i hi])]
  have hDiv : (∫ z, ‖∑ i ∈ S, D z i‖ ^ 2 ∂μ) =
      (∑ i ∈ S, ∑ j ∈ S, ∫ z, conj (D z i) * D z j ∂μ).re := by
    rw [← integralDouble S (fun z i j => conj (D z i) * D z j)
      (fun i j => integrableInner (hD i) (hD j))]
    have he (z : E) :
        (∑ i ∈ S, ∑ j ∈ S, conj (D z i) * D z j) = (‖∑ i ∈ S, D z i‖ ^ 2 : ℝ) := by
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
    rw [integral_congr_ae (ae_of_all _ he)]
    rw [show (∫ z, (↑(‖∑ i ∈ S, D z i‖ ^ 2) : ℂ) ∂μ) =
      (↑(∫ z, ‖∑ i ∈ S, D z i‖ ^ 2 ∂μ) : ℂ) from integral_complex_ofReal, Complex.ofReal_re]
  have hHess : (∫ z, (∑ i, ∑ j, B z i j).re ∂μ) =
      (∑ i ∈ S, ∑ j ∈ S, ∫ z, B z i j ∂μ).re := by
    simp_rw [hBD]
    rw [← integralDouble S B hP]
    exact integral_re (integrable_finsetSum S fun i _ =>
      integrable_finsetSum S fun j _ => hP i j)
  let Q := ∑ i ∈ S, ∑ j ∈ S, ∫ z, ‖U z i j‖ ^ 2 ∂μ
  let C := (∑ i ∈ S, ∑ j ∈ S, ∫ z, conj (U z i j) * U z j i ∂μ).re
  have hCurl : (∑ i ∈ S, ∑ j ∈ S, ∫ z, ‖U z i j - U z j i‖ ^ 2 ∂μ) = Q + Q - 2 * C := by
    have hij (i j : X) :
        (∫ z, ‖U z i j - U z j i‖ ^ 2 ∂μ) =
          (∫ z, ‖U z i j‖ ^ 2 ∂μ) + (∫ z, ‖U z j i‖ ^ 2 ∂μ) -
            2 * (∫ z, conj (U z i j) * U z j i ∂μ).re := by
      simp_rw [squareSub]
      have hp := integrableInner (hU i j) (hU j i)
      have hsum : Integrable (fun z => ‖U z i j‖ ^ 2 + ‖U z j i‖ ^ 2) μ :=
        (integrableNormSq (hU i j)).add (integrableNormSq (hU j i))
      have hmul : Integrable (fun z => 2 * (conj (U z i j) * U z j i).re) μ := hp.re.const_mul 2
      rw [integral_sub hsum hmul, integral_add (integrableNormSq (hU i j)) (integrableNormSq (hU j i)),
        integral_const_mul]
      congr 2
      exact integral_re hp
    simp_rw [hij, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change Q + (∑ i ∈ S, ∑ j ∈ S, ∫ z, ‖U z j i‖ ^ 2 ∂μ) - _ = _
    have hflip : (∑ i ∈ S, ∑ j ∈ S, ∫ z, ‖U z j i‖ ^ 2 ∂μ) = Q :=
      Finset.sum_comm
    rw [hflip]
    have hre (T : X → ℂ) : (∑ i ∈ S, T i).re = ∑ i ∈ S, (T i).re :=
      map_sum Complex.reCLM T S
    simp only [C, hre]
  have hQ (i j : X) := sqNormReal (hU i j)
  have hC (i j : X) : (∫⁻ z, ‖U z i j - U z j i‖ₑ ^ 2 ∂μ).toReal =
      ∫ z, ‖U z i j - U z j i‖ ^ 2 ∂μ := sqNormReal ((hU i j).sub (hU j i))
  simp_rw [hQ, hC]
  rw [sqNormReal (sumMemLp S hD), hDiv, hCurl]
  change Q + (∫ z, (∑ i, ∑ j, B z i j).re ∂μ) = _
  rw [hHess]
  simp_rw [hpair, Finset.sum_add_distrib]
  rw [Complex.add_re]
  change Q + _ = C + _ + _
  ring

end Phi44.Proofs.OneForm
