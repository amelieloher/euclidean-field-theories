module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Differentiating a dominated family of integrals

The differentiation of expectations in Lemma 11.7, paper lines 3712
and 3728, uses derivatives uniformly dominated on parameter neighborhoods.
-/

public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace Phi44.Proofs.Cum

variable {E G Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [MeasurableSpace Ω]

/-- Iterated derivatives commute with integration if every derivative through
the requested order has a locally uniform integrable bound. -/
theorem iteratedFDeriv_integral_eq (μ : Measure Ω) (F : E → Ω → G) (n : ℕ)
    (hs : ∀ a, ContDiff ℝ n (fun x => F x a))
    (hm : ∀ k ≤ n, ∀ x, AEStronglyMeasurable (fun a => iteratedFDeriv ℝ k (fun y => F y a) x) μ)
    (hb : ∀ k ≤ n, ∀ x, ∃ U ∈ 𝓝 x, ∃ B : Ω → ℝ, Integrable B μ ∧
      ∀ᵐ a ∂μ, ∀ y ∈ U, ‖iteratedFDeriv ℝ k (fun z => F z a) y‖ ≤ B a)
    (x : E) :
    iteratedFDeriv ℝ n (fun y => ∫ a, F y a ∂μ) x =
      ∫ a, iteratedFDeriv ℝ n (fun y => F y a) x ∂μ := by
  have hint (k : ℕ) (hk : k ≤ n) (y : E) :
      Integrable (fun a => iteratedFDeriv ℝ k (fun z => F z a) y) μ := by
    obtain ⟨U, hU, B, hB, hbound⟩ := hb k hk y
    exact hB.mono' (hm k hk y) (hbound.mono fun a ha => ha y (mem_of_mem_nhds hU))
  induction n generalizing x with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E G).symm
    change L (∫ a, F x a ∂μ) = ∫ a, L (F x a) ∂μ
    have h : Integrable (fun a => L (F x a)) μ := hint 0 le_rfl x
    exact (L.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (L.integrable_comp_iff.mp h)).symm
  | succ k ih =>
    have hle : k ≤ k + 1 := Nat.le_succ _
    have hi := funext (fun y => ih (fun a => (hs a).of_le (by exact_mod_cast hle))
      (fun j hj => hm j (hj.trans hle)) (fun j hj => hb j (hj.trans hle))
      y (fun j hj => hint j (hj.trans hle)))
    let L : (E [×(k + 1)]→L[ℝ] G) ≃ₗᵢ[ℝ] (E →L[ℝ] E [×k]→L[ℝ] G) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) G
    have hdiff (a : Ω) (y : E) :
        HasFDerivAt (fun z => iteratedFDeriv ℝ k (fun v => F v a) z)
          (L (iteratedFDeriv ℝ (k + 1) (fun v => F v a) y)) y := by
      have hk : (k : ℕ∞ω) < (↑(k + 1) : ℕ∞ω) := by exact_mod_cast Nat.lt_succ_self k
      have hd := (hs a).differentiable_iteratedFDeriv hk y
      simpa only [fderiv_iteratedFDeriv, Function.comp_apply, L] using hd.hasFDerivAt
    obtain ⟨U, hU, B, hB, hbound⟩ := hb (k + 1) le_rfl x
    have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F := fun y a => iteratedFDeriv ℝ k (fun z => F z a) y)
      (F' := fun y a => L (iteratedFDeriv ℝ (k + 1) (fun z => F z a) y))
      hU (.of_forall (hm k hle)) (hint k hle x)
      (L.continuous.comp_aestronglyMeasurable (hm (k + 1) le_rfl x))
      (hbound.mono fun a ha y hy => by rw [L.norm_map]; exact ha y hy) hB
      (.of_forall fun a y _ => hdiff a y)
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hi, hder.fderiv]
    change L.symm (∫ a, L (iteratedFDeriv ℝ (k + 1) (fun z => F z a) x) ∂μ) = _
    let _ : NormedAddCommGroup (E [×k]→L[ℝ] G) :=
      ContinuousMultilinearMap.normedAddCommGroup'
    let _ : NormedAddCommGroup (E →L[ℝ] E [×k]→L[ℝ] G) :=
      ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
        (E := E) (F := E [×k]→L[ℝ] G) (σ₁₂ := RingHom.id ℝ)
    have hL : Integrable (fun a => L (iteratedFDeriv ℝ (k + 1) (fun z => F z a) x)) μ :=
      hB.mono' (L.continuous.comp_aestronglyMeasurable (hm (k + 1) le_rfl x))
        (hbound.mono fun a ha => by rw [L.norm_map]; exact ha x (mem_of_mem_nhds hU))
    ext v
    change ((∫ a, L (iteratedFDeriv ℝ (k + 1) (fun z => F z a) x) ∂μ) (v 0)) (Fin.tail v) = _
    rw [ContinuousLinearMap.integral_apply hL,
      ContinuousMultilinearMap.integral_apply
        (hL.apply_continuousLinearMap (v 0)),
      ContinuousMultilinearMap.integral_apply (hint (k + 1) le_rfl x)]
    rfl

end Phi44.Proofs.Cum
