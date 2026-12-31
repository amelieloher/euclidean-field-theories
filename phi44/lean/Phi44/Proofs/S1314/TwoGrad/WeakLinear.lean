module

public import Phi44.Defs.S12.WeakCalculus
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Linearity in the scalar form domain

The increment at lines 5228–5234 is a linear combination of two
weak-generator solutions. These identities keep the weak gradients
and the generator of the combination in their respective domains.
-/

open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace Phi44.Proofs.TwoGrad

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ : Measure (ι → ℝ)}

private theorem integral_lincomb {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : Integrable f μ) (hg : Integrable g μ) (a b : ℂ) :
    (∫ x, a * f x + b * g x ∂μ) = a * (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) := by
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

private theorem integrable_pair {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => conj (f x) * g x) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply']

omit [Fintype ι] [DecidableEq ι] in
/-- The vector pairing in (T1) is linear on the second argument. -/
public theorem l2InnerField_lincomb {κ : Type*} [Fintype κ]
    {v u w : (ι → ℝ) → κ → ℂ} (hv : ∀ i, MemLp (fun x => v x i) 2 μ)
    (hu : ∀ i, MemLp (fun x => u x i) 2 μ) (hw : ∀ i, MemLp (fun x => w x i) 2 μ) (a b : ℂ) :
    l2InnerField μ v (fun x i => a * u x i + b * w x i) =
      a * l2InnerField μ v u + b * l2InnerField μ v w := by
  unfold l2InnerField
  have he (x : ι → ℝ) (i : κ) :
      conj (v x i) * (a * u x i + b * w x i) =
        a * (conj (v x i) * u x i) + b * (conj (v x i) * w x i) := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact integral_lincomb (integrable_finsetSum _ fun i _ => integrable_pair (hv i) (hu i))
    (integrable_finsetSum _ fun i _ => integrable_pair (hv i) (hw i)) a b

omit [Fintype ι] [DecidableEq ι] in
private theorem l2Inner_lincomb {v u w : (ι → ℝ) → ℂ}
    (hv : MemLp v 2 μ) (hu : MemLp u 2 μ) (hw : MemLp w 2 μ) (a b : ℂ) :
    l2Inner μ v (fun x => a * u x + b * w x) = a * l2Inner μ v u + b * l2Inner μ v w := by
  unfold l2Inner
  have he (x : ι → ℝ) : conj (v x) * (a * u x + b * w x) =
      a * (conj (v x) * u x) + b * (conj (v x) * w x) := by ring
  simp_rw [he]
  exact integral_lincomb (integrable_pair hv hu) (integrable_pair hv hw) a b

/-- Linear combinations preserve the square-integrable weak gradient. -/
public theorem weakGrad_lincomb {u w : (ι → ℝ) → ℂ}
    {U W : (ι → ℝ) → ι → ℂ} (hu : IsWeakGrad μ u U) (hw : IsWeakGrad μ w W) (a b : ℂ) :
    IsWeakGrad μ (fun x => a * u x + b * w x) (fun x i => a * U x i + b * W x i) := by
  refine ⟨(hu.1.const_mul a).add (hw.1.const_mul b),
    fun i => ((hu.2.1 i).const_mul a).add ((hw.2.1 i).const_mul b), ?_⟩
  intro ψ hψ hcs i
  obtain ⟨hu₁, hu₂, hu₃⟩ := hu.2.2 ψ hψ hcs i
  obtain ⟨hw₁, hw₂, hw₃⟩ := hw.2.2 ψ hψ hcs i
  have hlin (c d z : ℂ) : (a * c + b * d) * z = a * (c * z) + b * (d * z) := by ring
  simp_rw [hlin]
  refine ⟨(hu₁.const_mul a).add (hw₁.const_mul b), (hu₂.const_mul a).add (hw₂.const_mul b), ?_⟩
  rw [integral_lincomb hu₁ hw₁, integral_lincomb hu₂ hw₂, hu₃, hw₃]
  ring

/-- Linear combinations preserve the weak generator equation and its domain. -/
public theorem weakGenerator_lincomb {u w hu hw : (ι → ℝ) → ℂ} {U W : (ι → ℝ) → ι → ℂ}
    (hU : IsWeakGenerator μ u U hu) (hW : IsWeakGenerator μ w W hw) (a b : ℂ) :
    IsWeakGenerator μ (fun x => a * u x + b * w x)
      (fun x i => a * U x i + b * W x i) (fun x => a * hu x + b * hw x) := by
  refine ⟨weakGrad_lincomb hU.1 hW.1 a b,
    (hU.2.1.const_mul a).add (hW.2.1.const_mul b), ?_⟩
  intro ψ Ψ hψ
  rw [l2InnerField_lincomb hψ.2.1 hU.1.2.1 hW.1.2.1, l2Inner_lincomb hψ.1 hU.2.1 hW.2.1,
    hU.2.2 ψ Ψ hψ, hW.2.2 ψ Ψ hψ]
  ring

end Phi44.Proofs.TwoGrad
