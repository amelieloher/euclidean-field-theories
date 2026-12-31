module

public import Phi44.Defs.S12.Setup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Sesquilinearity and weak gradient subtraction for testing the response equations. -/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.S12Testing

variable {N : ℕ} [NeZero N]
variable {μ : Measure (TorusField N)}

omit [NeZero N] in
public theorem scalar_add {f g h : TorusField N → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    l2Inner μ f (g + h) = l2Inner μ f g + l2Inner μ f h := by
  unfold l2Inner
  simp only [Pi.add_apply, mul_add]
  exact integral_add (hf.star.integrable_mul hg) (hf.star.integrable_mul hh)

omit [NeZero N] in
public theorem scalar_scale (f g : TorusField N → ℂ) (a : ℂ) :
    l2Inner μ f (a • g) = a * l2Inner μ f g := by
  unfold l2Inner
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (conj (_ : ℂ)) a, integral_const_mul]

omit [NeZero N] in
public theorem scalar_sub {f g h : TorusField N → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    l2Inner μ f (g - h) = l2Inner μ f g - l2Inner μ f h := by
  unfold l2Inner
  simp only [Pi.sub_apply, mul_sub]
  exact integral_sub (hf.star.integrable_mul hg) (hf.star.integrable_mul hh)

public theorem field_sub {U V W : TorusField N → TorusSite N → ℂ}
    (hU : ∀ i, MemLp (fun φ => U φ i) 2 μ) (hV : ∀ i, MemLp (fun φ => V φ i) 2 μ)
    (hW : ∀ i, MemLp (fun φ => W φ i) 2 μ) :
    l2InnerField μ U (V - W) = l2InnerField μ U V - l2InnerField μ U W := by
  unfold l2InnerField
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact integral_sub (integrable_finsetSum _ fun i _ => (hU i).star.integrable_mul (hV i))
    (integrable_finsetSum _ fun i _ => (hU i).star.integrable_mul (hW i))

public theorem field_scale (U V : TorusField N → TorusSite N → ℂ) (a : ℂ) :
    l2InnerField μ U (a • V) = a * l2InnerField μ U V := by
  unfold l2InnerField
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (conj (_ : ℂ)) a, ← Finset.mul_sum, integral_const_mul]

public theorem weakGrad_sub_smul {f g : TorusField N → ℂ} {U V : TorusField N → TorusSite N → ℂ}
    (hf : IsWeakGrad μ f U) (hg : IsWeakGrad μ g V) (a : ℂ) :
    IsWeakGrad μ (f - a • g) (U - a • V) := by
  refine ⟨hf.1.sub (hg.1.const_smul a), fun i => (hf.2.1 i).sub ((hg.2.1 i).const_smul a), ?_⟩
  intro ψ hs hc i
  obtain ⟨hfI, hUI, hfE⟩ := hf.2.2 ψ hs hc i
  obtain ⟨hgI, hVI, hgE⟩ := hg.2.2 ψ hs hc i
  simp only [Pi.sub_apply, Pi.smul_apply, sub_mul, smul_mul_assoc]
  simp only [smul_eq_mul]
  refine ⟨hfI.sub (hgI.const_mul a), hUI.sub (hVI.const_mul a), ?_⟩
  rw [integral_sub hfI (hgI.const_mul a), integral_sub hUI (hVI.const_mul a), integral_const_mul,
    integral_const_mul, hfE, hgE]
  ring

omit [NeZero N] in
public theorem scalar_symm (f g : TorusField N → ℂ) :
    l2Inner μ f g = conj (l2Inner μ g f) := by
  unfold l2Inner
  rw [← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun φ => ?_
  change conj (f φ) * g φ = conj (conj (g φ) * f φ)
  rw [map_mul, Complex.conj_conj, mul_comm]

omit [NeZero N] in
public theorem scalar_self {f : TorusField N → ℂ} (hf : MemLp f 2 μ) :
    l2Inner μ f f = ((sqNorm μ f).toReal : ℂ) := by
  have hh (φ : TorusField N) : conj (f φ) * f φ = (‖f φ‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold l2Inner sqNorm
  simp_rw [hh, integral_complex_ofReal, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun φ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).aestronglyMeasurable]

public theorem field_symm (v w : TorusField N → TorusSite N → ℂ) :
    l2InnerField μ v w = conj (l2InnerField μ w v) := by
  unfold l2InnerField
  rw [← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun φ => ?_
  change ∑ x, conj (v φ x) * w φ x = conj (∑ x, conj (w φ x) * v φ x)
  simp only [map_sum, map_mul, Complex.conj_conj, mul_comm]

public theorem field_congr_right {v w w' : TorusField N → TorusSite N → ℂ}
    (h : ∀ i, (fun φ => w φ i) =ᵐ[μ] fun φ => w' φ i) :
    l2InnerField μ v w = l2InnerField μ v w' := by
  unfold l2InnerField
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr h] with φ hφ
  exact Finset.sum_congr rfl fun i _ => congrArg (conj (v φ i) * ·) (hφ i)

omit [NeZero N] in
public theorem scalar_congr_right {f g g' : TorusField N → ℂ}
    (h : g =ᵐ[μ] g') : l2Inner μ f g = l2Inner μ f g' :=
  integral_congr_ae (h.mono fun φ hφ => congrArg (conj (f φ) * ·) hφ)

end Phi44.Proofs.S12Testing
