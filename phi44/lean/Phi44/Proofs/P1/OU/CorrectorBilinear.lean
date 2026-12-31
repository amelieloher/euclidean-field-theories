module

public import Phi44.Defs.S1314.Corrector
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Bilinear identities for the corrector comparison

The weak equation is tested with a difference of two phase-adjusted
solutions. The weighted components in its form domain ensure integrability
of the Hessian terms, even at negative bare mass.
-/

open Filter MeasureTheory
open scoped Matrix ComplexConjugate InnerProductSpace

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L] {μ : Measure (TorusField L)}
variable {u v w : TorusField L → TorusSite L → ℂ}
variable {U V W : TorusSite L → TorusField L → TorusSite L → ℂ}

private theorem ou_weakGrad_lincomb {f k : TorusField L → ℂ}
    {F K : TorusField L → TorusSite L → ℂ}
    (hf : IsWeakGrad μ f F) (hk : IsWeakGrad μ k K) (a b : ℂ) :
    IsWeakGrad μ (fun φ => a * f φ + b * k φ) (fun φ x => a * F φ x + b * K φ x) := by
  refine ⟨(hf.1.const_mul a).add (hk.1.const_mul b),
    fun x => ((hf.2.1 x).const_mul a).add ((hk.2.1 x).const_mul b), ?_⟩
  intro ψ hs hc x
  obtain ⟨hf₁, hf₂, he⟩ := hf.2.2 ψ hs hc x
  obtain ⟨hk₁, hk₂, he'⟩ := hk.2.2 ψ hs hc x
  simp only [add_mul, mul_assoc]
  refine ⟨(hf₁.const_mul a).add (hk₁.const_mul b),
    (hf₂.const_mul a).add (hk₂.const_mul b), ?_⟩
  rw [integral_add (hf₁.const_mul a) (hk₁.const_mul b),
    integral_add (hf₂.const_mul a) (hk₂.const_mul b)]
  simp only [integral_const_mul, he, he', mul_neg, neg_add]

/-- Linear combinations with coefficients depending on the site preserve the
vector form domain. -/
public theorem ou_corrector_domain_lincomb (hu : HVecDomain μ u U) (hv : HVecDomain μ v V)
    (a b : TorusSite L → ℂ) :
    HVecDomain μ (fun φ x => a x * u φ x + b x * v φ x)
      (fun x φ y => a x * U x φ y + b x * V x φ y) := by
  intro x
  refine ⟨ou_weakGrad_lincomb (hu x).1 (hv x).1 (a x) (b x), ?_⟩
  have he (φ : TorusField L) : (φ x : ℂ) * (a x * u φ x + b x * v φ x) =
      a x * ((φ x : ℂ) * u φ x) + b x * ((φ x : ℂ) * v φ x) := by ring
  simp_rw [he]
  exact ((hu x).2.const_mul _).add ((hv x).2.const_mul _)

omit [NeZero L] in
/-- The unbundled scalar pairing agrees with the Hilbert-space pairing. -/
public theorem ou_l2Inner_eq_inner {f k : TorusField L → ℂ}
    (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    l2Inner μ f k = ⟪hf.toLp f, hk.toLp k⟫_ℂ := by
  rw [l2Inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hk.coeFn_toLp] with φ hφ hkφ
  rw [hφ, hkφ, RCLike.inner_apply']

omit [NeZero L] in
private theorem ou_integrable_pair {f k : TorusField L → ℂ}
    (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    Integrable (fun φ => conj (f φ) * k φ) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hk.toLp k)).congr ?_
  filter_upwards [hf.coeFn_toLp, hk.coeFn_toLp] with φ hφ hkφ
  rw [hφ, hkφ, RCLike.inner_apply']

omit [NeZero L] in
/-- Sum the scalar pairings over the components of a vector pairing. -/
public theorem ou_l2InnerField_eq_sum {ι : Type*} [Fintype ι]
    {f k : TorusField L → ι → ℂ}
    (hf : ∀ i, MemLp (fun φ => f φ i) 2 μ) (hk : ∀ i, MemLp (fun φ => k φ i) 2 μ) :
    l2InnerField μ f k = ∑ i, l2Inner μ (fun φ => f φ i) (fun φ => k φ i) := by
  unfold l2InnerField l2Inner
  exact integral_finsetSum _ fun i _ => ou_integrable_pair (hf i) (hk i)

omit [NeZero L] in
private theorem ou_hessian_product (mass g : ℝ) (φ : TorusField L) (u v : TorusSite L → ℂ)
    (x y : TorusSite L) :
    conj (u x) * (gibbsHessian L mass g φ x y : ℂ) * v y =
      (-laplacian L x y + (if x = y then mass else 0) : ℝ) *
        (conj (u x) * v y) +
      (if x = y then (3 * g : ℝ) * (conj ((φ x : ℂ) * u x) * ((φ x : ℂ) * v x)) else 0) := by
  by_cases h : x = y
  · subst y
    simp [gibbsHessian, Complex.ofReal_add]
    ring
  · simp [gibbsHessian, h]
    ring

/-- The Hessian pairing is integrable on the vector form domain. -/
public theorem ou_integrable_hessian (mass g : ℝ) (hu : HVecDomain μ u U)
    (hv : HVecDomain μ v V) :
    Integrable (fun φ => ∑ x, ∑ y,
      conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * v φ y) μ := by
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro y _
  simp_rw [ou_hessian_product]
  apply Integrable.add ((ou_integrable_pair (hu x).1.1 (hv y).1.1).const_mul _)
  split
  · exact (ou_integrable_pair (hu x).2 (hv x).2).const_mul _
  · exact integrable_zero _ _ _

/-- Subtracting in the second argument subtracts the two form pairings. -/
public theorem ou_corrector_form_sub (mass g : ℝ) (hu : HVecDomain μ u U)
    (hv : HVecDomain μ v V) (hw : HVecDomain μ w W) :
    hForm μ mass g u U (fun φ x => v φ x - w φ x) (fun x φ y => V x φ y - W x φ y) =
      hForm μ mass g u U v V - hForm μ mass g u U w W := by
  unfold hForm
  have hg (x : TorusSite L) :
      l2InnerField μ (U x) (fun φ y => V x φ y - W x φ y) =
        l2InnerField μ (U x) (V x) - l2InnerField μ (U x) (W x) := by
    rw [ou_l2InnerField_eq_sum (k := fun φ y => V x φ y - W x φ y) (hu x).1.2.1
      (fun y => ((hv x).1.2.1 y).sub ((hw x).1.2.1 y)),
      ou_l2InnerField_eq_sum (hu x).1.2.1 (hv x).1.2.1,
      ou_l2InnerField_eq_sum (hu x).1.2.1 (hw x).1.2.1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    simp only [l2Inner, mul_sub]
    exact integral_sub (ou_integrable_pair ((hu x).1.2.1 y) ((hv x).1.2.1 y))
      (ou_integrable_pair ((hu x).1.2.1 y) ((hw x).1.2.1 y))
  have hh (φ : TorusField L) :
      (∑ x, ∑ y, conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * (v φ y - w φ y)) =
        (∑ x, ∑ y, conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * v φ y) -
        (∑ x, ∑ y, conj (u φ x) * (gibbsHessian L mass g φ x y : ℂ) * w φ y) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  simp_rw [hg, hh]
  rw [Finset.sum_sub_distrib]
  rw [integral_sub (ou_integrable_hessian mass g hu hv) (ou_integrable_hessian mass g hu hw)]
  abel

end Phi44.Proofs
