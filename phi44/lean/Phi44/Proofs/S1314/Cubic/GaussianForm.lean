module

public import Phi44.Proofs.S1314.Cubic.ReferenceKernel
public import Phi44.Proofs.S1314.Cubic.ReferenceDensity
public import Phi44.Proofs.S1314.Cubic.WickDomain
public import Phi44.Proofs.S1314.Cubic.FormIntegration
import Phi44.Proofs.S7b.Mix.Calculus

/-!
# The Gaussian Wick resolvent in the weak form

The polynomial's pointwise equation represents the operator
resolvent in the Gaussian form domain. Thus the Gaussian energy also
satisfies (e.energy) at line 4787.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ENNReal ComplexConjugate

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- Every solution of a pointwise positive-rate equation for a weak
generator is a resolvent of its form on the whole domain. -/
public theorem cubic_form_of_weakGenerator {μ : Measure (TorusField N)}
    {s : ℝ} {F z J : TorusField N → ℂ} {G : TorusField N → TorusSite N → ℂ}
    (hF : IsWeakGenerator μ F G J) (hz : ∀ φ, z φ = (s : ℂ) * F φ - J φ) :
    IsFormResolvent μ Set.univ s z F G := by
  have he : z = (fun φ => (s : ℂ) * F φ) - J := funext hz
  have hM : MemLp z 2 μ := by
    rw [he]
    exact (hF.1.1.const_mul _).sub hF.2.1
  refine ⟨hM, Set.mem_univ _, hF.1, fun f v _ hf => ?_⟩
  have hi := hf.1.star.integrable_mul hF.1.1
  have hj := hf.1.star.integrable_mul hF.2.1
  have heq : l2Inner μ f z = (s : ℂ) * l2Inner μ f F - l2Inner μ f J := by
    unfold l2Inner
    have hh (φ : TorusField N) : conj (f φ) * z φ =
        (s : ℂ) * (conj (f φ) * F φ) - conj (f φ) * J φ := by
      rw [hz]
      ring
    simp_rw [hh]
    have hsub :
        (∫ φ, (s : ℂ) * (conj (f φ) * F φ) - conj (f φ) * J φ ∂μ) =
          (∫ φ, (s : ℂ) * (conj (f φ) * F φ) ∂μ) -
            ∫ φ, conj (f φ) * J φ ∂μ := integral_sub (hi.const_mul _) hj
    rw [hsub, integral_const_mul]
  rw [hF.2.2 f v hf, heq]
  ring

/-- The finite three-index inverse is the Gaussian form resolvent with
datum the zero-wave Wick cube. -/
public theorem cubic_gaussian_form_resolvent {b : ℕ} [NeZero b] (m : ℕ) {ν t u : ℝ}
    (hC : (refCov b m N ν t).PosDef) (hu : 0 < u) :
    let F := cubicReferenceSolution b m N ν t u
    IsFormResolvent (refLaw b m N ν t) Set.univ u (wickCube b m N ν t 0)
      (fun φ => (F φ : ℂ)) (fun φ i => (sitePartial i F φ : ℂ)) := by
  intro F
  let C := refCov b m N ν t
  let A := C⁻¹
  let H := cubicQuadratic A
  have hA : A.PosDef := posDef_inv_iff.mpr hC
  have hAs : A.IsSymm := by
    unfold Matrix.IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian.eq
  have hlaw : refLaw b m N ν t = gibbsLaw H := cubic_refLaw_eq_gibbs hC
  rw [hlaw]
  have hproba : IsProbabilityMeasure (gibbsLaw H) := (cubic_gaussian_gibbs C hC).1.isProbabilityMeasure
  have hmom (i : TorusSite N) (n : ℕ) : MemLp (fun φ => φ i) n (gibbsLaw H) := by
    rw [← hlaw]
    exact cubic_refLaw_all_moments ν t i n
  have hs := (mix_quadratic_derivatives hAs).1
  obtain ⟨L, hL⟩ := hs.2 2 le_rfl
  obtain ⟨B, hB, hscore⟩ := cubic_score_linear_growth H (cubic_quadratic_contDiff A) hL
  obtain ⟨h₁, h₂⟩ := cubic_referenceKernel_symmetric m hC hu
  let J (φ : TorusField N) : ℂ :=
    (∑ i, (sitePartial i (sitePartial i F) φ - sitePartial i H φ * sitePartial i F φ) : ℝ)
  have hg : IsWeakGenerator (gibbsLaw H) (fun φ => (F φ : ℂ)) (fun φ i => (sitePartial i F φ : ℂ)) J :=
    cubic_wickTensor_weakGenerator H (cubic_quadratic_contDiff A) hmom hB hscore C
      (cubicReferenceKernel b m N ν t u) h₁ h₂
  apply cubic_form_of_weakGenerator hg
  intro φ
  have he := cubic_referenceSolution_equation m hC hu φ
  have hAP (i : TorusSite N) : sitePartial i H φ = (A *ᵥ φ) i := cubic_quadratic_partial A hAs i φ
  rw [← he]
  change ((∑ i, ((A *ᵥ φ) i * sitePartial i F φ - sitePartial i (sitePartial i F) φ)) + u * F φ : ℝ) =
    (u : ℂ) * (F φ : ℂ) - J φ
  simp only [J, hAP, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  simp only [neg_sub]
  ring

/-- Equation (e.energy) for the actual Gaussian reference solution. -/
public theorem cubic_gaussian_rate_identity {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hC : (refCov b m N ν t).PosDef) {a s : ℝ} (ha : 0 < a) (has : a ≤ s) :
    let μ := refLaw b m N ν t
    let F (u : ℝ) (φ : TorusField N) : ℂ := cubicReferenceSolution b m N ν t u φ
    let G (u : ℝ) (φ : TorusField N) (i : TorusSite N) : ℂ :=
      sitePartial i (cubicReferenceSolution b m N ν t u) φ
    s ^ 2 * (sqNorm μ (F s)).toReal =
      a ^ 2 * (sqNorm μ (F a)).toReal + a * (sqNormField μ (G a)).toReal -
      s * (sqNormField μ (G s)).toReal + ∫ u in a..s, (sqNormField μ (G u)).toReal := by
  intro μ F G
  let S : Submodule ℝ (TorusField N → ℂ) := ⊤
  have he (u : ℝ) (hu : 0 < u) : IsFormResolvent μ S u (wickCube b m N ν t 0) (F u) (G u) := by
    have h := cubic_gaussian_form_resolvent m hC hu
    exact h
  exact cubic_weak_form_rate_integration μ S (wickCube b m N ν t 0) (he a ha).1 F G he ha has

end Phi44.Proofs
