module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S12.OneForm.Smooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring

/-!
# Differentiating the response operator

The drift commutator gives the Hessian in each tensor index.
The derivative of the Hessian in the second differentiation is diagonal,
as used at paper line 4191.
-/

open scoped ContDiff

namespace Phi44.Proofs

open OneForm (smoothPartial)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The classical differential expression of the scalar Gibbs generator. -/
@[expose] public noncomputable def localityGenerator (H : (ι → ℝ) → ℝ) (F : (ι → ℝ) → ℂ)
    (φ : ι → ℝ) : ℂ :=
  ∑ i, (partialAt (partialAt F i) i φ -
    ((partialAt H i φ : ℝ) : ℂ) * partialAt F i φ)

/-- A partial derivative commutes with the diffusion part and differentiates the drift. -/
public theorem locality_partial_generator {H : (ι → ℝ) → ℝ} {F : (ι → ℝ) → ℂ}
    (hH : ContDiff ℝ ∞ H) (hF : ContDiff ℝ ∞ F) (j : ι) (φ : ι → ℝ) :
    partialAt (localityGenerator H F) j φ =
      localityGenerator H (partialAt F j) φ -
        ∑ i, ((partialAt (partialAt H i) j φ : ℝ) : ℂ) * partialAt F i φ := by
  have comm {f : (ι → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (i j : ι) :
      partialAt (partialAt f i) j = partialAt (partialAt f j) i := by
    funext z
    have hd := (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero z
    change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) z (Pi.single j 1) =
      fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) z (Pi.single i 1)
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using hf.contDiffAt.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single i 1)
  let a (i : ι) (x : ι → ℝ) := ((partialAt H i x : ℝ) : ℂ)
  let b (i : ι) := partialAt F i
  have ha (i : ι) : ContDiff ℝ ∞ (a i) := Complex.ofRealCLM.contDiff.comp (smoothPartial hH i)
  have hb (i : ι) : ContDiff ℝ ∞ (b i) := smoothPartial hF i
  have hda (i : ι) : partialAt (a i) j φ = ((partialAt (partialAt H i) j φ : ℝ) : ℂ) :=
    congrArg (fun T : (ι → ℝ) →L[ℝ] ℂ => T (Pi.single j 1))
      (Complex.ofRealCLM.hasFDerivAt.comp φ
        (((smoothPartial hH i).differentiable (by simp) φ).hasFDerivAt)).fderiv
  have term (i : ι) :
      partialAt (fun x => partialAt (b i) i x - a i x * b i x) j φ =
        partialAt (partialAt (partialAt F j) i) i φ -
          a i φ * partialAt (partialAt F j) i φ -
          partialAt (a i) j φ * b i φ := by
    have h := (((smoothPartial (hb i) i).differentiable (by simp) φ).hasFDerivAt.sub
      ((((ha i).differentiable (by simp) φ).hasFDerivAt).mul
        (((hb i).differentiable (by simp) φ).hasFDerivAt))).fderiv
    change partialAt (partialAt (b i) i - a i * b i) j φ = _
    change fderiv ℝ (partialAt (b i) i - a i * b i) φ (Pi.single j 1) = _
    rw [h]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    change partialAt (partialAt (b i) i) j φ -
        (a i φ * partialAt (b i) j φ + b i φ * partialAt (a i) j φ) = _
    rw [comm (hb i) i j, show partialAt (b i) j = _ from comm hF i j]
    ring
  have hs : localityGenerator H F = fun x => ∑ i, (partialAt (b i) i x - a i x * b i x) := rfl
  have hsum : partialAt (localityGenerator H F) j φ =
      ∑ i, partialAt (fun x => partialAt (b i) i x - a i x * b i x) j φ := by
    rw [hs]
    change fderiv ℝ (fun x => ∑ i, (partialAt (b i) i x - a i x * b i x)) φ
      (Pi.single j 1) = _
    rw [fderiv_fun_sum (fun i _ =>
      ((smoothPartial (hb i) i).sub ((ha i).mul (hb i))).differentiable (by simp) φ)]
    exact _root_.sum_apply _ _ _
  rw [hsum]
  simp only [term, hda, localityGenerator, Finset.sum_sub_distrib]
  rfl

end Phi44.Proofs
