module

public import Phi44.Proofs.P1.OU.SmoothTorusBracket
public import Phi44.Defs.S8b.Waves
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Generator in the time-augmented torus Itô formula

The Euclidean trace term gives the sum of spatial second partial
derivatives. The first-order drift splits as the temporal derivative
and the Langevin drift acting on the field argument.
-/

open Filter MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

open TorusRev

variable {L : ℕ} [NeZero L]

private noncomputable def ouTorusCoord :
    (ℝ × TorusE L) →L[ℝ] (ℝ × TorusField L) :=
  (ContinuousLinearMap.fst ℝ ℝ (TorusE L)).prod
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite L => ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ ℝ (TorusE L)))

private theorem ou_torus_force_partial (m g : ℝ) (x : TorusE L) (i : TorusSite L) :
    torusForce L m g x i = sitePartial i (gibbsEnergy L m g) (WithLp.ofLp x) := by
  let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : TorusSite L => ℝ)).symm.toContinuousLinearMap
  have he := (hasFDerivAt_torusPot m g x).comp (WithLp.ofLp x) C.hasFDerivAt
  have hD : HasFDerivAt (gibbsEnergy L m g)
      ((InnerProductSpace.toDual ℝ (TorusE L) (torusForce L m g x)).comp C) (WithLp.ofLp x) := he
  rw [sitePartial, hD.fderiv, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single i]
  · change torusForce L m g x i = (Pi.single i (1 : ℝ) : TorusField L) i * torusForce L m g x i
    rw [Pi.single_eq_same, one_mul]
  · intro j _ hj
    change (Pi.single i (1 : ℝ) : TorusField L) j * torusForce L m g x j = 0
    rw [Pi.single_eq_of_ne hj, zero_mul]
  · simp

private theorem ou_second_spatial_slice {f : ℝ × TorusField L → ℂ}
    (hf : ContDiff ℝ 2 f) (t : ℝ) (y : TorusField L) (i : TorusSite L) :
    fderiv ℝ (fderiv ℝ f) (t, y) (0, Pi.single i 1) (0, Pi.single i 1) =
      partialAt (partialAt (fun z => f (t, z)) i) i y := by
  let C : TorusField L →L[ℝ] (ℝ × TorusField L) := ContinuousLinearMap.inr ℝ ℝ (TorusField L)
  let a : ℝ × TorusField L := (t, 0)
  let g : ℝ × TorusField L → ℂ := fun z => f (a + z)
  have hc : ContDiff ℝ 2 (fun _ : ℝ × TorusField L => a) := contDiff_const
  have hg : ContDiff ℝ 2 g := hf.comp (hc.add contDiff_id)
  have he : (fun z => f (t, z)) = g ∘ C := by funext z; simp [g, C, a]
  have h := C.iteratedFDeriv_comp_right hg y (i := 2) le_rfl
  have h₂ : (partialAt (partialAt (fun z => f (t, z)) i) i y) =
      fderiv ℝ (fderiv ℝ (fun z => f (t, z))) y (Pi.single i 1) (Pi.single i 1) := by
    let A := ContinuousLinearMap.apply ℝ ℂ (Pi.single i (1 : ℝ) : TorusField L)
    have hF : ContDiff ℝ 2 (fun z : TorusField L => f (t, z)) :=
      hf.comp (contDiff_const.prodMk contDiff_id)
    have hD : ContDiff ℝ 1 (fderiv ℝ (fun z : TorusField L => f (t, z))) :=
      hF.fderiv_right (by decide)
    have hh := A.hasFDerivAt.comp y (hD.differentiable (by decide) y).hasFDerivAt
    change fderiv ℝ (A ∘ fderiv ℝ (fun z => f (t, z))) y _ = _
    rw [hh.fderiv]
    rfl
  rw [h₂]
  let q : Fin 2 → TorusField L := fun _ => Pi.single i 1
  change _ = fderiv ℝ (fderiv ℝ (fun z => f (t, z))) y (q 0) (q 1)
  rw [← iteratedFDeriv_two_apply, he, h]
  change _ = iteratedFDeriv ℝ 2 (fun z => f (a + z)) (C y) (fun _ => (0, Pi.single i 1))
  rw [iteratedFDeriv_comp_add_left]
  have hz : a + C y = (t, y) := by simp [a, C]
  rw [hz]
  rw [iteratedFDeriv_two_apply]

/-- The actual first-order and trace terms in the torus Itô formula
equal the real part of the temporal derivative plus the field generator. -/
public theorem ou_torus_ito_generator (m g : ℝ) {f : ℝ × TorusField L → ℂ}
    (hf : ContDiff ℝ 2 f) (t : ℝ) (x : TorusE L) :
    let F := ouRealTorusObservable f
    let y := WithLp.ofLp x
    fderiv ℝ F (t, x) (ouTorusItoDrift m g x) +
      (1 / 2 : ℝ) * ∑ i : TorusSite L,
        fderiv ℝ (fderiv ℝ F) (t, x)
          (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i))
          (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i)) =
      (deriv (fun s => f (s, y)) t + generator (gibbsEnergy L m g) (fun z => f (t, z)) y).re := by
  intro F y
  let C := ouTorusCoord (L := L)
  have hd : Differentiable ℝ f := hf.differentiable (by decide)
  have hF : HasFDerivAt F (Complex.reCLM.comp ((fderiv ℝ f (t, y)).comp C)) (t, x) :=
    Complex.reCLM.hasFDerivAt.comp (t, x) ((hd (t, y)).hasFDerivAt.comp (t, x) C.hasFDerivAt)
  have hS : HasFDerivAt (fun z => f (t, z))
      ((fderiv ℝ f (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ (TorusField L))) y :=
    (hd (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  have ht : deriv (fun s => f (s, y)) t = fderiv ℝ f (t, y) (1, 0) :=
    by
    have hc : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact ((hd (t, y)).hasFDerivAt.comp_hasDerivAt t hc).deriv
  have hForce : WithLp.ofLp (torusForce L m g x) =
      ∑ i, sitePartial i (gibbsEnergy L m g) y • (Pi.single i (1 : ℝ) : TorusField L) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      exact ou_torus_force_partial m g x j
    · intro i _ h
      rw [Pi.smul_apply, Pi.single_eq_of_ne h.symm, smul_zero]
    · simp
  have hSpatial (v : TorusField L) :
      fderiv ℝ f (t, y) (0, v) = fderiv ℝ (fun z => f (t, z)) y v := by
    rw [hS.fderiv]
    rfl
  have h₁ : fderiv ℝ F (t, x) (ouTorusItoDrift m g x) =
      (deriv (fun s => f (s, y)) t -
        ∑ i, (sitePartial i (gibbsEnergy L m g) y : ℂ) * partialAt (fun z => f (t, z)) i y).re := by
    rw [hF.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ f (t, y) (1, -WithLp.ofLp (torusForce L m g x))).re = _
    rw [show (1, -WithLp.ofLp (torusForce L m g x)) =
      ((1, 0) : ℝ × TorusField L) - (0, WithLp.ofLp (torusForce L m g x)) by simp,
      map_sub, hSpatial, ← ht, hForce, map_sum]
    simp only [map_smul, Complex.real_smul, partialAt]
  have hBasis (i : TorusSite L) :
      C (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i)) =
        √2 • (0, (Pi.single i (1 : ℝ) : TorusField L)) := by
    rw [EuclideanSpace.basisFun_apply]
    apply Prod.ext
    · simp [C, ouTorusCoord, ouTorusItoNoise]
    · funext j
      change √2 * (EuclideanSpace.single i (1 : ℝ)) j = √2 * (Pi.single i (1 : ℝ) : TorusField L) j
      rw [PiLp.single_apply, Pi.single_apply]
  have h₂ (i : TorusSite L) :
      fderiv ℝ (fderiv ℝ F) (t, x)
        (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i))
        (ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i)) =
        2 * (partialAt (partialAt (fun z => f (t, z)) i) i y).re := by
    let q := fun _ : Fin 2 => ouTorusItoNoise (EuclideanSpace.basisFun (TorusSite L) ℝ i)
    change fderiv ℝ (fderiv ℝ F) (t, x) (q 0) (q 1) = _
    rw [← iteratedFDeriv_two_apply]
    change iteratedFDeriv ℝ 2 (Complex.reCLM ∘ (f ∘ C)) (t, x) q = _
    rw [Complex.reCLM.iteratedFDeriv_comp_left (hf.comp C.contDiff).contDiffAt le_rfl,
      C.iteratedFDeriv_comp_right hf _ le_rfl]
    change (iteratedFDeriv ℝ 2 f (t, y) (fun j => C (q j))).re = _
    simp only [q, hBasis]
    rw [(iteratedFDeriv ℝ 2 f (t, y)).map_smul_univ (fun _ => √2) (fun _ => (0, Pi.single i 1)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, iteratedFDeriv_two_apply]
    rw [ou_second_spatial_slice hf t y i]
  rw [h₁, Finset.mul_sum]
  simp_rw [h₂]
  simp only [one_div, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [generator, Complex.add_re, Complex.sub_re, Complex.re_sum, Finset.sum_sub_distrib]
  ring

end Phi44.Proofs
