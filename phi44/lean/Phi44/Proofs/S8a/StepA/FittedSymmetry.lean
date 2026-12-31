module

public import Phi44.Defs.S8a.Coords
import Phi44.Proofs.S8a.StepA.LaplacianActions
import Phi44.Proofs.S8a.StepA.OutputSymmetry
import Phi44.Proofs.S7.Entry.Gaussian
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Lattice symmetry of the fitted Hessian remainder

The input Hessian transforms under a simultaneous site relabeling.
Its Gaussian average has the corresponding matrix symmetry, as
required for the second-moment bound on paper line 2060.
-/

open Matrix MeasureTheory

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν t r : ℝ} {H : TorusField N → ℝ}

private theorem stepA_quadSubmatrix (σ : TorusSite N ≃ TorusSite N)
    (A : Matrix (TorusSite N) (TorusSite N) ℝ) (hA : A.submatrix σ σ = A) (φ : TorusField N) :
    (fun x => φ (σ x)) ⬝ᵥ A *ᵥ (fun x => φ (σ x)) = φ ⬝ᵥ A *ᵥ φ := by
  have he (x y : TorusSite N) : A (σ x) (σ y) = A x y :=
    congrArg (fun M : Matrix (TorusSite N) (TorusSite N) ℝ => M x y) hA
  simp only [dotProduct, mulVec]
  calc
    _ = ∑ x, φ (σ x) * ∑ y, A (σ x) (σ y) * φ (σ y) := by
      refine Finset.sum_congr rfl fun x _ => congrArg (φ (σ x) * ·) ?_
      exact Finset.sum_congr rfl fun y _ => congrArg (· * φ (σ y)) (he x y).symm
    _ = _ := ((Finset.sum_congr rfl fun x _ => congrArg (φ (σ x) * ·)
      (σ.sum_comp fun y => A (σ x) y * φ y))).trans (σ.sum_comp (fun z => φ z * ∑ y, A z y * φ y))

private theorem stepA_refLaw_integral_comp (σ : TorusSite N ≃ TorusSite N)
    (hC : (refCov b m N ν t).PosDef)
    (hA : ((refCov b m N ν t)⁻¹).submatrix σ σ = (refCov b m N ν t)⁻¹)
    (F : TorusField N → ℝ) :
    ∫ φ, F (fun x => φ (σ x)) ∂refLaw b m N ν t = ∫ φ, F φ ∂refLaw b m N ν t := by
  let A := (refCov b m N ν t)⁻¹
  obtain ⟨c, hc, hμ⟩ := Phi44.Proofs.Entry.gaussian_density hC
  let ρ (φ : TorusField N) := c * Real.exp (-(φ ⬝ᵥ A *ᵥ φ) / 2)
  have heq : refLaw b m N ν t = volume.withDensity (fun φ => ENNReal.ofReal (ρ φ)) := hμ
  have hρ : Measurable (fun φ => ENNReal.ofReal (ρ φ)) := by
    simp only [ρ, dotProduct, mulVec]
    fun_prop
  have htop : ∀ᵐ φ ∂(volume : Measure (TorusField N)), ENNReal.ofReal (ρ φ) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [heq, integral_withDensity_eq_integral_toReal_smul hρ htop,
    integral_withDensity_eq_integral_toReal_smul hρ htop]
  have hρ₀ (φ) : 0 ≤ ρ φ := mul_nonneg hc.le (Real.exp_nonneg _)
  simp_rw [ENNReal.toReal_ofReal (hρ₀ _), smul_eq_mul]
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite N => ℝ) σ.symm
  have he (φ : TorusField N) : e φ = fun x => φ (σ x) := by
    funext x
    obtain ⟨y, rfl⟩ := σ.symm.surjective x
    simp only [e, MeasurableEquiv.piCongrLeft_apply_apply, Equiv.apply_symm_apply]
  have hp := volume_measurePreserving_piCongrLeft (fun _ : TorusSite N => ℝ) σ.symm
  calc
    _ = ∫ φ, ρ (e φ) * F (e φ) := by
      simp only [he, ρ, stepA_quadSubmatrix σ A hA]
    _ = _ := hp.integral_comp' (fun φ => ρ φ * F φ)

private theorem stepA_hessian_relabel (σ : TorusSite N ≃ TorusSite N)
    (hH : ContDiff ℝ 2 H) (hσ : ∀ φ, H (fun x => φ (σ x)) = H φ)
    (φ : TorusField N) (x y : TorusSite N) :
    hessian H φ (σ x) (σ y) = hessian H (fun x => φ (σ x)) x y := by
  let L : TorusField N →L[ℝ] TorusField N := ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (σ x)
  have he : H ∘ L = H := funext hσ
  have hL (z : TorusSite N) : L (Pi.single (σ z) 1) = Pi.single z 1 := by
    funext i
    change (Pi.single (σ z) 1 : TorusField N) (σ i) = (Pi.single z 1 : TorusField N) i
    simp only [Pi.single_apply, σ.injective.eq_iff]
  have h := L.iteratedFDeriv_comp_right hH φ (i := 2) le_rfl
  rw [he] at h
  have hv := congrArg (fun M : TorusField N [×2]→L[ℝ] ℝ => M (fun j => Pi.single (![σ x, σ y] j) 1)) h
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hv
  have hf : (fun j : Fin 2 => L (Pi.single (![σ x, σ y] j) 1)) =
      fun j => Pi.single (![x, y] j) 1 := by
    funext j
    fin_cases j <;> exact hL _
  rw [hf] at hv
  exact hv

private theorem stepA_coordF2_relabel (σ : TorusSite N ≃ TorusSite N)
    (hC : (refCov b m N ν t).PosDef)
    (hA : ∀ u, ((refCov b m N ν u)⁻¹).submatrix σ σ = (refCov b m N ν u)⁻¹)
    (hH : ContDiff ℝ 2 H) (hσ : ∀ φ, H (fun x => φ (σ x)) = H φ)
    (x y : TorusSite N) :
    coordF2 b m N t H ν r (σ x) (σ y) = coordF2 b m N t H ν r x y := by
  have he (u) : (refCov b m N ν u)⁻¹ (σ x) (σ y) = (refCov b m N ν u)⁻¹ x y :=
    congrArg (fun M : Matrix (TorusSite N) (TorusSite N) ℝ => M x y) (hA u)
  have hd : refInvDerivT b m N ν t (σ x) (σ y) = refInvDerivT b m N ν t x y := by
    apply Filter.EventuallyEq.deriv_eq
    exact Filter.Eventually.of_forall he
  simp only [coordF2, coordB, refAvgHessian, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, he, hd]
  rw [show (fun φ => hessian H φ (σ x) (σ y)) = fun φ => hessian H (fun j => φ (σ j)) x y from
    funext fun φ => stepA_hessian_relabel σ hH hσ φ x y]
  rw [stepA_refLaw_integral_comp σ hC (hA t) (fun φ => hessian H φ x y)]

/-- The fitted Hessian remainder is translation invariant and has the
axis and reflection symmetries of the energy. -/
public theorem stepA_coordF2_lattice (hC : (refCov b m N ν t).PosDef) (hH : ContDiff ℝ 2 H)
    (hL : IsLatticeSymmetric H) :
    MatrixTranslationInvariant (coordF2 b m N t H ν r) ∧ MatrixLatticeSymmetric (coordF2 b m N t H ν r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact stepA_coordF2_relabel (Equiv.addRight a) hC (fun u => (stepA_precision_lattice b m ν u).1 a) hH (hL.1 a)
  · intro σ
    exact stepA_coordF2_relabel (stepA_axisEquiv σ) hC (fun u => (stepA_precision_lattice b m ν u).2.1 σ) hH (hL.2.1 σ)
  · intro i
    exact stepA_coordF2_relabel (stepA_reflectEquiv i) hC (fun u => (stepA_precision_lattice b m ν u).2.2 i) hH (hL.2.2 i)

end Phi44.Proofs
