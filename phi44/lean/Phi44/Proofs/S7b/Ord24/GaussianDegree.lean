module

public import Phi44.Proofs.S7b.Ord5.GaussianPolynomial
public import Phi44.Proofs.S7b.Ord5.Polynomials
public import Phi44.Defs.S7.Reference
import Phi44.Proofs.S7b.Adm.Calculus

/-!
# Gaussian degree cancellation with block observations

The degree rule in paper line 1465 follows by applying the connected
pair bound to the Taylor monomials and the linear observations.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix

namespace Phi44.Proofs.Ord24

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- Taylor monomials with a total degree below the connected-pair
threshold have zero joint cumulant with the block observations. -/
public theorem gaussianTaylorZero (hgauss : GaussianCumulants.Stmt)
    (hLS : LeonovShiryaev.Stmt) (hlin : JointCumulant.multilinear.Stmt)
    (m : TorusField (b * N)) (S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ)
    (hS : S.PosSemidef)
    (hMom : ∀ a : ℝ, Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖))
      ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp))
    {l k : ℕ} (hk : 1 ≤ k) (d : Fin l → ℕ) (hd : (∑ i, d i) + k < 2 * (l + k - 1))
    (F : Fin l → TorusField (b * N) → ℝ) (ys : Fin k → TorusSite N) :
    jointCumulant ((multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp)
      (Fin.append (fun j => ordFiveTaylorTerm (F j) (d j))
        (fun i z => (blockAvg b N *ᵥ z) (ys i))) = 0 := by
  let X := TorusSite (b * N)
  let d' : Fin (l + k) → ℕ := Fin.append d 1
  let I (j : Fin (l + k)) := Fin (d' j) → X
  have hleft (j : Fin l) : d' (Fin.castAdd k j) = d j := Fin.append_left _ _ _
  have hright (j : Fin k) : d' (Fin.natAdd l j) = 1 := Fin.append_right _ _ _
  let coeff (j : Fin (l + k)) : I j → ℝ :=
    Fin.addCases (motive := fun j => I j → ℝ)
      (fun i xs => (↑(d i).factorial : ℝ)⁻¹ *
        derivEntry (d i) (F i) 0 (xs ∘ Fin.cast (hleft i).symm))
      (fun i xs => blockAvg b N (ys i) (xs (Fin.cast (hright i).symm 0))) j
  have hd' : ∑ i, d' i < 2 * (l + k - 1) := by
    simpa [d', Fin.sum_univ_add] using hd
  have he (z : TorusField (b * N)) (j : Fin (l + k)) :
      (Fin.append (fun i => ordFiveTaylorTerm (F i) (d i))
        (fun i z => (blockAvg b N *ᵥ z) (ys i))) j z =
        ∑ xs : I j, coeff j xs * ∏ i, z (xs i) := by
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, ordFiveTaylorTerm, adm_tensor_expand, mul_sum]
      let e : I (Fin.castAdd k j) ≃ (Fin (d j) → X) :=
        Equiv.arrowCongr (Fin.castOrderIso (hleft j)).toEquiv (Equiv.refl X)
      rw [← e.sum_comp]
      refine sum_congr rfl fun xs _ => ?_
      simp only [coeff, Fin.addCases_left]
      have hprod : ∏ i, z (e xs i) = ∏ i, z (xs i) := by
        let c := (Fin.castOrderIso (hleft j)).toEquiv
        have h := c.prod_comp (fun i => z (e xs i))
        change (∏ i, z (xs (c.symm (c i)))) = (∏ i, z (e xs i)) at h
        simpa only [Equiv.symm_apply_apply] using h.symm
      change (↑(d j).factorial : ℝ)⁻¹ * ((∏ i, z (e xs i)) * derivEntry (d j) (F j) 0 (e xs)) = _
      rw [hprod]
      change _ = (↑(d j).factorial : ℝ)⁻¹ * derivEntry (d j) (F j) 0 (e xs) * _
      ring
    | right j =>
      rw [Fin.append_right]
      let d₁ := Fin.cast (hright j).symm 0
      have ht : Subsingleton (Fin (d' (Fin.natAdd l j))) := by rw [hright]; infer_instance
      let e : I (Fin.natAdd l j) ≃ X :=
        ⟨fun f => f d₁, fun x _ => x,
          fun f => funext fun i => congrArg f (Subsingleton.elim _ _), fun _ => rfl⟩
      change ∑ x, blockAvg b N (ys j) x * z x = _
      rw [← e.sum_comp]
      refine sum_congr rfl fun xs _ => ?_
      simp only [coeff, Fin.addCases_right]
      rw [prod_eq_single d₁ (fun i _ h => (h (Subsingleton.elim _ _)).elim) (by simp)]
      rfl
  have hf : (Fin.append (fun i => ordFiveTaylorTerm (F i) (d i))
      (fun i z => (blockAvg b N *ᵥ z) (ys i))) = fun j z => ∑ xs : I j, coeff j xs * ∏ i, z (xs i) :=
    funext fun j => funext fun z => he z j
  rw [hf]
  exact ordFive_gaussian_polynomial_zero hgauss hLS hlin m S hS hMom (by omega) d' hd' I
    (fun _ xs => xs) coeff

end Phi44.Proofs.Ord24
