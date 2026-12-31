module

public import SigmaModel.Proofs.Step.LowExpansion.TangentTaylor
public import SigmaModel.Proofs.Step.LowExpansion.PolynomialTaylor

/-! The Taylor numerator at one origin, with finite displacement restriction
(L1914–L1922, L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {n : ℕ}

/-- Origin weights have finite support, and the retained old-polynomial templates are finite. -/
structure OriginStencils (I : SigmaModel.FormalInput X X') : Prop where
  sites : FiniteKernelRows I.siteWeight
  rows : FiniteKernelRows I.rowWeight
  bonds : FiniteKernelRows I.bondWeight
  normals : FiniteKernelRows I.normalWeight
  templates : ∀ p ∈ polyOrders,
    {r : Fin p.2 → Site 0 0 × Site 0 0 | I.poly p.1 p.2 r ≠ 0}.Finite

namespace FormalInput

variable (I : SigmaModel.FormalInput X X') (φ : Leg X X' → Amb n)

noncomputable def pathOld (Y : X') (t : ℝ) : ℝ :=
  ∑ p ∈ polyOrders, t ^ (2 + 2*p.1 - 2*p.2) *
    ∑' o, I.siteWeight Y o • ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      I.poly p.1 p.2 r • pathPoly I φ o r t

/-- This numerator is analytic near alignment; the two inverse powers of the
noise scale have been removed. Its polynomial is exactly the formal exponent. -/
noncomputable def pathNumerator (Y : X') (t : ℝ) : ℝ :=
  t ^ 2 * (∑' x, I.siteWeight Y x • pathArea I φ x t) -
    (∑' f, I.bondWeight Y f • (pathCross I φ f t + pathDefect I φ f t)) -
    (∑' h, I.normalWeight Y h • pathNormal I φ h t) -
    pathOld I φ Y t -
    (1 / 2 : ℝ) • (∑' h, I.rowWeight Y h • pathSquares I φ h t) +
    (1 / 2 : ℝ) • (t ^ 2 * ∑' x, I.siteWeight Y x • pathTrace I φ x t) -
    (1 / 2 : ℝ) • (∑' x, I.siteWeight Y x •
      (pathTangent I φ (pathChart I φ) x t - pathTangent I φ (pathMean I φ) x t))

variable (hS : FiniteFieldStencils I) (hM : FieldMass I)
  (hO : OriginStencils I)
  (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)

include hS hM hO he ht in
theorem old_taylor (Y : X') :
    TaylorRealization φ 7 (pathOld I φ Y)
      (∑ p ∈ polyOrders, formalG ^ (2+2*p.1-2*p.2) * formalSum (fun o =>
        I.siteWeight Y o • formalSum fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
          I.poly p.1 p.2 r • I.polyAt o r)) := by
  have hterm (p : ℕ × ℕ) (hp : p ∈ polyOrders) (o : X) :=
    TaylorRealization.kernel_tsum (I.poly p.1 p.2) (hO.templates p hp) _ _
      (fun r => poly_taylor I φ hS hM he ht o r)
  have hsite (p : ℕ × ℕ) (hp : p ∈ polyOrders) :=
    TaylorRealization.kernel_tsum (I.siteWeight Y) (hO.sites Y) _ _ (hterm p hp)
  have h := TaylorRealization.sum polyOrders _ _ (fun p hp =>
    ((TaylorRealization.parameter (r := 7) (φ := φ)).pow (2+2*p.1-2*p.2)).mul (hsite p hp))
  convert h using 1
  funext t
  simp only [pathOld, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]

include hS hM hO he ht in
theorem numerator_taylor (Y : X') :
    TaylorRealization φ 7 (pathNumerator I φ Y) (I.exponentAt Y) := by
  have harea := ((TaylorRealization.parameter (r := 7) (φ := φ)).pow 2).mul
    (TaylorRealization.kernel_tsum (I.siteWeight Y) (hO.sites Y) _ _
      (area_taylor I φ hS hM he ht))
  have hcross := TaylorRealization.kernel_tsum (I.bondWeight Y) (hO.bonds Y) _ _
    (fun f => (cross_taylor I φ hS hM he ht f).add (defect_taylor I φ hS he ht f))
  have hnormal := TaylorRealization.kernel_tsum (I.normalWeight Y) (hO.normals Y) _ _
    (normal_taylor I φ hS he ht)
  have hsq := TaylorRealization.kernel_tsum (I.rowWeight Y) (hO.rows Y) _ _
    (squares_taylor I φ hS hM he ht)
  have htrace := ((TaylorRealization.parameter (r := 7) (φ := φ)).pow 2).mul
    (TaylorRealization.kernel_tsum (I.siteWeight Y) (hO.sites Y) _ _
      (trace_taylor I φ hS he ht))
  have htang := TaylorRealization.kernel_tsum (I.siteWeight Y) (hO.sites Y) _ _
    (fun x => (tangent_taylor I φ hS he ht _ _ (pathChart_taylor I φ hS he ht) x).sub
      (tangent_taylor I φ hS he ht _ _ (pathMean_taylor I φ hS he ht) x))
  exact ((((((harea.sub hcross).sub hnormal).sub (old_taylor I φ hS hM hO he ht Y)).sub
    (hsq.smul (1/2))).add (htrace.smul (1/2))).sub (htang.smul (1/2)))

end FormalInput

end SigmaModel.LowExpansionAux
