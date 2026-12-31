module

public import SigmaModel.Proofs.Drift.FoldedJets.PolynomialRealization

/-!
# Parent chart exponent at a finite observation step (L2219–2236).
The deterministic exponent has the same Taylor coefficients as the Step
series, with the displacement sums collected before differentiating.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  [Fintype X] [Fintype Y] {n : ℕ}
  (I : SigmaModel.FormalInput X Y) (φ : Leg X Y → Amb n)

def oldPath (Y : Y) (g : ℝ) : ℝ :=
  ∑ p ∈ polyOrders, g ^ (2 + 2 * p.1 - 2 * p.2) *
    ∑' o, I.siteWeight Y o • ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      I.poly p.1 p.2 r • polyPath I φ o r g

def numeratorPath (Y : Y) (g : ℝ) : ℝ :=
  g ^ 2 * (∑' x, I.siteWeight Y x • pathArea I φ x g) -
    (∑' f, I.bondWeight Y f • (pathCross I φ f g + pathDefect I φ f g)) -
    (∑' h, I.normalWeight Y h • pathNormal I φ h g) -
    oldPath I φ Y g -
    (1 / 2 : ℝ) • (∑' h, I.rowWeight Y h • pathSquares I φ h g) +
    (1 / 2 : ℝ) • (g ^ 2 * ∑' x, I.siteWeight Y x • pathTrace I φ x g) -
    (1 / 2 : ℝ) • (∑' x, I.siteWeight Y x •
      (pathTangent I φ (pathChart I φ) x g - pathTangent I φ (pathMean I φ) x g))

variable (hM : LowExpansionAux.FormalInput.FieldMass I)
  (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)
  {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound I.poly σ K)

include hM he ht ha in
theorem old_path_taylor (Y : Y) :
    TaylorRealization φ 7 (oldPath I φ Y)
      (∑ p ∈ polyOrders, formalG ^ (2+2*p.1-2*p.2) * formalSum (fun o =>
        I.siteWeight Y o • formalSum fun r : Fin p.2 → Site 0 0 × Site 0 0 =>
          I.poly p.1 p.2 r • I.polyAt o r)) := by
  have hsite (p : ℕ × ℕ) (hp : p ∈ polyOrders) :=
    TaylorRealization.kernel_tsum (I.siteWeight Y) (Set.toFinite _) _ _
      (fun o => old_family_taylor I φ hM he ht o p hp ha)
  have h := TaylorRealization.sum polyOrders _ _ (fun p hp =>
    ((TaylorRealization.parameter (r := 7) (φ := φ)).pow (2+2*p.1-2*p.2)).mul (hsite p hp))
  convert h using 1
  · funext t
    simp only [oldPath, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]

include hM he ht ha in
theorem numerator_taylor (Y : Y) :
    TaylorRealization φ 7 (numeratorPath I φ Y) (I.exponentAt Y) := by
  let hS := finite_stencils I
  have harea := ((TaylorRealization.parameter (r := 7) (φ := φ)).pow 2).mul
    (TaylorRealization.kernel_tsum (I.siteWeight Y) (Set.toFinite _) _ _
      (area_taylor I φ hS hM he ht))
  have hcross := TaylorRealization.kernel_tsum (I.bondWeight Y) (Set.toFinite _) _ _
    (fun f => (cross_taylor I φ hS hM he ht f).add (defect_taylor I φ hS he ht f))
  have hnormal := TaylorRealization.kernel_tsum (I.normalWeight Y) (Set.toFinite _) _ _
    (normal_taylor I φ hS he ht)
  have hsq := TaylorRealization.kernel_tsum (I.rowWeight Y) (Set.toFinite _) _ _
    (squares_taylor I φ hS hM he ht)
  have htrace := ((TaylorRealization.parameter (r := 7) (φ := φ)).pow 2).mul
    (TaylorRealization.kernel_tsum (I.siteWeight Y) (Set.toFinite _) _ _
      (trace_taylor I φ hS he ht))
  have htang := TaylorRealization.kernel_tsum (I.siteWeight Y) (Set.toFinite _) _ _
    (fun x => (tangent_taylor I φ hS he ht _ _ (pathChart_taylor I φ hS he ht) x).sub
      (tangent_taylor I φ hS he ht _ _ (pathMean_taylor I φ hS he ht) x))
  exact ((((((harea.sub hcross).sub hnormal).sub (old_path_taylor I φ hM he ht ha Y)).sub
    (hsq.smul (1/2))).add (htrace.smul (1/2))).sub (htang.smul (1/2)))

end

end SigmaModel.DriftFoldedJets
