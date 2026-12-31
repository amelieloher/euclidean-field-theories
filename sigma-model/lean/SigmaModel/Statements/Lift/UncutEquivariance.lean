module

public import SigmaModel.Statements.Lift.Chart

/-! p.lift.one/construct (L4003–L4014), used by e.pin.bracket at L4528. -/

@[expose] public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel

/-- p.lift.one/construct, L4003–L4014. Common rotations have zero joint score by invariance,
and the compensated prediction has row sum one. The common linear inverse then has zero
row sums in the correction. The chart and `LiftInverseFrame` give rotation equivariance
on the open parent hemispheres. -/
def LiftUncutEquivariance.Stmt : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
      (Bpoly : ℝ) (d : ℕ → ℕ) (Cjet : ℕ → ℝ) (J : ℕ),
    ∃ b₀ : ℝ, Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J →
    D.IsLocal φ A F σpoly Bpoly d Cjet →
    (∀ V, (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef) →
    ∀ (q : Config ((liftAux L D.strength).Grp 0) n)
      (V : Config ((liftAux L D.strength).Grp 1) n),
      (∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n)) →
      (∀ a : Bg.RotPlane n → ℝ, D.uncut q V *ᵥ (fun Y => a Y.2) = fun x => a x.2) ∧
      ∀ (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel ((liftAux L D.strength).Grp 1) n → ℝ),
        D.uncut (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B =
          liftConj r (D.uncut q V *ᵥ B)

end SigmaModel
