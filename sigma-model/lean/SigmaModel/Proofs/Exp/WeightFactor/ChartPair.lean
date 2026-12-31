module

public import SigmaModel.Proofs.Exp.WeightFactor.RegionalEnergy
public import SigmaModel.Proofs.Exp.WeightFactor.KernelBudget
public import SigmaModel.Proofs.Exp.WeightFactor.RotationBounds

/-! # A family of common physical-spin charts with fixed geometry (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Data varying before a fixed finite energy readout. The scalar type is erased because all
data-dependent energy terms are real. -/
structure ChartPair (X₀ : StepOn ℝ n G G') (j : ℕ) (K w : ℝ) where
  X : StepOn ℝ n G G'
  Y : StepOn ℝ n G G'
  t : ℝ
  nonneg : 0 ≤ t
  geometry : RegionalAgreement X X₀
  common : Common X Y
  kernels : KernelComparison X Y K t
  c₀Bound : 0 ≤ X.S.c₀ ∧ X.S.c₀ ≤ 1
  dBound : 0 ≤ X.S.dStar ∧ X.S.dStar ≤ 1
  uBound : 0 ≤ X.u ∧ X.u ≤ 1
  u'Bound : 0 ≤ X.u' ∧ X.u' ≤ 1
  strengthBound : |X.b| ≤ K
  strengthPos : 1 ≤ X.b
  choice : G' → Option Lattice
  V : Config G' n
  q : Config G n
  A : Fin j → G' → Skew n
  unit : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ w*‖v‖

namespace ChartPair

variable {X₀ : StepOn ℝ n G G'} {j : ℕ} {K w : ℝ}
    (p : ChartPair X₀ j K w)

theorem geometry' : RegionalAgreement p.Y X₀ := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [p.common.same]; exact p.geometry.grid
  · rw [p.common.same]; exact p.geometry.fine
  · rw [p.common.same]; exact p.geometry.coarse
  · rw [p.common.same]; exact p.geometry.scale

@[expose] noncomputable def output (z : Fin j → ℝ) : Config G' n := rotateSpins p.A z p.V

@[expose] noncomputable def state (B : Finset G') (m : Finset (Mark G G')) (z : Fin j → ℝ) :
    StepState n G G' := ⟨B,m,p.output z,p.q⟩

theorem rotate_jet (r : ℕ) (hw : 0 ≤ w) (y : G') :
    LiftFlatScore.JetAt r (fun z => (p.output z y : Amb n)) 0 ((max 1 ((j:ℝ)*w))^r) :=
  rotation_jet p.A p.V y hw (fun i => p.unit i y)

theorem chosen_eq (A : G' → Option Lattice) :
    p.X.chosen A p.q = p.Y.chosen A p.q := by
  rw [p.common.same]
  rfl

@[expose] noncomputable def energy (B : Finset G') (A : G' → Option Lattice)
    (clip : Bool) (z : Fin j → ℝ) :=
  regionalEnergy p.X B (X₀.edges B) (X₀.T'.bondsIn B) (X₀.T'.plaquettesIn B)
    clip p.q (p.output z) (p.X.chosen A p.q)

@[expose] noncomputable def energy' (B : Finset G') (A : G' → Option Lattice)
    (clip : Bool) (z : Fin j → ℝ) :=
  regionalEnergy p.Y B (X₀.edges B) (X₀.T'.bondsIn B) (X₀.T'.plaquettesIn B)
    clip p.q (p.output z) (p.Y.chosen A p.q)

end ChartPair
end SigmaModel.WeightFactor
