module

public import SigmaModel.Defs.Step.FormalStep

/-!
# Ordinary-grid setup for the regular observations

d.intro.obs, t.step and t.stiff (L327–364, L2141–2172, L2635–2678).
The setup collects the free tower, the stopped run and its comparison with the scale grid.
-/

@[expose] public section

namespace SigmaModel

/-- Regular observation data for Sections 8–19, including the margin convention of L5149–5150.
A rectangle uses the prefix at its admitted length. The conditional laws and their integrability
come from those prefixes and the observation kernels, independently of the choice of rectangle. -/
structure RegularSetup {n : ℕ} (φ : ℝ → ℝ) (K : StepRules) (s : StepScales n)
    (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst A : ℝ) (σ : ℕ → ℕ → ℝ) (β M₀ : ℝ)
    (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n) (κ : ℕ → Lattice → ℝ)
    (C : ℕ → Lattice → Lattice → ℝ) (O : ℕ → StepOps Lattice Lattice)
    (ε : ℕ → EdgeCoef) : Prop where
  grid : K.grid = (fun _ => ordinaryGrid φ s.L)
  symm : K.sym = Finset.univ
  valid : ∃ _ : NeZero s.L, K.geom.IsValid φ s.L A
  c₀_eq : K.geom.c₀ = cg
  c₀_le : K.geom.c₀ ≤ 1
  coeff : ∀ i, CoefBound (K.poly i) σ A
  p_large : 1000 ≤ s.P
  h_large : 2 ≤ s.H
  top : s.N = gridTop n s.L s.H β
  beta_ge : s.H ≤ β
  base : κ 0 = laplaceForm
  strength_zero : b 0 = β
  poly_zero : K.poly 0 = 0
  vol_zero : (Y 0).vol = 0
  «prefix» : ∀ i ≤ s.N, K.HasPrefix s A β b Y i
  lawful : ∀ i < s.N, (K.grid i).side = s.L ∧ (K.grid i).IsLawful
  tower : IsFreeTower K.grid κ C
  form : ∀ i, IsForm F (κ i)
  root : ∀ i, EdgeCoef.IsRoot (fun z μ ν => K.geom.edge i (toPlane z) μ ν)
    (κ i) K.geom.c₀ F.rate A
  step : ∀ i, (O i).IsRegularStep (K.grid i) Ag F cg cs Cst (κ i) (C i) (ε i) (ε (i + 1))
  strength : ∀ i ≤ s.N, s.InRange i (b i) ∧ IsRemaining n β ((s.L : ℝ) ^ i) (B i) ∧
    |b i - B i| ≤ M₀

end SigmaModel
