module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkInsertionJets
public import SigmaModel.Proofs.Exp.WeightFactor.ScalarReadout

/-! # Uniform residual jets on the fixed restricted set (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical Filter
open scoped Matrix Matrix.Norms.Operator Topology

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')} {S : Finset G}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

/-- The scalar residual also has a uniform finite bound and perturbation modulus. -/
structure ResidualChart (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (S : Finset G) (j : ℕ) (K w u Kc : ℝ) (Ag : ℕ → ℝ)
    extends WalkChart X₀ B m S j K w u Kc Ag where
  scalar : ∀ x : S, |fixedScalar X B m S x| ≤ K ∧ |fixedScalar Y B m S x| ≤ K ∧
    |fixedScalar X B m S x-fixedScalar Y B m S x| ≤ K*t

namespace ResidualChart

local notation "P" => ResidualChart X₀ B m S j K w u Kc Ag
local notation "tol" =>
  (ChartPair.t ∘ RegularChart.toChartPair ∘ WalkChart.toRegularChart ∘
    ResidualChart.toWalkChart : P → ℝ)
local notation "E" => (Fin j → ℝ)

theorem scalar_pair (hK : 0 ≤ K) (x : S) :
    UniformJets r tol (fun p (_ : E) => fixedScalar p.X B m S x)
      (fun p _ => fixedScalar p.Y B m S x) :=
  UniformJets.const hK hK (fun p => (p.scalar x).1) (fun p => (p.scalar x).2.1)
    (fun p => (p.scalar x).2.2)

/-- Residual insertion jets combine the spin independent scalar with two matrix differences. -/
theorem residual_pair (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (R : Finset G') (x : S)
    (hX : ∀ p : P, ∀ z : E, p.X.freeIn (p.toWalkChart.state z) R = S)
    (hY : ∀ p : P, ∀ z : E, p.Y.freeIn (p.toWalkChart.state z) R = S) :
    UniformJets r tol
      (fun p z => p.X.resAt (p.toWalkChart.state z) R ⟨x,(hX p z).symm ▸ x.property⟩)
      (fun p z => p.Y.resAt (p.toWalkChart.state z) R ⟨x,(hY p z).symm ▸ x.property⟩) := by
  have hA := WalkChart.total_pair (r := r) (X₀ := X₀) (B := B) (m := m) (S := S)
    (j := j) (Ag := Ag) hK hu hw hwU hw' hKc hj hr false x
  have hH := WalkChart.total_pair (r := r) (X₀ := X₀) (B := B) (m := m) (S := S)
    (j := j) (Ag := Ag) hK hu hw hwU hw' hKc hj hr true x
  have hξ := WalkChart.direct_pair hK (WalkChart.coord_pair (r := r) (X₀ := X₀)
    (B := B) (m := m) (S := S) (j := j) (Ag := Ag) (u := u) (Kc := Kc) hw.le) x
  have hμ := WalkChart.direct_pair hK (WalkChart.mean_pair (r := r) (X₀ := X₀)
    (B := B) (m := m) (S := S) (j := j) (Ag := Ag) hK hu hw hwU hw' hKc hj hr) x
  have H := (scalar_pair (r := r) (X₀ := X₀) (B := B) (m := m) (Ag := Ag) (j := j)
      (w := w) (u := u) (Kc := Kc) hK x).add
    ((hH.sub hA).reindex ResidualChart.toWalkChart)
  have H := H.add ((hξ.sub hμ).reindex ResidualChart.toWalkChart)
  apply H.congr
  · intro p
    filter_upwards [(WalkChart.contraction_germ hK hw.le false p.toWalkChart).1,
      (WalkChart.contraction_germ hK hw.le true p.toWalkChart).1] with z hz hz'
    rw [fixed_resAt p.X (p.toWalkChart.state z) R S (hX p z) x hz hz']
    rw [fixedScalar_eq p.X (p.toWalkChart.state z) R S (hX p z) x]
    rfl
  · intro p
    filter_upwards [(WalkChart.contraction_germ hK hw.le false p.toWalkChart).2,
      (WalkChart.contraction_germ hK hw.le true p.toWalkChart).2] with z hz hz'
    rw [fixed_resAt p.Y (p.toWalkChart.state z) R S (hY p z) x hz hz']
    rw [fixedScalar_eq p.Y (p.toWalkChart.state z) R S (hY p z) x]
    rfl

end ResidualChart
end SigmaModel.WeightFactor
