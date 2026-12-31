module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkFamily

/-! # Fixed-index row jets on restricted walk charts (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')} {P₀ : Finset G'}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

namespace RegularChart

/-! The rows of a regular chart, with the membership proof of the index left free: the kernel then
never compares two different proofs, which it does by evaluating the free set. -/

theorem matRow_eq_of_mem (c : RegularChart X₀ B m j K w u Kc Ag) (R : Finset G')
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : Fin j → ℝ) (k : Fin 3)
    (h : (x : G) ∈ c.X.freeIn (c.state z) R) :
    c.matRow R x z k =
      (if k = 2 then ∑' l, c.X.matAt (c.state z) R (l+2) ⟨x,h⟩
        else c.X.matAt (c.state z) R k ⟨x,h⟩) := by
  delta RegularChart.matRow
  exact rfl

theorem matRow'_eq_of_mem (c : RegularChart X₀ B m j K w u Kc Ag) (R : Finset G')
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : Fin j → ℝ) (k : Fin 3)
    (h : (x : G) ∈ c.Y.freeIn (c.state z) R) :
    c.matRow' R x z k =
      (if k = 2 then ∑' l, c.Y.matAt (c.state z) R (l+2) ⟨x,h⟩
        else c.Y.matAt (c.state z) R k ⟨x,h⟩) := by
  delta RegularChart.matRow'
  exact rfl

theorem resRow_eq_of_mem (c : RegularChart X₀ B m j K w u Kc Ag) (R : Finset G')
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : Fin j → ℝ)
    (h : (x : G) ∈ c.X.freeIn (c.state z) R) :
    c.resRow R x z =
      c.X.resAt (c.state z) R ⟨x,h⟩ := by
  delta RegularChart.resRow
  exact rfl

theorem resRow'_eq_of_mem (c : RegularChart X₀ B m j K w u Kc Ag) (R : Finset G')
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : Fin j → ℝ)
    (h : (x : G) ∈ c.Y.freeIn (c.state z) R) :
    c.resRow' R x z =
      c.Y.resAt (c.state z) R ⟨x,h⟩ := by
  delta RegularChart.resRow'
  exact rfl

end RegularChart

namespace WalkFamily

local notation "Fam" => WalkFamily X₀ B m P₀ j K w u Kc Ag
local notation "C" => RegularChart X₀ B m j K w u Kc Ag
local notation "d" => (ChartPair.t ∘ RegularChart.toChartPair : C → ℝ)
local notation "tol" => (d ∘ WalkFamily.chart : Fam → ℝ)
local notation "E" => (Fin j → ℝ)

theorem mat_branch (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (R : Finset G') (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (k : Fin 3) :
    let Q := WalkChart X₀ B m (X₀.free B m ∩ X₀.sites R) j K w u Kc Ag
    UniformJets r (d ∘ (WalkChart.toRegularChart : Q → C))
      (fun p z => p.toRegularChart.matRow R x z k)
      (fun p z => p.toRegularChart.matRow' R x z k) := by
  intro Q
  have hX (p : Q) (z : E) : p.X.freeIn (p.state z) R = X₀.free B m ∩ X₀.sites R :=
    p.geometry.freeIn _ _
  have hY (p : Q) (z : E) : p.Y.freeIn (p.state z) R = X₀.free B m ∩ X₀.sites R :=
    p.toRegularChart.toChartPair.geometry'.freeIn _ _
  refine Eq.mp (congrArg₂ (UniformJets r _) (funext₂ ?_).symm (funext₂ ?_).symm)
    (WalkChart.mat_pair hK hu hw hwU hw' hKc hj hr R x k hX hY)
  · intro p z
    exact RegularChart.matRow_eq_of_mem _ R x z k _
  · intro p z
    exact RegularChart.matRow'_eq_of_mem _ R x z k _

theorem res_branch (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (R : Finset G') (x : (X₀.free B m ∩ X₀.sites R : Finset G)) :
    let Q := ResidualChart X₀ B m (X₀.free B m ∩ X₀.sites R) j K w u Kc Ag
    UniformJets r (d ∘ (WalkChart.toRegularChart ∘ ResidualChart.toWalkChart : Q → C))
      (fun p z => p.toWalkChart.toRegularChart.resRow R x z)
      (fun p z => p.toWalkChart.toRegularChart.resRow' R x z) := by
  intro Q
  have hX (p : Q) (z : E) : p.X.freeIn (p.toWalkChart.state z) R =
      X₀.free B m ∩ X₀.sites R := p.geometry.freeIn _ _
  have hY (p : Q) (z : E) : p.Y.freeIn (p.toWalkChart.state z) R =
      X₀.free B m ∩ X₀.sites R := p.toWalkChart.toRegularChart.toChartPair.geometry'.freeIn _ _
  refine Eq.mp (congrArg₂ (UniformJets r _) (funext₂ ?_).symm (funext₂ ?_).symm)
    (ResidualChart.residual_pair hK hu hw hwU hw' hKc hj hr R x hX hY)
  · intro p z
    exact RegularChart.resRow_eq_of_mem _ R x z _
  · intro p z
    exact RegularChart.resRow'_eq_of_mem _ R x z _

end WalkFamily
end SigmaModel.WeightFactor
