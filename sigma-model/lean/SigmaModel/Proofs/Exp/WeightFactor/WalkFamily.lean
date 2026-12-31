module

public import SigmaModel.Proofs.Exp.WeightFactor.ResidualJets

/-! # Fixed regular-chart readouts for finite walk families (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical
open scoped Matrix

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')} {P₀ : Finset G'}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

namespace RegularChart

local notation "C" => RegularChart X₀ B m j K w u Kc Ag
local notation "E" => (Fin j → ℝ)

/-- Ordinary insertion read on the common finite free set. -/
@[expose] noncomputable def matRow (c : C) (R : Finset G')
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : E) (k : Fin 3) : ℝ :=
  let s := c.state z
  let i : c.X.freeIn s R := ⟨x,(c.geometry.freeIn _ R).symm ▸ x.property⟩
  if k = 2 then ∑' l, c.X.matAt s R (l+2) i else c.X.matAt s R k i

@[expose] noncomputable def matRow' (c : C) (R : Finset G')
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : E) (k : Fin 3) : ℝ :=
  let s := c.state z
  let i : c.Y.freeIn s R := ⟨x,(c.toChartPair.geometry'.freeIn _ R).symm ▸ x.property⟩
  if k = 2 then ∑' l, c.Y.matAt s R (l+2) i else c.Y.matAt s R k i

@[expose] noncomputable def resRow (c : C) (R : Finset G')
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : E) : ℝ :=
  c.X.resAt (c.state z) R ⟨x,(c.geometry.freeIn _ R).symm ▸ x.property⟩

@[expose] noncomputable def resRow' (c : C) (R : Finset G')
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : E) : ℝ :=
  c.Y.resAt (c.state z) R ⟨x,(c.toChartPair.geometry'.freeIn _ R).symm ▸ x.property⟩

end RegularChart

/-- A single regional chart has one residual comparison chart per retained block subset. -/
structure WalkFamily (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (P₀ : Finset G') (j : ℕ) (K w u Kc : ℝ) (Ag : ℕ → ℝ) where
  chart : RegularChart X₀ B m j K w u Kc Ag
  branch : ∀ R : P₀.powerset, ResidualChart X₀ B m (X₀.free B m ∩ X₀.sites R) j K w u Kc Ag
  agreement : ∀ R, (branch R).toWalkChart.toRegularChart = chart

namespace WalkFamily

local notation "P" => WalkFamily X₀ B m P₀ j K w u Kc Ag
local notation "E" => (Fin j → ℝ)

/-- Reindexing a finite sum along equality of its finset. -/
theorem sum_transport {α : Type*} (S S' : Finset α) (h : S = S') (f : S → ℝ) :
    (∑ x : S, f x) = ∑ x : S', f ⟨x,h.symm ▸ x.property⟩ := by
  subst S'
  rfl

@[expose] noncomputable def matRow (p : P) (R : P₀.powerset)
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : E) (k : Fin 3) : ℝ :=
  p.chart.matRow R x z k

@[expose] noncomputable def matRow' (p : P) (R : P₀.powerset)
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : E) (k : Fin 3) : ℝ :=
  p.chart.matRow' R x z k

@[expose] noncomputable def resRow (p : P) (R : P₀.powerset)
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : E) : ℝ :=
  p.chart.resRow R x z

@[expose] noncomputable def resRow' (p : P) (R : P₀.powerset)
    (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (z : E) : ℝ :=
  p.chart.resRow' R x z

end WalkFamily
end SigmaModel.WeightFactor
