module

public import SigmaModel.Proofs.Exp.WeightFactor.WalkBranchJets
public import SigmaModel.Proofs.Exp.WeightFactor.JetPullback

/-! # Uniform jets transported from restricted walk charts (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open Classical

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')} {P₀ : Finset G'}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

namespace WalkFamily

local notation "Fam" => WalkFamily X₀ B m P₀ j K w u Kc Ag
local notation "C" => RegularChart X₀ B m j K w u Kc Ag
local notation "d" => (ChartPair.t ∘ RegularChart.toChartPair : C → ℝ)
local notation "tol" => (d ∘ WalkFamily.chart : Fam → ℝ)
local notation "E" => (Fin j → ℝ)

theorem matRow_pair (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (R : P₀.powerset) (x : (X₀.free B m ∩ X₀.sites R : Finset G)) (k : Fin 3) :
    UniformJets r tol (fun p z => p.matRow R x z k) (fun p z => p.matRow' R x z k) := by
  let Q := WalkChart X₀ B m (X₀.free B m ∩ X₀.sites R) j K w u Kc Ag
  let f : C → E → ℝ := fun c z => c.matRow R x z k
  let g : C → E → ℝ := fun c z => c.matRow' R x z k
  have H : UniformJets r (d ∘ (WalkChart.toRegularChart : Q → C))
      (f ∘ WalkChart.toRegularChart) (g ∘ WalkChart.toRegularChart) :=
    mat_branch (X₀ := X₀) (B := B) (m := m) (j := j) (Ag := Ag)
      hK hu hw hwU hw' hKc hj hr R x k
  exact UniformJets.pullback (P := Fam) (Q := Q) (R := C) d f g
    WalkChart.toRegularChart WalkFamily.chart
    (fun p => (p.branch R).toWalkChart) (fun p => p.agreement R) H

theorem resRow_pair (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (R : P₀.powerset) (x : (X₀.free B m ∩ X₀.sites R : Finset G)) :
    UniformJets r tol (fun p z => p.resRow R x z) (fun p z => p.resRow' R x z) := by
  let Q := ResidualChart X₀ B m (X₀.free B m ∩ X₀.sites R) j K w u Kc Ag
  let f : C → E → ℝ := fun c z => c.resRow R x z
  let g : C → E → ℝ := fun c z => c.resRow' R x z
  let a : Q → C := WalkChart.toRegularChart ∘ ResidualChart.toWalkChart
  have H : UniformJets r (d ∘ a) (f ∘ a) (g ∘ a) :=
    res_branch (X₀ := X₀) (B := B) (m := m) (j := j) (Ag := Ag)
      hK hu hw hwU hw' hKc hj hr R x
  exact UniformJets.pullback (P := Fam) (Q := Q) (R := C) d f g a WalkFamily.chart
    (fun p => p.branch R) (fun p => p.agreement R) H

end WalkFamily
end SigmaModel.WeightFactor


