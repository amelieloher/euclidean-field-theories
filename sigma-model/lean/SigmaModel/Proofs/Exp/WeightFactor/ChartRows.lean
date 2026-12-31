module

public import SigmaModel.Proofs.Exp.WeightFactor.ChartMean
public import SigmaModel.Proofs.Exp.WeightFactor.ChartEnergy
public import SigmaModel.Proofs.Exp.WeightFactor.UniformReadouts

/-! # The physical, affine and stationary row jets on the common region (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.RegularChart

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

local notation "P" => RegularChart X₀ B m j K w u Kc Ag
local notation "tol" => (ChartPair.t ∘ RegularChart.toChartPair : P → ℝ)
local notation "E" => (Fin j → ℝ)

/-- The common tangent coordinates have uniformly bounded jets. -/
theorem coord_uniform (hw : 0 ≤ w) (x : G) :
    UniformJets r tol (fun p z => p.X.coord (p.state z).V p.q x)
      (fun p z => p.Y.coord (p.state z).V p.q x) := by
  let T (p : P) (z : E) := (p.X.parent (p.state z).V x : Amb n)
  let q (p : P) (_ : E) := (p.q x : Amb n)
  have hT : UniformJets r tol T T := UniformJets.of_common
    (B := (max 1 ((j:ℝ)*w))^r) (by positivity)
    (fun p => p.toChartPair.rotate_jet r hw _)
  have hq : UniformJets r tol q q := UniformJets.of_common (B := 1) zero_le_one
    (fun p => (LiftFlatScore.JetAt.const r (p.q x : Amb n) (0:E)).mono (by simp))
  have h := hq.sub ((hT.inner hq).smul hT)
  convert h using 1 <;> funext p z <;> simp only [StepOn.coord,tang,T,q,← p.common.parent]

private theorem row_coeff (hK : 0 ≤ K) (h : RowOf G ⊕ G') (x : G) :
    UniformJets r tol (fun p (_ : E) => p.X.rowK h x) (fun p _ => p.Y.rowK h x) := by
  refine UniformJets.const hK zero_le_one ?_ ?_ ?_
  · intro p; simpa only [Real.norm_eq_abs] using (p.kernels.row h x).1
  · intro p; simpa only [Real.norm_eq_abs] using (p.kernels.row h x).2.1
  · intro p; simpa only [Real.norm_eq_abs,one_mul,Function.comp_apply] using (p.kernels.row h x).2.2

/-- A finite affine action retains the uniform modulus of its field. -/
theorem affineAt_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (f g : P → E → G → Amb n)
    (hf : ∀ x, UniformJets r tol (fun p z => f p z x) (fun p z => g p z x))
    (h : RowOf G ⊕ G') (hh : h ∈ ((Finset.univ ×ˢ X₀.edges B).disjSum B)) :
    UniformJets r tol (fun p z => p.X.affineAt (p.state z) (f p z) h)
      (fun p z => p.Y.affineAt (p.state z) (g p z) h) := by
  have hsum := UniformJets.sum (X₀.free B m) (fun x _ => (row_coeff hK h x).smul (hf x))
  have h := hsum.add (affine_uniform r hK hu hw hwU hw' hKc hj hr h hh)
  convert h using 1 <;> funext p z
  · simp only [StepOn.affineAt,state,ChartPair.state,p.geometry.free]
  · simp only [StepOn.affineAt,state,ChartPair.state,p.toChartPair.geometry'.free]

/-- The stationary square is the squared norm of the affine action on the mean. -/
theorem resid_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (h : RowOf G ⊕ G') (hh : h ∈ ((Finset.univ ×ˢ X₀.edges B).disjSum B)) :
    UniformJets r tol (fun p z => p.X.resid (p.state z) h)
      (fun p z => p.Y.resid (p.state z) h) :=
  affineAt_uniform hK hu hw hwU hw' hKc hj hr
    (fun p z => p.X.mu (p.state z)) (fun p z => p.Y.mu (p.state z))
    (fun x => mean_uniform r hK hu hw hwU hw' hKc hj hr x) h hh

/-- Uniform physical-vector jets on the quadratic branch. -/
theorem phys_uniform (hK : 0 ≤ K) (hw : 0 ≤ w) (h : RowOf G ⊕ G') :
    UniformJets r tol (fun p z => p.X.phys B p.q (p.state z).V h)
      (fun p z => p.Y.phys B p.q (p.state z).V h) := by
  classical
  let choice (_ : ChartPair X₀ j K w) : G' → Option Lattice := fun _ => none
  have H := ChartPair.energy_inputs (r := r) B choice hK hw
  have hx (p : ChartPair X₀ j K w) (z : E) :
      p.X.phys B p.q (p.output z) h = regionalPhys B (X₀.edges B)
        (p.energy B (choice p) false z) h := phys_regional p.geometry _ _ _ _
  have hy (p : ChartPair X₀ j K w) (z : E) :
      p.Y.phys B p.q (p.output z) h = regionalPhys B (X₀.edges B)
        (p.energy' B (choice p) false z) h := phys_regional p.geometry' _ _ _ _
  have hp : UniformJets r (fun p : ChartPair X₀ j K w => p.t)
      (fun p z => regionalPhys B (X₀.edges B) (p.energy B (choice p) false z) h)
      (fun p z => regionalPhys B (X₀.edges B) (p.energy' B (choice p) false z) h) := by
    cases h with
    | inl i =>
      by_cases hi : i.2 ∈ X₀.edges B
      · simpa only [regionalPhys,hi,dite_true] using
          (H.fine (i.1,⟨i.2,hi⟩)).sub (H.carry (.inl (i.1,⟨i.2,hi⟩)))
      · simp only [regionalPhys,hi,dite_false]
        exact UniformJets.of_common (B := 0) le_rfl (fun p => by
          simpa only [norm_zero] using LiftFlatScore.JetAt.const r (0:Amb n) (0:E))
    | inr y =>
      by_cases hy' : y ∈ B
      · simpa only [regionalPhys,hy',dite_true] using
          (H.obs ⟨y,hy'⟩).sub (H.carry (.inr ⟨y,hy'⟩))
      · simp only [regionalPhys,hy',dite_false]
        exact UniformJets.of_common (B := 0) le_rfl (fun p => by
          simpa only [norm_zero] using LiftFlatScore.JetAt.const r (0:Amb n) (0:E))
  exact (hp.reindex RegularChart.toChartPair).congr
    (fun p => Filter.Eventually.of_forall (hx p.toChartPair))
    (fun p => Filter.Eventually.of_forall (hy p.toChartPair))

end SigmaModel.WeightFactor.RegularChart


