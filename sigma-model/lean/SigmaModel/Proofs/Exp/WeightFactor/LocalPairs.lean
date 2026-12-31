module

public import SigmaModel.Proofs.Exp.WeightFactor.ChartRows

/-! # Local energy differences, with the common chart logarithm cancelled (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

open Classical in
/-- The local exponent without the common Jacobian term, on the fixed region's indices. -/
@[expose] noncomputable def localReadout (X X₀ : StepOn 𝕜 n G G')
    (s : StepState n G G') (o : G') : ℝ :=
  let D := regionalEnergy X s.B (X₀.edges s.B) (X₀.T'.bondsIn s.B) (X₀.T'.plaquettesIn s.B)
    false s.q s.V (X.chosen (fun _ => none) s.q)
  (-X.b) * (∑ e ∈ X₀.edges s.B, endWeight X.g X.T X.T' e o * ∑ i, X.rowFar s (.inl (i,e)) +
    ∑ y ∈ s.B.filter (· = o), X.rowFar s (.inr y) +
    ∑ f : X₀.T'.bondsIn s.B, coarseEndWeight X.T' f.1 o *
      X.beyond s.m 5 (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
        (D.U f+D.Z f+∑ i, D.N (.inl (i,f))) +
    ∑ y : X₀.T'.plaquettesIn s.B, cornerWeight X.T' y.1 o *
      X.beyond s.m 5 (X.g.plaquettePlace (X.T'.lift y.1)) (D.N (.inr y)))

open Classical in
@[expose] noncomputable def localJacobian (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (o : G') : ℝ :=
  ∑ x ∈ (X.free s.B s.m).filter fun x => X.T.blockOf X.g X.T' x = o,
    X.beyond s.m 14 (X.T.sitePlace x) (Real.log (inner ℝ (X.parent s.V x : Amb n) (s.q x)))

theorem localReadout_eq {X X₀ : StepOn 𝕜 n G G'} (h : RegionalAgreement X X₀)
    (s : StepState n G G') (o : G') :
    X.locExp s o = localReadout X X₀ s o-localJacobian X s o := by
  unfold localReadout
  rw [← h.edges,← h.coarse]
  rfl

theorem localReadout_difference {X Y X₀ : StepOn 𝕜 n G G'} (h : Common X Y)
    (hX : RegionalAgreement X X₀) (hY : RegionalAgreement Y X₀)
    (s : StepState n G G') (o : G') :
    X.locExp s o-Y.locExp s o = localReadout X X₀ s o-localReadout Y X₀ s o := by
  rw [localReadout_eq hX,localReadout_eq hY]
  have hj : localJacobian X s o = localJacobian Y s o := by rw [h.same]; rfl
  rw [hj]
  ring

namespace RegularChart

variable {j r : ℕ} {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

local notation "P" => RegularChart X₀ B m j K w u Kc Ag
local notation "tol" => (ChartPair.t ∘ RegularChart.toChartPair : P → ℝ)
local notation "E" => (Fin j → ℝ)

theorem fixed_scalar (a : ℝ) :
    UniformJets r tol (fun _ (_ : E) => a) (fun _ _ => a) :=
  UniformJets.of_common (norm_nonneg a) (fun _ => LiftFlatScore.JetAt.const r a 0)

theorem half {f g : P → E → ℝ} (h : UniformJets r tol f g) :
    UniformJets r tol (fun p z => f p z/2) (fun p z => g p z/2) := by
  simpa only [div_eq_mul_inv,one_mul] using h.mul (fixed_scalar (1/2))

/-- A fixed mark-distance gate preserves the same uniform jet comparison. -/
theorem beyond_pair {f g : P → E → ℝ} (h : UniformJets r tol f g)
    (a : Lattice) (t : ℝ) :
    UniformJets r tol (fun p z => p.X.beyond m t a (f p z))
      (fun p z => p.Y.beyond m t a (g p z)) := by
  classical
  by_cases ha : X₀.Near m t a
  · have hX (p : P) : p.X.Near m t a := (p.geometry.near _ _ _).mpr ha
    have hY (p : P) : p.Y.Near m t a := (p.toChartPair.geometry'.near _ _ _).mpr ha
    have hz : UniformJets r tol (fun _ (_ : E) => (0:ℝ)) (fun _ _ => (0:ℝ)) := fixed_scalar 0
    simpa only [StepOn.beyond,hX,hY,ite_true] using hz
  · have hX (p : P) : ¬ p.X.Near m t a := fun h => ha ((p.geometry.near _ _ _).mp h)
    have hY (p : P) : ¬ p.Y.Near m t a := fun h => ha ((p.toChartPair.geometry'.near _ _ _).mp h)
    simpa only [StepOn.beyond,hX,hY,ite_false] using h

theorem within_pair {f g : P → E → ℝ} (h : UniformJets r tol f g)
    (a : Lattice) (t : ℝ) :
    UniformJets r tol (fun p z => p.X.within m t a (f p z))
      (fun p z => p.Y.within m t a (g p z)) := by
  classical
  by_cases ha : X₀.Near m t a
  · have hX (p : P) : p.X.Near m t a := (p.geometry.near _ _ _).mpr ha
    have hY (p : P) : p.Y.Near m t a := (p.toChartPair.geometry'.near _ _ _).mpr ha
    simpa only [StepOn.within,hX,hY,ite_true] using h
  · have hX (p : P) : ¬ p.X.Near m t a := fun h => ha ((p.geometry.near _ _ _).mp h)
    have hY (p : P) : ¬ p.Y.Near m t a := fun h => ha ((p.toChartPair.geometry'.near _ _ _).mp h)
    have hz : UniformJets r tol (fun _ (_ : E) => (0:ℝ)) (fun _ _ => (0:ℝ)) := fixed_scalar 0
    simpa only [StepOn.within,hX,hY,ite_false] using hz

theorem rowStat_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (h : RowOf G ⊕ G') (hh : h ∈ ((Finset.univ ×ˢ X₀.edges B).disjSum B)) :
    UniformJets r tol (fun p z => p.X.rowStat (p.state z) h)
      (fun p z => p.Y.rowStat (p.state z) h) :=
  half (resid_uniform hK hu hw hwU hw' hKc hj hr h hh).normSq

theorem rowRest_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (h : RowOf G ⊕ G') (hh : h ∈ ((Finset.univ ×ˢ X₀.edges B).disjSum B)) :
    UniformJets r tol (fun p z => p.X.rowRest (p.state z) h)
      (fun p z => p.Y.rowRest (p.state z) h) := by
  have hA := affineAt_uniform (m := m) (Ag := Ag) hK hu hw hwU hw' hKc hj hr
    (fun p z => p.X.coord (p.state z).V p.q) (fun p z => p.Y.coord (p.state z).V p.q)
    (fun x => coord_uniform (r := r) hw.le x) h hh
  exact half ((phys_uniform (r := r) hK hw.le h).normSq.sub hA.normSq)

theorem rowFar_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (h : RowOf G ⊕ G') (hh : h ∈ ((Finset.univ ×ˢ X₀.edges B).disjSum B)) :
    UniformJets r tol (fun p z => p.X.rowFar (p.state z) h)
      (fun p z => p.Y.rowFar (p.state z) h) := by
  let a := rowPlace X₀.g X₀.T X₀.T' (Sum.map Prod.snd id h)
  have H := (beyond_pair (rowRest_uniform (m := m) (Ag := Ag)
    hK hu hw hwU hw' hKc hj hr h hh) a 5).add
    (beyond_pair (rowStat_uniform (m := m) (Ag := Ag) hK hu hw hwU hw' hKc hj hr h hh) a 8)
  convert H using 1 <;> funext p z
  · simp only [StepOn.rowFar,state,ChartPair.state,p.geometry.grid,p.geometry.fine,
      p.geometry.coarse,a]
  · have hgeo := p.toChartPair.geometry'
    simp only [StepOn.rowFar,state,ChartPair.state,hgeo.grid,hgeo.fine,hgeo.coarse,a]

end RegularChart
end SigmaModel.WeightFactor


