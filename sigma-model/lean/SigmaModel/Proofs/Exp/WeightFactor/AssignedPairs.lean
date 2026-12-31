module

public import SigmaModel.Proofs.Exp.WeightFactor.LocalExponent

/-! # Compulsory energy comparison on a fixed regional chart (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.RegularChart

open Classical

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

local notation "P" => RegularChart X₀ B m j K w u Kc Ag
local notation "tol" => (ChartPair.t ∘ RegularChart.toChartPair : P → ℝ)
local notation "E" => (Fin j → ℝ)

 /-- The raw assigned energy preserves the input comparison. The clip value and the
common direction choice are included in the energy input bundle. -/
theorem assignedRaw_uniform (clip : Bool)
    (H : EnergyPairInputs (r := r) (d := (ChartPair.t : ChartPair X₀ j K w → ℝ))
      (fun p => p.energy B p.choice clip) (fun p => p.energy' B p.choice clip)) :
    UniformJets r tol
      (fun p z => assignedRaw p.X B m (X₀.edges B) (X₀.T'.bondsIn B) (X₀.T'.plaquettesIn B)
        (p.toChartPair.energy B p.choice clip z))
      (fun p z => assignedRaw p.Y B m (X₀.edges B) (X₀.T'.bondsIn B) (X₀.T'.plaquettesIn B)
        (p.toChartPair.energy' B p.choice clip z)) := by
  have hF := UniformJets.sum (Finset.univ : Finset (X₀.edges B)) (fun e _ =>
    within_pair ((H.fineEnergy e).reindex (RegularChart.toChartPair : P → ChartPair X₀ j K w))
      (X₀.T.bondPlace e) 5)
  have hB := UniformJets.sum (Finset.univ : Finset B) (fun y _ =>
    within_pair ((H.blockEnergy y).reindex (RegularChart.toChartPair : P → ChartPair X₀ j K w))
      (X₀.g.blockPlace (X₀.T'.lift y)) 5)
  have hC := UniformJets.sum (Finset.univ : Finset (X₀.T'.bondsIn B)) (fun f _ =>
    within_pair ((((H.C f).add (H.mixedEnergy f)).add (H.residualEnergy f)).add
      (UniformJets.sum (Finset.univ : Finset (Fin 2)) (fun i _ =>
        H.correctionEnergy (.inl (i,f)))) |>.reindex
          (RegularChart.toChartPair : P → ChartPair X₀ j K w))
      (X₀.g.coarsePlace (X₀.T'.lift f.1.1,f.1.2)) 5)
  have hP := UniformJets.sum (Finset.univ : Finset (X₀.T'.plaquettesIn B)) (fun y _ =>
    within_pair ((H.correctionEnergy (.inr y)).reindex
      (RegularChart.toChartPair : P → ChartPair X₀ j K w))
      (X₀.g.plaquettePlace (X₀.T'.lift y)) 5)
  have h := ((hF.add hB).add hC).add hP
  convert h using 1 <;> funext p z
  · simp only [assignedRaw,p.geometry.grid,p.geometry.fine,p.geometry.coarse,Function.comp_apply]
  · have hg := p.toChartPair.geometry'
    simp only [assignedRaw,hg.grid,hg.fine,hg.coarse,Function.comp_apply]

/-- The square subtracted from a selected row uses a fixed membership test. -/
@[expose] noncomputable def selectedSquare (X : StepOn ℝ n G G') (s : StepState n G G')
    (h : RowOf G ⊕ G') : ℝ :=
  if h ∈ X.rows s.B s.m then ‖X.affineAt s (X.coord s.V s.q) h‖^2/2 else 0

theorem selectedSquare_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (h : RowOf G ⊕ G') :
    UniformJets r tol (fun p z => selectedSquare p.X (p.state z) h)
      (fun p z => selectedSquare p.Y (p.state z) h) := by
  by_cases hh : h ∈ X₀.rows B m
  · have hh₀ : h ∈ ((Finset.univ ×ˢ X₀.edges B).disjSum B) :=
      (Finset.mem_filter.mp hh).1
    have H := half (affineAt_uniform (X₀ := X₀) (B := B) (m := m) (Ag := Ag) (r := r)
      (j := j) hK hu hw hwU hw' hKc hj hr
      (fun p z => p.X.coord (p.state z).V p.q) (fun p z => p.Y.coord (p.state z).V p.q)
      (fun x => coord_uniform hw.le x) h hh₀).normSq
    have hx (p : P) : h ∈ p.X.rows B m := (p.geometry.rows _ _).symm ▸ hh
    have hy (p : P) : h ∈ p.Y.rows B m := (p.toChartPair.geometry'.rows _ _).symm ▸ hh
    simpa only [selectedSquare,state,ChartPair.state,hx,hy,ite_true] using H
  · have hx (p : P) : h ∉ p.X.rows B m := by rw [p.geometry.rows]; exact hh
    have hy (p : P) : h ∉ p.Y.rows B m := by rw [p.toChartPair.geometry'.rows]; exact hh
    have H : UniformJets r tol (fun _ (_ : E) => (0:ℝ)) (fun _ _ => (0:ℝ)) := fixed_scalar 0
    simpa only [selectedSquare,state,ChartPair.state,hx,hy,ite_false] using H

private theorem assignedSquares_sum (X : StepOn ℝ n G G') (s : StepState n G G') :
    assignedSquares X s =
      (∑ e ∈ X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
        (∑ i, selectedSquare X s (.inl (i,e)))) +
      ∑ y ∈ s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift y)) (selectedSquare X s (.inr y)) := by
  change (∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e)
    (∑ i, selectedSquare X s (.inl (i,e)))) +
    (∑ y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift y)) (selectedSquare X s (.inr y))) = _
  rw [Finset.sum_coe_sort (X.edges s.B) (fun e => X.within s.m 5 (X.T.bondPlace e)
    (∑ i, selectedSquare X s (.inl (i,e)))),
    Finset.sum_coe_sort s.B (fun y => X.within s.m 5 (X.g.blockPlace (X.T'.lift y))
      (selectedSquare X s (.inr y)))]

/-- The assigned affine and stationary squares vary uniformly. -/
theorem assignedSquares_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8) :
    UniformJets r tol (fun p z => assignedSquares p.X (p.state z))
      (fun p z => assignedSquares p.Y (p.state z)) := by
  have H := selectedSquare_uniform (X₀ := X₀) (B := B) (m := m) (Ag := Ag) (r := r)
    (j := j) (w := w) hK hu hw hwU hw' hKc hj hr
  have hF := UniformJets.sum (X₀.edges B) (fun e _ =>
    within_pair (UniformJets.sum (Finset.univ : Finset (Fin 2)) (fun i _ => H (.inl (i,e))))
      (X₀.T.bondPlace e) 5)
  have hB := UniformJets.sum B (fun y _ =>
    within_pair (H (.inr y)) (X₀.g.blockPlace (X₀.T'.lift y)) 5)
  have H := hF.add hB
  convert H using 1 <;> funext p z
  · rw [assignedSquares_sum]
    simp only [state,ChartPair.state,p.geometry.edges,p.geometry.fine,
      p.geometry.grid,p.geometry.coarse]
  · have hg := p.toChartPair.geometry'
    rw [assignedSquares_sum]
    simp only [state,ChartPair.state,hg.edges,hg.fine,hg.grid,hg.coarse]

theorem assignedStationary_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8) :
    UniformJets r tol (fun p z => assignedStationary p.X (p.state z))
      (fun p z => assignedStationary p.Y (p.state z)) := by
  have H := UniformJets.sum (X₀.rows B m) (fun h hh => within_pair
    (rowStat_uniform (r := r) (X₀ := X₀) (Ag := Ag) (j := j) (B := B) (m := m)
      hK hu hw hwU hw' hKc hj hr h
      (Finset.mem_filter.mp hh).1) (rowPlace X₀.g X₀.T X₀.T' (Sum.map Prod.snd id h)) 8)
  convert H using 1 <;> funext p z
  · simp only [assignedStationary,state,ChartPair.state,p.geometry.rows,p.geometry.grid,
      p.geometry.fine,p.geometry.coarse]
  · have hg := p.toChartPair.geometry'
    simp only [assignedStationary,state,ChartPair.state,hg.rows,hg.grid,hg.fine,hg.coarse]

/-- Uniform comparison of the full assigned energy. -/
theorem assigned_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (H : EnergyPairInputs (r := r) (d := (ChartPair.t : ChartPair X₀ j K w → ℝ))
      (fun p => p.energy B p.choice (decide (hasOutput m)))
      (fun p => p.energy' B p.choice (decide (hasOutput m)))) :
    UniformJets r tol (fun p z => p.X.assigned (p.state z) p.choice)
      (fun p z => p.Y.assigned (p.state z) p.choice) := by
  have h := ((assignedRaw_uniform (m := m) (Ag := Ag) (u := u) (Kc := Kc) _ H).sub
    (assignedSquares_uniform (m := m) (Ag := Ag) hK hu hw hwU hw' hKc hj hr)).add
    (assignedStationary_uniform (m := m) (Ag := Ag) hK hu hw hwU hw' hKc hj hr)
  convert h using 1 <;> funext p z
  · rw [assigned_split p.geometry]
    rfl
  · rw [assigned_split p.toChartPair.geometry']
    rfl

end SigmaModel.WeightFactor.RegularChart


