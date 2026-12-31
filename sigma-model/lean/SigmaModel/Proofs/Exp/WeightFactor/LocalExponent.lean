module

public import SigmaModel.Proofs.Exp.WeightFactor.LocalPairs

/-! # Uniform exponent difference of the local terms (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.RegularChart

variable {n j r : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    {X₀ : StepOn ℝ n G G'} {B : Finset G'} {m : Finset (Mark G G')}
    {K w u Kc : ℝ} {Ag : ℕ → ℝ}

local notation "P" => RegularChart X₀ B m j K w u Kc Ag
local notation "tol" => (ChartPair.t ∘ RegularChart.toChartPair : P → ℝ)
local notation "E" => (Fin j → ℝ)

/-- The common strength varies within a fixed compact interval. -/
theorem strength_uniform (hK : 0 ≤ K) :
    UniformJets r tol (fun p (_ : E) => -p.X.b) (fun p _ => -p.Y.b) := by
  have he (p : P) : p.Y.b = p.X.b := by rw [p.common.same]
  simp_rw [he]
  exact UniformJets.of_common hK fun p =>
    (LiftFlatScore.JetAt.const r (-p.X.b) 0).mono
      (by simpa only [Real.norm_eq_abs,abs_neg] using p.strengthBound)

/-- Fixed-coefficient multiplication of a chart readout. -/
theorem scaled {f g : P → E → ℝ} (h : UniformJets r tol f g) (a : ℝ) :
    UniformJets r tol (fun p z => a*f p z) (fun p z => a*g p z) :=
  (fixed_scalar a).mul h

open Classical in
/-- The finite local-energy readout is uniformly comparable at fixed physical spins.
The common Jacobian cancels in the local exponent difference. -/
theorem local_uniform (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (o : G') :
    UniformJets r tol (fun p z => localReadout p.X X₀ (p.state z) o)
      (fun p z => localReadout p.Y X₀ (p.state z) o) := by
  have hR := rowFar_uniform (r := r) (Ag := Ag) (B := B) (m := m) (j := j)
    (X₀ := X₀) hK hu hw hwU hw' hKc hj hr
  have hF := UniformJets.sum (X₀.edges B) (fun e he =>
    scaled (UniformJets.sum (Finset.univ : Finset (Fin 2)) (fun i _ =>
      hR (.inl (i,e)) (by simpa using he))) (endWeight X₀.g X₀.T X₀.T' e o))
  have hB := UniformJets.sum (B.filter (· = o)) (fun y hy =>
    hR (.inr y) (by simpa using (Finset.mem_filter.mp hy).1))
  let A (_ : ChartPair X₀ j K w) : G' → Option Lattice := fun _ => none
  let D (p : P) := p.toChartPair.energy B (A p.toChartPair) false
  let D' (p : P) := p.toChartPair.energy' B (A p.toChartPair) false
  have H := ChartPair.energy_inputs (r := r) B A hK hw.le
  have hBond (f : X₀.T'.bondsIn B) :
      UniformJets r tol
        (fun p z => (D p z).U f+(D p z).Z f+∑ i, (D p z).N (.inl (i,f)))
        (fun p z => (D' p z).U f+(D' p z).Z f+∑ i, (D' p z).N (.inl (i,f))) := by
    exact (((H.mixedEnergy f).add (H.residualEnergy f)).add
      (UniformJets.sum (Finset.univ : Finset (Fin 2)) (fun i _ =>
        H.correctionEnergy (.inl (i,f))))).reindex RegularChart.toChartPair
  have hC := UniformJets.sum (Finset.univ : Finset (X₀.T'.bondsIn B)) (fun f _ =>
    scaled (beyond_pair (hBond f) (X₀.g.coarsePlace (X₀.T'.lift f.1.1,f.1.2)) 5)
      (coarseEndWeight X₀.T' f.1 o))
  have hP := UniformJets.sum (Finset.univ : Finset (X₀.T'.plaquettesIn B)) (fun y _ =>
    scaled (beyond_pair ((H.correctionEnergy (.inr y)).reindex
      (RegularChart.toChartPair : P → ChartPair X₀ j K w))
      (X₀.g.plaquettePlace (X₀.T'.lift y.1)) 5) (cornerWeight X₀.T' y.1 o))
  have h := (strength_uniform (r := r) (X₀ := X₀) (B := B) (m := m)
      (Ag := Ag) (j := j) (w := w) (u := u) (Kc := Kc) hK).mul
    (((hF.add hB).add hC).add hP)
  convert h using 1 <;> funext p z
  · simp only [localReadout,state,ChartPair.state,ChartPair.output,D,ChartPair.energy,A,
      p.geometry.grid,p.geometry.fine,p.geometry.coarse,Function.comp_apply]
    rfl
  · have hg := p.toChartPair.geometry'
    simp only [localReadout,state,ChartPair.state,ChartPair.output,D',ChartPair.energy',A,
      hg.grid,hg.fine,hg.coarse,Function.comp_apply]
    rfl

/-- The local exponent difference itself retains the uniform smallness. -/
theorem local_difference (hK : 0 ≤ K) (hu : 0 < u) (hw : 0 < w)
    (hwU : w ≤ 2*u) (hw' : 8*w ≤ 1) (hKc : 1 ≤ Kc) (hj : j ≤ 8) (hr : r ≤ 8)
    (o : G') :
    ∃ L ≥ 0, ∀ p : P, LiftFlatScore.JetAt r
      (fun z => p.X.locExp (p.state z) o-p.Y.locExp (p.state z) o) 0 (L*p.t) := by
  obtain ⟨M,L,hM,hL,H⟩ := local_uniform (r := r) (X₀ := X₀) (B := B) (m := m)
    (Ag := Ag) (j := j) hK hu hw hwU hw' hKc hj hr o
  exact ⟨L,hL,fun p => (H p).2.2.congr (Filter.Eventually.of_forall
    (fun z => localReadout_difference p.common p.geometry p.toChartPair.geometry' _ _))⟩

end SigmaModel.WeightFactor.RegularChart
