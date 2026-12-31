module

public import SigmaModel.Proofs.Exp.WeightFactor.NormalizationSetup
public import SigmaModel.Proofs.Exp.WeightFactor.ReadoutSetup
public import SigmaModel.Proofs.Exp.WeightFactor.WalkExponents
public import SigmaModel.Proofs.Exp.WeightFactor.TailActual
public import SigmaModel.Proofs.Exp.WeightFactor.PolynomialJets
public import SigmaModel.Proofs.Exp.WeightFactor.ChartEnergyValue

/-! # Uniform modulus for each changing real exponent (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.PairParameters

open Classical

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (p : PairParameters n G G')

/-- The common small-angle hypotheses for all chart dimensions up to eight. -/
structure Angles (p : PairParameters n G G') : Prop where
  u : 0 < p.u
  w : 0 < p.w
  ratio : p.w ≤ 2*p.u
  small : 8*p.w ≤ 1
  Kc : 1 ≤ p.Kc

/-- Every regular pair has a uniform local exponent modulus. -/
theorem localActual (h : p.Angles) {K : ℝ} (hK : p.Budget K) (r j : ℕ)
    (hr : r ≤ 8) (hj : j ≤ 8) (o : G') :
    ∃ L ≥ 0, ∀ (d : p.Data) (V : Config G' n) (q : Config G n)
      (A : Fin j → G' → Skew n),
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      LiftFlatScore.JetAt r (fun z => d.X.locExp ⟨p.region,p.marks,rotateSpins A z V,q⟩ o -
        d.Y.locExp ⟨p.region,p.marks,rotateSpins A z V,q⟩ o) 0 (L*d.t) := by
  obtain ⟨L,hL,H⟩ := RegularChart.local_difference (r := r) (j := j) (X₀ := p.ref)
    (B := p.region) (m := p.marks) (Ag := p.Cl.A) (zero_le_one.trans hK.one)
    h.u h.w h.ratio h.small h.Kc hj hr o
  refine ⟨4*L,by positivity,fun d V q A hA => ?_⟩
  let hc := d.chart (p := p) hK V q (fun _ => none) A hA
  have H' := H hc
  have hcoef : L*hc.t = 4*L*d.t := by
    change L*(4*d.t) = 4*L*d.t
    ring
  rw [hcoef] at H'
  exact H'

/-- Uniform modulus for the compulsory logarithm on unmarked charts and on all value charts. -/
theorem markedLogActual (h : p.Angles) {K : ℝ} (hK : p.Budget K)
    (hRef : p.referenceBudget ≤ K) (hWin : p.windowBudget ≤ K)
    (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8)
    (hno : ¬ hasOutput p.marks ∨ (r = 0 ∧ j = 0)) :
    ∃ L ≥ 0, ∀ (d : p.Data) (V : Config G' n) (q : Config G n) (choice : G' → Option Lattice)
      (A : Fin j → G' → Skew n),
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      IsWindowPrecision ((d.X.cutO.fold Periods.plane Periods.plane).gram
        Periods.plane.step d.X.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ d.X.range →
      IsWindowPrecision ((d.Y.cutO.fold Periods.plane Periods.plane).gram
        Periods.plane.step d.Y.S.c₀) Periods.plane.dist p.precK⁻¹ p.precK p.precK⁻¹ d.Y.range →
      LiftFlatScore.JetAt r (fun z => markedLog d.X ⟨p.region,p.marks,rotateSpins A z V,q⟩ choice -
        markedLog d.Y ⟨p.region,p.marks,rotateSpins A z V,q⟩ choice) 0 (L*d.t) := by
  have H : EnergyPairInputs (r := r) (d := (ChartPair.t : ChartPair p.ref j K p.w → ℝ))
      (fun c => c.energy p.region c.choice (decide (hasOutput p.marks)))
      (fun c => c.energy' p.region c.choice (decide (hasOutput p.marks))) := by
    by_cases hm : hasOutput p.marks
    · obtain ⟨rfl,rfl⟩ := hno.resolve_left (not_not_intro hm)
      simpa only [decide_eq_true hm] using ChartPair.clipped_energy_inputs p.region ChartPair.choice
        (zero_le_one.trans hK.one) h.w.le
    · simpa only [decide_eq_false hm] using ChartPair.energy_inputs (r := r)
        p.region ChartPair.choice
        (zero_le_one.trans hK.one) h.w.le
  obtain ⟨L,hL,hL'⟩ := NormalizationChart.markedLog_difference (u := p.u) (Kc := p.Kc)
    (Ag := p.Cl.A) (zero_le_one.trans hK.one) h.u h.w h.ratio h.small h.Kc hj hr H
  refine ⟨4*L,by positivity,fun d V q choice A hA hPlane hPlane' => ?_⟩
  let c := d.normalizationChart (p := p) hK hRef hWin hPlane hPlane' V q choice A hA
  have H' := hL' c
  have hcoef : L*c.t = 4*L*d.t := by
    change L*(4*d.t) = 4*L*d.t
    ring
  rw [hcoef] at H'
  exact H'

/-- The polynomial exponent is a constant readout on the fixed physical-spin chart. -/
theorem polyActual (r j : ℕ) (i : ℕ) (o : G') (P : Finset G') :
    ∃ L ≥ 0, ∀ (d : p.Data) (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n),
      LiftFlatScore.JetAt r (fun z => d.X.polyExp ⟨p.region,p.marks,rotateSpins A z V,q⟩ i o P -
        d.Y.polyExp ⟨p.region,p.marks,rotateSpins A z V,q⟩ i o P) 0 (L*d.t) := by
  let K := |2*stepH n p.L p.H p.k|
  refine ⟨5*K*(p.ref.sites {o}).card*2,by positivity,fun d V q A => ?_⟩
  have H := polyExp_rotation_difference d.common d.regular.coef d.regular'.coef d.near.poly
    d.strength (d.regular.strength.2.trans (le_abs_self _)) d.nonneg
    ⟨p.region,p.marks,V,q⟩ (fun z => rotateSpins A z V) r i 0 o P
  simpa only [d.geometry.sites,K] using H

end SigmaModel.WeightFactor.PairParameters






