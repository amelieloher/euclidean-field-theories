module

public import SigmaModel.Proofs.Exp.WeightFactor.ExponentActual
public import SigmaModel.Proofs.Exp.WeightFactor.RegionalWalkDomain

/-! # Uniform matrix and residual exponent moduli for regular nearby steps (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor.PairParameters

open Classical

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (p : PairParameters n G G')

/-- All subset restrictions of a walk use the same regular regional chart. -/
noncomputable def Data.walkFamily (d : p.Data) {K D : ℝ} (hK : p.Budget K)
    (hB : p.WalkBudget D K) (hD : 0 ≤ D) {j : ℕ} (P : Finset G')
    (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖)
    (hX : ∀ R ∈ P.powerset, RegionalWalk d.X ⟨p.region,p.marks,V,q⟩ R D)
    (hY : ∀ R ∈ P.powerset, RegionalWalk d.Y ⟨p.region,p.marks,V,q⟩ R D) :
    WalkFamily p.ref p.region p.marks P j K p.w p.u p.Kc p.Cl.A where
  chart := d.chart (p := p) hK V q (fun _ => none) A hA
  branch := fun R => d.residualChart (p := p) hK hB hD R V q (fun _ => none) A hA
    (hX R R.property) (hY R R.property)
  agreement := fun _ => rfl

/-- Matrix exponents inherit the restricted finite readout modulus. -/
theorem matrixActual (h : p.Angles) {K D : ℝ} (hK : p.Budget K)
    (hB : p.WalkBudget D K) (hD : 0 ≤ D) (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8)
    (i : Fin 3) (o : G') (P : Finset G') :
    ∃ L ≥ 0, ∀ (d : p.Data) (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n),
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      (∀ R ∈ P.powerset, RegionalWalk d.X ⟨p.region,p.marks,V,q⟩ R D) →
      (∀ R ∈ P.powerset, RegionalWalk d.Y ⟨p.region,p.marks,V,q⟩ R D) →
      LiftFlatScore.JetAt r (fun z => d.X.matExp ⟨p.region,p.marks,rotateSpins A z V,q⟩ i o P -
        d.Y.matExp ⟨p.region,p.marks,rotateSpins A z V,q⟩ i o P) 0 (L*d.t) := by
  obtain ⟨B,L,hB',hL,H⟩ := WalkFamily.matExp_pair (r := r) (j := j) (X₀ := p.ref)
    (B := p.region) (m := p.marks) (P₀ := P) (Ag := p.Cl.A) (zero_le_one.trans hK.one)
    h.u h.w h.ratio h.small h.Kc hj hr i o
  refine ⟨4*L,by positivity,fun d V q A hA hX hY => ?_⟩
  let c := d.walkFamily (p := p) hK hB hD P V q A hA hX hY
  have H' := (H c).2.2
  have hcoef : L*c.chart.t = 4*L*d.t := by
    change L*(4*d.t) = 4*L*d.t
    ring
  simp only [Function.comp_apply] at H'
  rw [hcoef] at H'
  exact H'

/-- Residual exponents inherit the same fixed finite indexing and scalar comparison. -/
theorem residualActual (h : p.Angles) {K D : ℝ} (hK : p.Budget K)
    (hB : p.WalkBudget D K) (hD : 0 ≤ D) (r j : ℕ) (hr : r ≤ 8) (hj : j ≤ 8)
    (o : G') (P : Finset G') :
    ∃ L ≥ 0, ∀ (d : p.Data) (V : Config G' n) (q : Config G n) (A : Fin j → G' → Skew n),
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ p.w*‖v‖) →
      (∀ R ∈ P.powerset, RegionalWalk d.X ⟨p.region,p.marks,V,q⟩ R D) →
      (∀ R ∈ P.powerset, RegionalWalk d.Y ⟨p.region,p.marks,V,q⟩ R D) →
      LiftFlatScore.JetAt r (fun z => d.X.resExp ⟨p.region,p.marks,rotateSpins A z V,q⟩ o P -
        d.Y.resExp ⟨p.region,p.marks,rotateSpins A z V,q⟩ o P) 0 (L*d.t) := by
  obtain ⟨B,L,hB',hL,H⟩ := WalkFamily.resExp_pair (r := r) (j := j) (X₀ := p.ref)
    (B := p.region) (m := p.marks) (P₀ := P) (Ag := p.Cl.A) (zero_le_one.trans hK.one)
    h.u h.w h.ratio h.small h.Kc hj hr o
  refine ⟨4*L,by positivity,fun d V q A hA hX hY => ?_⟩
  let c := d.walkFamily (p := p) hK hB hD P V q A hA hX hY
  have H' := (H c).2.2
  have hcoef : L*c.chart.t = 4*L*d.t := by
    change L*(4*d.t) = 4*L*d.t
    ring
  simp only [Function.comp_apply] at H'
  rw [hcoef] at H'
  exact H'

end SigmaModel.WeightFactor.PairParameters




