module

public import SigmaModel.Proofs.Obs.EnergyLower.MapCut
public import SigmaModel.Proofs.Exp.Energy.Mean
public import SigmaModel.Proofs.Exp.Energy.MaskLoss

/-! Local data and assigned terms for EnergyLower (L1226–L1237, L1253–L1259). -/

@[expose] public section

namespace SigmaModel.ObsEnergyLower

open Classical

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    [Fintype G] [Fintype G'] {n : ℕ}

structure Data (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (n : ℕ) where
  g : StepGrid
  T : Periods G
  T' : Periods G'
  O : StepOps Lattice Lattice
  c₀ : ℝ
  d : ℝ
  R : ℝ
  u : ℝ
  u' : ℝ
  W : ℝ
  M : ℕ
  clip : Bool
  q : Config G n
  V : Config G' n
  mh : G' → Amb n
  m : Finset (Mark G G')

variable (X : Data G G' n)

namespace Data

noncomputable def full : StepOps G G' := X.O.fold X.T X.T'

noncomputable def cut : StepOps G G' :=
  (X.O.trunc X.g (cutRange X.M)).fold X.T X.T'

noncomputable def energy : EnergyData (EdgeOf G) (EdgeOf G') G' (RowOf G' ⊕ G') n :=
  energyData X.cut X.T X.T' X.c₀ X.d X.R X.u X.u' X.clip X.q X.V X.mh

def Near (r : ℝ) (x : G) : Prop := NearMarks X.g X.T X.T' X.m r x

def base (Y : G') : G := X.T.blockBase X.g X.T' Y

noncomputable def fine : Finset (EdgeOf G) :=
  Finset.univ.filter fun e => X.Near (5 * X.M / 2) e.1

noncomputable def blocks : Finset G' :=
  Finset.univ.filter fun Y => X.Near (5 * X.M / 2) (X.base Y)

noncomputable def coarse : Finset (EdgeOf G') :=
  Finset.univ.filter fun f => X.Near (5 * X.M) (X.base f.1)

noncomputable def means : Finset G' :=
  Finset.univ.filter fun Y => X.Near (7 * X.M) (X.base Y)

noncomputable def longs : Finset (EdgeOf G) :=
  Finset.univ.filter fun e => Sum.inl e ∈ X.m ∧ X.u < ‖X.T.diff X.q e‖

noncomputable def markedFine : Finset (EdgeOf G) :=
  Finset.univ.filter fun e => Sum.inl e ∈ X.m

noncomputable def markedBlock : Finset G' :=
  Finset.univ.filter fun Y => Sum.inr (Sum.inl Y) ∈ X.m

noncomputable def markedCoarse : Finset (EdgeOf G') :=
  Finset.univ.filter fun f => Sum.inr (Sum.inr f) ∈ X.m

end Data

/-- The marking and the geometric and scalar conditions needed for local estimates. -/
structure Valid (A : ℕ → ℝ) : Prop where
  grid : X.g.IsRegular A
  coarse : X.T.IsCoarse X.g X.T'
  cpos : 0 < X.c₀
  cle : X.c₀ ≤ 1
  dpos : 0 < X.d
  dlt : X.d < X.c₀ / 16
  Rpos : 0 < X.R
  upos : 0 < X.u
  ule : X.u ≤ X.u'
  u'le : X.u' ≤ 2 * X.u
  range : (X.g.side : ℝ) + 1 ≤ X.M
  radius : X.R * Real.log (2 / X.u) + 1 ≤ X.M
  direction : ∀ Y, X.g.IsDirection (fun k => (X.q (X.T.siteOf X.g X.T' Y k) : Amb n))
    (X.mh Y)
  marking : IsMarking X.g X.T X.T' X.M X.W X.u X.u' X.clip X.q X.V X.mh X.m

end SigmaModel.ObsEnergyLower
