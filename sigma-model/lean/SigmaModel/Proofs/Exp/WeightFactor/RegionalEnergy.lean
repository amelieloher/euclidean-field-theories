module

public import SigmaModel.Proofs.Exp.WeightFactor.FixedRegion

/-! # Energy data on the common finite indexing sets (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- The energy expression with its finite index sets explicit. -/
@[expose] noncomputable def regionalEnergy (X : StepOn 𝕜 n G G') (B : Finset G')
    (E : Finset (EdgeOf G)) (E' : Finset (EdgeOf G')) (P : Finset G')
    (clip : Bool) (q : Config G n) (V : Config G' n) (mh : G' → Amb n) :
    EnergyData E E' B ((Fin 2 × E') ⊕ P) n where
  c₀ := X.S.c₀
  d := X.S.dStar
  u := X.u
  u' := X.u'
  root e f := X.ker.root e f
  root' e f := X.ker.root' e f
  isoM ρ r := X.ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val ρ) (r.1,r.2)
  isoN h r := X.ker.isoN (Sum.map (Prod.map id Subtype.val) Subtype.val h) (r.1,r.2)
  mask e := X.T.mask X.S.rStar X.u q e
  mask' f := if clip then X.T'.mask X.S.rStar X.u' V f else 1
  clip := clip
  grad e := X.T.diff q e
  grad' f := X.T'.diff V f
  obs Y := V Y-mh Y

theorem energyIn_regional (X : StepOn 𝕜 n G G') (B : Finset G')
    (clip : Bool) (q : Config G n) (V : Config G' n) (mh : G' → Amb n) :
    X.energyIn B clip q V mh =
      regionalEnergy X B (X.edges B) (X.T'.bondsIn B) (X.T'.plaquettesIn B) clip q V mh := rfl

open Classical in
/-- Read the physical row from finite energy arrays, with zero outside the region. -/
@[expose] noncomputable def regionalPhys
    (B : Finset G') (E : Finset (EdgeOf G)) {J H : Type} [Fintype J] [Fintype H]
    (D : EnergyData E J B H n) : RowOf G ⊕ G' → Amb n
  | .inl (i,e) => if he : e ∈ E then
      D.X (i,⟨e,he⟩) - D.zw (.inl (i,⟨e,he⟩)) else 0
  | .inr y => if hy : y ∈ B then D.obs ⟨y,hy⟩ - D.zw (.inr ⟨y,hy⟩) else 0

theorem phys_regional {X X₀ : StepOn 𝕜 n G G'} (h : RegionalAgreement X X₀)
    (B : Finset G') (q : Config G n) (V : Config G' n) (i : RowOf G ⊕ G') :
    X.phys B q V i = regionalPhys B (X₀.edges B)
      (regionalEnergy X B (X₀.edges B) (X₀.T'.bondsIn B) (X₀.T'.plaquettesIn B)
        false q V (X.chosen (fun _ => none) q)) i := by
  rw [← h.edges,← h.coarse]
  cases i <;> rfl

open Classical in
/-- The finite-region energy before subtraction of the selected affine squares. -/
@[expose] noncomputable def assignedRaw (X : StepOn 𝕜 n G G') (B : Finset G')
    (m : Finset (Mark G G')) (E : Finset (EdgeOf G)) (E' : Finset (EdgeOf G'))
    (P : Finset G') (D : EnergyData E E' B ((Fin 2 × E') ⊕ P) n) : ℝ :=
  (∑ e : E, X.within m 5 (X.T.bondPlace e) (D.F e)) +
    (∑ y : B, X.within m 5 (X.g.blockPlace (X.T'.lift y)) (D.B y)) +
    (∑ f : E', X.within m 5 (X.g.coarsePlace (X.T'.lift f.1.1,f.1.2))
      (D.C f + D.U f + D.Z f + ∑ i, D.N (.inl (i,f)))) +
    ∑ y : P, X.within m 5 (X.g.plaquettePlace (X.T'.lift y)) (D.N (.inr y))

open Classical in
/-- The exact affine-square contribution used in the compulsory energy. -/
@[expose] noncomputable def assignedSquares (X : StepOn 𝕜 n G G')
    (s : StepState n G G') : ℝ :=
  let sel := fun h : RowOf G ⊕ G' => if h ∈ X.rows s.B s.m then
    ‖X.affineAt s (X.coord s.V s.q) h‖^2/2 else 0
  (∑ e : X.edges s.B, X.within s.m 5 (X.T.bondPlace e) (∑ i, sel (.inl (i,e)))) +
    (∑ y : s.B, X.within s.m 5 (X.g.blockPlace (X.T'.lift y)) (sel (.inr y)))

open Classical in
/-- The stationary-square contribution of the compulsory energy. -/
@[expose] noncomputable def assignedStationary (X : StepOn 𝕜 n G G')
    (s : StepState n G G') : ℝ :=
  ∑ h ∈ X.rows s.B s.m,
    X.within s.m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h)) (X.rowStat s h)

open Classical in
/-- The compulsory energy separates into its raw and two affine contributions. -/
theorem assigned_split {X X₀ : StepOn 𝕜 n G G'} (h : RegionalAgreement X X₀)
    (s : StepState n G G') (A : G' → Option Lattice) :
    X.assigned s A =
      assignedRaw X s.B s.m (X₀.edges s.B) (X₀.T'.bondsIn s.B) (X₀.T'.plaquettesIn s.B)
        (regionalEnergy X s.B (X₀.edges s.B) (X₀.T'.bondsIn s.B) (X₀.T'.plaquettesIn s.B)
          (decide (hasOutput s.m)) s.q s.V (X.chosen A s.q)) -
      assignedSquares X s + assignedStationary X s := by
  classical
  rw [← h.edges,← h.coarse]
  unfold StepOn.assigned assignedRaw assignedSquares assignedStationary
  have hw (a : Lattice) (v w : ℝ) : X.within s.m 5 a (v-w) =
      X.within s.m 5 a v - X.within s.m 5 a w := by
    unfold StepOn.within
    split <;> simp
  simp only [energyIn_regional]
  simp_rw [hw,Finset.sum_sub_distrib]
  ring

end SigmaModel.WeightFactor
