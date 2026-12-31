module

public import SigmaModel.Proofs.Exp.Integrands.Energy
import SigmaModel.Proofs.Exp.Integrands.EnergyConstant

/-!
# Assigned energy for IntegrandBounded (L1437–L1444)
-/

public section

namespace SigmaModel.IntegrandBounded

open BoundedMeasurable

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)

open Classical in
private noncomputable def selected (h : RowOf G ⊕ G') (q : Config G n) : ℝ :=
  if h ∈ X.rows B m then ‖X.affineAt ⟨B, m, V, q⟩ (X.coord V q) h‖ ^ 2 / 2 else 0

private theorem bm_selected (h : RowOf G ⊕ G') :
    BoundedMeasurable (selected X B m V h) := by
  classical
  change BoundedMeasurable (fun q => selected X B m V h q)
  by_cases hh : h ∈ X.rows B m
  · simpa [selected, hh] using
      (((bounded_affineAt X B m V (z := fun q => X.coord V q)
        (bounded_coord X V) h).norm.pow 2).div_const 2)
  · simpa [selected, hh] using (const (Ω := Config G n) (0 : ℝ))

private theorem bm_assignedFine (c : Bool) (A : G' → Option Lattice) :
    BoundedMeasurable (fun q => ∑ e : X.edges B,
      X.within m 5 (X.T.bondPlace e)
        ((X.energyIn B c q V (X.chosen A q)).F e -
          ∑ i, selected X B m V (Sum.inl (i, e)) q)) :=
  BoundedMeasurable.finsetSum Finset.univ fun e _ => bm_within X m 5 _
    ((bm_F X B V c A e).sub
      (BoundedMeasurable.finsetSum Finset.univ fun i _ => bm_selected X B m V (Sum.inl (i,e))))

private theorem bm_assignedBlocks (c : Bool) (A : G' → Option Lattice) :
    BoundedMeasurable (fun q => ∑ Y : B,
      X.within m 5 (X.g.blockPlace (X.T'.lift Y))
        ((X.energyIn B c q V (X.chosen A q)).B Y - selected X B m V (Sum.inr Y) q)) :=
  BoundedMeasurable.finsetSum Finset.univ fun Y _ =>
    bm_within X m 5 _ ((bm_B X B V c A Y).sub (bm_selected X B m V _))

private theorem bm_energyC (c : Bool) (A : G' → Option Lattice) (f : X.T'.bondsIn B) :
    BoundedMeasurable (fun q => (X.energyIn B c q V (X.chosen A q)).C f) := by
  have he : (fun q => (X.energyIn B c q V (X.chosen A q)).C f) =
      (fun _ => (X.energyIn B c (X.parent V) V (X.chosen A (X.parent V))).C f) :=
    funext (energyC_const X B V c A f)
  rw [he]
  exact const _

private theorem bm_energyZ (c : Bool) (A : G' → Option Lattice) (f : X.T'.bondsIn B) :
    BoundedMeasurable (fun q => (X.energyIn B c q V (X.chosen A q)).Z f) := by
  have he : (fun q => (X.energyIn B c q V (X.chosen A q)).Z f) =
      (fun _ => (X.energyIn B c (X.parent V) V (X.chosen A (X.parent V))).Z f) :=
    funext (energyZ_const X B V c A f)
  rw [he]
  exact const _

private theorem bm_energyN (c : Bool) (A : G' → Option Lattice)
    (h : (Fin 2 × X.T'.bondsIn B) ⊕ X.T'.plaquettesIn B) :
    BoundedMeasurable (fun q => (X.energyIn B c q V (X.chosen A q)).N h) := by
  have he : (fun q => (X.energyIn B c q V (X.chosen A q)).N h) =
      (fun _ => (X.energyIn B c (X.parent V) V (X.chosen A (X.parent V))).N h) :=
    funext (energyN_const X B V c A h)
  rw [he]
  exact const _

private theorem bm_assignedBond (c : Bool) (A : G' → Option Lattice) (f : X.T'.bondsIn B) :
    BoundedMeasurable (fun q =>
        (let D := X.energyIn B c q V (X.chosen A q)
         D.C f + D.U f + D.Z f + ∑ i, D.N (Sum.inl (i, f)))) := by
  have hN : BoundedMeasurable (fun q => ∑ i,
      (X.energyIn B c q V (X.chosen A q)).N (Sum.inl (i,f))) :=
    BoundedMeasurable.finsetSum Finset.univ fun i _ => bm_energyN X B V c A (Sum.inl (i,f))
  dsimp only
  exact (((bm_energyC X B V c A f).add (bm_U X B V c A f)).add
    (bm_energyZ X B V c A f)).add hN

private theorem bm_assignedBonds (c : Bool) (A : G' → Option Lattice) :
    BoundedMeasurable (fun q => ∑ f : X.T'.bondsIn B,
      X.within m 5 (X.g.coarsePlace (X.T'.lift f.1.1, f.1.2))
        (let D := X.energyIn B c q V (X.chosen A q)
         D.C f + D.U f + D.Z f + ∑ i, D.N (Sum.inl (i, f)))) :=
  BoundedMeasurable.finsetSum Finset.univ fun f _ => bm_within X m 5 _
    (bm_assignedBond X B V c A f)

private theorem bm_assignedStat :
    BoundedMeasurable (fun q => ∑ h ∈ X.rows B m,
      X.within m 8 (rowPlace X.g X.T X.T' (Sum.map Prod.snd id h))
        (X.rowStat ⟨B, m, V, q⟩ h)) :=
  BoundedMeasurable.finsetSum _ fun h _ => bm_within X m 8 _ (bm_rowStat X B m V h)

theorem bm_assigned (A : G' → Option Lattice) :
    BoundedMeasurable (fun q => X.assigned ⟨B, m, V, q⟩ A) := by
  classical
  let c := decide (hasOutput m)
  have hN : BoundedMeasurable (fun q => ∑ Y : X.T'.plaquettesIn B,
      X.within m 5 (X.g.plaquettePlace (X.T'.lift Y.1))
        ((X.energyIn B c q V (X.chosen A q)).N (Sum.inr Y))) :=
    BoundedMeasurable.finsetSum Finset.univ fun Y _ =>
      bm_within X m 5 _ (bm_energyN X B V c A (Sum.inr Y))
  exact ((((bm_assignedFine X B m V c A).add (bm_assignedBlocks X B m V c A)).add
    (bm_assignedBonds X B m V c A)).add hN).add (bm_assignedStat X B m V)

end SigmaModel.IntegrandBounded





