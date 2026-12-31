module

public import SigmaModel.Proofs.Exp.IntegralBase.IncomingMeas
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! Measurability of kinetic tails and incoming polynomials, L1463–L1468. -/

public section

namespace SigmaModel.IntegralBase.MeasFields

open MeasureTheory
open scoped Matrix

variable {Ω 𝕜 : Type} [MeasurableSpace Ω] [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (V : Ω → Config G' n) (q : Ω → Config G n) (hV : Measurable V) (hq : Measurable q)
    (B : Finset G') (m : Finset (Mark G G'))

@[expose] def state' (z : Ω) : StepState n G G' := ⟨B,m,V z,q z⟩

include hq in
theorem tailInSummand (P : Finset G') (e : EdgeOf G) (f : EdgeOf Lattice × EdgeOf Lattice) :
    Measurable fun z => X.tailInSummand (state' V q B m z) P e f := by
  classical
  dsimp only [StepOn.tailInSummand,state']
  split
  · exact (measurable_const (a := X.O.root (X.T.lift e.1,e.2) f.1 *
        X.O.root (X.T.lift e.1,e.2) f.2)).mul
      ((fine_diff X q hq (X.T.projEdge f.1)).inner (𝕜 := ℝ)
        (fine_diff X q hq (X.T.projEdge f.2)))
  · exact measurable_const

include hV in
theorem tailOutSummand (P : Finset G') (e : EdgeOf G')
    (f : EdgeOf Lattice × EdgeOf Lattice) :
    Measurable fun z => X.tailOutSummand (state' V q B m z) P e f := by
  classical
  dsimp only [StepOn.tailOutSummand,state']
  split
  · exact (measurable_const (a := X.O.root' (X.T'.lift e.1,e.2) f.1 *
        X.O.root' (X.T'.lift e.1,e.2) f.2)).mul
      ((coarse_diff X V hV (X.T'.projEdge f.1)).inner (𝕜 := ℝ)
        (coarse_diff X V hV (X.T'.projEdge f.2)))
  · exact measurable_const

include hq in
theorem tailIn (o : G') (P : Finset G') :
    Measurable fun z => X.tailIn (state' V q B m z) o P := by
  classical
  dsimp only [StepOn.tailIn,state']
  apply Finset.measurable_sum
  intro e he
  exact ((measurable_const (a := endWeight X.g X.T X.T' e o)).mul
    ((mask X.T X.S.rStar X.u q hq e).div_const _)).mul
    (Measurable.tsum fun f => tailInSummand X V q hq B m P e f)

include hV in
theorem tailOut (o : G') (P : Finset G') :
    Measurable fun z => X.tailOut (state' V q B m z) o P := by
  classical
  dsimp only [StepOn.tailOut,state']
  apply Finset.measurable_sum
  intro e he
  have hm : Measurable fun z => if hasOutput m then X.T'.mask X.S.rStar X.u' (V z) e else 1 := by
    by_cases hm : hasOutput m
    · simpa [hm] using mask X.T' X.S.rStar X.u' V hV e
    · simp [hm]
  exact ((measurable_const (a := coarseEndWeight X.T' e o)).mul (hm.div_const _)).mul
    (Measurable.tsum fun f => tailOutSummand X V q hV B m P e f)

include hq in
private theorem tangAtMeas (o x : Site 0 0) :
    Measurable fun z => tangAt (X.T.extend (q z)) o x := by
  unfold tangAt tang Periods.extend
  exact (input q hq _).sub
    (((input q hq _).inner (𝕜 := ℝ) (input q hq _)).smul (input q hq _))

include hq in
private theorem polyTermMeas {d : ℕ} (r : Fin d → Site 0 0 × Site 0 0) (o : Site 0 0) :
    Measurable fun z => polyTermOn X.sym r o (X.T.extend (q z)) := by
  classical
  unfold polyTermOn
  have h1 : Measurable fun z => (∑ g ∈ X.sym, ∏ i, inner ℝ
      (tangAt (X.T.extend (q z)) o (o+sqMap g (r i).1))
      (tangAt (X.T.extend (q z)) o (o+sqMap g (r i).2))) / X.sym.card :=
    (Finset.measurable_sum _ fun g _ => Finset.measurable_prod _ fun i _ =>
      (tangAtMeas X q hq o _).inner (𝕜 := ℝ) (tangAtMeas X q hq o _)).div_const _
  apply h1.sub
  by_cases hd : d = 1
  · simp only [ite_eq_left hd]
    apply (measurable_const (a := ∑ i, dispInner (r i).1 (r i).2)).mul
    unfold unitSquare
    exact (Finset.measurable_sum _ fun i _ =>
      ((tangAtMeas X q hq o _).norm.pow_const 2).add
      ((tangAtMeas X q hq o _).norm.pow_const 2)).div_const _
  · simp [hd]

include hq in
theorem polyExp (hu : 0 < X.u) (j : ℕ) (o : G') (P : Finset G') :
    Measurable fun z => X.polyExp (state' V q B m z) j o P := by
  classical
  let : Countable (Site 0 0) := inferInstanceAs (Countable (ℤ × ℤ))
  dsimp only [StepOn.polyExp,state']
  apply Measurable.neg
  apply Finset.measurable_sum
  intro h hh
  apply (measurable_const (a := X.b^((h.2 : ℤ)-h.1))).mul
  apply Finset.measurable_sum
  intro x hx
  apply Measurable.tsum
  intro r
  by_cases hP : blocksOf X.g X.T X.T' (X.T.sites (X.polyEdges r x)) = P
  · simp only [ite_eq_left hP]
    exact ((measurable_const (a := X.poly h.1 h.2 r)).mul
      (graph_mask_measurable X V q hq B m hu _)).mul (polyTermMeas X q hq r _)
  · simp [hP]

end SigmaModel.IntegralBase.MeasFields

