module

public import SigmaModel.Proofs.Stable.Collision.Operators

/-!
# Undoing the deformation

`RotorUndoDeformation.Stmt` at L6438. Apply the inverse exponential on the space
of polynomials of uniformly bounded degree.
-/

public section

open MvPolynomial

namespace SigmaModel

open RotorCollision

theorem RotorUndoDeformation.proof : RotorUndoDeformation.Stmt := by
  intro d V _ g N δ t F x c hF h
  let D := g.deformationOp d δ t
  let f : RotorPoly V d := g.deformation N δ t
  let q (k : ℕ) : RotorPoly V d := c k • (f.translate (x k))
  have hD := deformationOp_mem g d δ t
  have hlow : Lowers D := quadratic_lowers hD
  have hq (k : ℕ) : (q k).totalDegree ≤ f.totalDegree := by
    refine (totalDegree_smul_le _ _).trans ?_
    rw [← affineSubstitution_one]
    exact affineSubstitution_degree _ _ _
  have hm := CoeffTendsto.degree_le (p := q) (q := F) h _ hq
  let P := rotorExpNeg (-D) F
  have hinv : rotorExpNeg D P = F := expNeg_inverse hlow F
  have hnP : P ≠ 0 := by
    intro hz
    apply hF
    rw [← hinv, hz]
    simp [rotorExpNeg]
  have hconst : Filter.Tendsto (fun _ : ℕ => (-1 : ℝ)) Filter.atTop (nhds (-1)) :=
    tendsto_const_nhds
  have hlim := coeffTendsto_expNeg_smul hD (p := q) h hconst _ hq hm
  have he (k : ℕ) : rotorExpNeg (-D) (q k) =
      c k • (rotorProduct N : RotorPoly V d).translate (x k) := by
    rw [expNeg_smul_input hlow.neg, ← affineSubstitution_one, ← affineSubstitution_one]
    congr 1
    have hc : Commute (affineSubstitution (x k) 1).toLinearMap D := by
      show SemiconjBy _ D D
      simpa only [one_pow, one_smul] using affineSubstitution_quadratic (x k) 1 hD
    have hc' := expNeg_semiconj hlow.neg hc.neg_right (g.deformation N δ t)
      (affineSubstitution_degree (x k) 1 _)
    change affineSubstitution (x k) 1 (rotorExpNeg (-D) f) =
      rotorExpNeg (-D) (affineSubstitution (x k) 1 f) at hc'
    rw [← hc']
    have hi := expNeg_inverse hlow.neg (rotorProduct N)
    rw [neg_neg] at hi
    exact congrArg (affineSubstitution (x k) 1) hi
  refine ⟨P, hnP, hinv.symm, ?_⟩
  intro a
  have ha := hlim a
  change Filter.Tendsto (fun k => (rotorExpNeg ((-1 : ℝ) • D) (q k)).coeff a)
    Filter.atTop (nhds ((rotorExpNeg ((-1 : ℝ) • D) F).coeff a)) at ha
  have hneg : (-1 : ℝ) • D = -D := neg_one_smul ℝ D
  simpa only [hneg, he] using ha

end SigmaModel
