module

public import SigmaModel.Proofs.Spin.Covariance.NearKernel
public import SigmaModel.Proofs.Spin.Covariance.FoldedLeading

/-! L3673–L3691. One common input square and two restored rows, together
with their auxiliary readouts and the leading kernel comparison. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg ObsTorus SpinContraction SpinSource

/-- The two rows in the common window and their two pushed auxiliary rows. -/
structure NearPairRows {L r : ℕ} [NeZero L] {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (g : StepGrid) (o o' : Lattice)
    (x : spinWindow o r) (y : spinWindow o' r) (p q : Lattice → ℝ) (a B : ℝ) where
  centre : spinWindow o r
  centreProjected : T.proj centre.1 = T.proj o'
  centreDistance : euclNorm (centre.1-o) = T.dist (T.proj o) (T.proj o')
  second : spinWindow o r → ℝ
  secondMass : ∑ v, second v = 1
  secondBudget : ∑ v, Real.exp (a*euclNorm (v.1-centre.1))*|second v| ≤ B
  secondSupport : ∀ v, second v ≠ 0 → euclNorm (v.1-centre.1) ≤ (r:ℝ)/10
  secondRead : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : G → E), (∑ v, second v • f (T.proj v.1)) =
      ∑ v : spinWindow o' r, spinSharp y r q v • f (T.proj v.1)
  fineFirst : (spinAux L r).Grp 0 → ℝ
  fineSecond : (spinAux L r).Grp 0 → ℝ
  fineFirstMass : ∑ v, fineFirst v = 1
  fineSecondMass : ∑ v, fineSecond v = 1
  fineFirstBudget : ∑ v, Real.exp (a*((spinAux L r).per 0).dist (inputLabel g o o) v)*
    |fineFirst v| ≤ B
  fineSecondBudget : ∑ v, Real.exp (a*((spinAux L r).per 0).dist
    (inputLabel g o centre.1) v)*|fineSecond v| ≤ B
  fineFirstRead : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (spinAux L r).Grp 0 → E), (∑ v, fineFirst v • f v) =
      ∑ u : spinWindow o r, spinSharp x r p u • f (inputLabel g o u.1)
  fineSecondRead : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (spinAux L r).Grp 0 → E), (∑ v, fineSecond v • f v) =
      ∑ u : spinWindow o r, second u • f (inputLabel g o u.1)

/-- A common readout is valid for both original companions on the period. -/
theorem near_pair_rows {L r : ℕ} [NeZero L] {G : Type} [AddCommGroup G] [Fintype G]
    (T : Periods G) (g : StepGrid) (o o' : Lattice)
    (x : spinWindow o r) (y : spinWindow o' r) (hx : x.1 = o) (hy : y.1 = o')
    (p q : Lattice → ℝ) (a B : ℝ) (ha : 0 < a)
    (hp : StarLe a o p B) (hq : StarLe a o' q B) (hpm : HasSum p 1) (hqm : HasSum q 1)
    (hr : T.dist (T.proj o) (T.proj o') ≤ (r:ℝ)/2) :
    Nonempty (NearPairRows (L := L) T g o o' x y p q a (1+2*B)) := by
  obtain ⟨z,v,hz,hzd,hv,hvB,hvs,hread⟩ := near_window_row T o o' r hr y hy q a B ha hq hqm
  let U := (spinAux L r).per 0
  let ι := fun u : spinWindow o r => inputLabel (L := L) (r := r) g o u.1
  have hdist (u v : spinWindow o r) : U.dist (ι u) (ι v) ≤ euclNorm (v.1-u.1) := by
    unfold ι inputLabel
    rw [← euclNorm_neg (v.1-u.1),neg_sub]
    exact (dist_sub_le U _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  obtain ⟨P,hP,hPB,hPr⟩ := finite_row_pushforward (spinSharp x r p) ι
    (fun u => euclNorm (u.1-x.1)) (U.dist (ι x)) a (1+2*B)
    (fun u => mul_le_mul_of_nonneg_left (hdist x u) ha.le)
    (sharp_exponential_mass x ha (by rwa [hx]) hpm)
  obtain ⟨Q,hQ,hQB,hQr⟩ := finite_row_pushforward v ι
    (fun u => euclNorm (u.1-z.1)) (U.dist (ι z)) a (1+2*B)
    (fun u => mul_le_mul_of_nonneg_left (hdist z u) ha.le) hvB
  refine ⟨⟨z,hz,hzd,v,hv,hvB,hvs,hread,P,Q,hP.trans (SpinLinearBounds.sharp_mass x r hpm),
    hQ.trans hv,?_,hQB,hPr,hQr⟩⟩
  simpa [ι,hx] using hPB

end SigmaModel.SpinCovarianceProof
