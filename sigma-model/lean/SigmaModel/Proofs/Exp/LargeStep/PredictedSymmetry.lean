module

public import SigmaModel.Proofs.Exp.LargeStep.AffineSymmetry
public import SigmaModel.Proofs.Exp.LargeStep.MeanSymmetry
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Reflection of the predicted spins (Margins, L1390–L1405)
-/

public section

namespace SigmaModel.Margins

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem dist_turn (x y : G) :
    X.T.dist (siteTurn X x) (siteTurn X y) = X.T.dist x y := by
  obtain ⟨z,hz,hd⟩ := ObsTorus.exists_shortest X.T x y
  obtain ⟨w,hw,he⟩ := ObsTorus.exists_shortest X.T (siteTurn X x) (siteTurn X y)
  have hdiff : siteTurn X y - siteTurn X x = -(y - x) := by
    change (X.T.proj X.g.twiceCentre - y) - (X.T.proj X.g.twiceCentre - x) = _
    abel
  apply le_antisymm
  · rw [← hd, ← ObsTorus.euclNorm_neg]
    exact ObsTorus.dist_le X.T (by rw [map_neg,hz,hdiff])
  · rw [← he, ← ObsTorus.euclNorm_neg]
    apply ObsTorus.dist_le X.T
    rw [map_neg, hw, hdiff, neg_neg]

theorem predicted_turn {A : ℕ → ℝ} (hg : X.g.IsRegular A)
    (hc : X.T.IsCoarse X.g X.T') {β β' : EdgeCoef}
    (hO : X.O.root = edgeKer β) (hO' : X.O.root' = edgeKer β')
    (hβ : β.IsTurnInvariant) (hβ' : β'.IsTurnInvariant) (ha : X.O.avg = X.g.avg)
    (hM : X.O.IsCovariant X.g) (hex : X.O.IsExact unitStep unitStep X.S.c₀)
    (s : StepState n G G') (x : G) :
    (reflected X).predicted (turnState X s) (siteTurn X x) = X.predicted s x := by
  classical
  let Y := reflected X
  let t := turnState X s
  let ef := finsetEquiv (siteTurn X) (free_turn X hg.lawful hc s)
  let er := finsetEquiv (rowTurn X) (rows_turn X hg.lawful hc s)
  have hfree : Y.free t.B t.m = (X.free s.B s.m).map (siteTurn X).toEmbedding := by
    ext y
    obtain ⟨z,rfl⟩ := (siteTurn X).surjective y
    simpa using free_turn X hg.lawful hc s z
  have hcov (a b : G) : Y.covK t.B t.m (siteTurn X a) (siteTurn X b) =
      X.covK s.B s.m a b := by
    unfold StepOn.covK
    rw [hfree]
    exact windowCov_turn X.prec Y.prec X.T.dist _ _ _ _ _ (siteTurn X)
      (prec_turn X hO hβ hg ha) (dist_turn X)
  unfold StepOn.predicted
  rw [reflect_parent X hg.lawful]
  congr 1
  unfold StepOn.mu
  by_cases hx : x ∈ X.free s.B s.m
  · have hx' := (free_turn X hg.lawful hc s x).2 hx
    rw [dite_eq_left hx', dite_eq_left hx]
    change tangentMean (Y.matD t.B t.m) (Y.matC t.B t.m) (fun y => Y.parent t.V y)
      (fun r => Y.affine t r) (ef ⟨x,hx⟩) =
      tangentMean (X.matD s.B s.m) (X.matC s.B s.m) (fun y => X.parent s.V y)
        (fun r => X.affine s r) ⟨x,hx⟩
    apply tangentMean_turn ef er
      (X.matD s.B s.m) (Y.matD t.B t.m) (X.matC s.B s.m) (Y.matC t.B t.m)
      (fun y => X.parent s.V y) (fun y => Y.parent t.V y)
      (fun r => X.affine s r) (fun r => Y.affine t r) (fun r => rowSign (r : RowOf G ⊕ G'))
    · intro r y
      exact rowK_sign X hg hO hβ ha r y
    · intro a b
      exact hcov a b
    · intro y
      exact reflect_parent X hg.lawful s y
    · intro r
      exact affine_turn X hg hc hO hO' hβ hβ' ha hM hex s r
    · intro r
      exact rowSign_sq (r : RowOf G ⊕ G')
  · have hx' : siteTurn X x ∉ Y.free t.B t.m := fun h =>
      hx ((free_turn X hg.lawful hc s x).1 h)
    rw [dite_eq_right hx', dite_eq_right hx]

end SigmaModel.Margins
