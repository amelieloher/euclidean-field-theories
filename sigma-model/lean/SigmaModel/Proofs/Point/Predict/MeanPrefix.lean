module

public import SigmaModel.Proofs.Point.Patch.Geometry
public import SigmaModel.Proofs.Point.Patch.Prefix

/-! Prefix reindexing of forward predictions for PointPredictionMean, L7611–L7615,
L7684–L7689. The sides coincide through the prediction depth. -/

public section

namespace SigmaModel.PointPredictAux

open MeasureTheory PointPatch

theorem prefix_side_eq {L t j J : ℕ} (hj : j ≤ J) {i : ℕ} (hi : i ≤ j) :
    towerSide L t J i = towerSide L (L^(J-j)*t) j i := by
  unfold towerSide
  rw [← mul_assoc, ← pow_add]
  congr 2
  omega

private theorem prefix_side_le {L t j J : ℕ} (hL : 1 ≤ L) (hj : j ≤ J) (i : ℕ) :
    towerSide L t J i ≤ towerSide L (L^(J-j)*t) j i := by
  by_cases hi : i ≤ j
  · exact (prefix_side_eq hj hi).le
  · unfold towerSide
    rw [← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hL (by omega))

private theorem embed_proj_eq {a c : ℕ} [NeZero a] (he : a = c) (z : Lattice) :
    squareEmbed he.le ((Periods.square a a).proj z) = (Periods.square c c).proj z := by
  subst c
  apply Prod.ext <;> simp [squareEmbed]

private theorem embed_child_eq {a c a' c' : ℕ} [NeZero a] [NeZero c]
    (ha : a = a') (hc : c = c') (g : StepGrid) (z : Site c c) (k : g.block) :
    squareEmbed ha.le ((Periods.square a a).siteOf g (Periods.square c c) z k) =
      (Periods.square a' a').siteOf g (Periods.square c' c') (squareEmbed hc.le z) k := by
  subst a'; subst c'
  have hid (x : Site a a) : squareEmbed (le_refl a) x = x := by
    apply Prod.ext <;> simp [squareEmbed]
  have hid' (x : Site c c) : squareEmbed (le_refl c) x = x := by
    apply Prod.ext <;> simp [squareEmbed]
  rw [hid, hid']

/-- The identity of the prefix is realized by embeddings, even at levels past j. -/
noncomputable def prefix_embedding {L t j J : ℕ} [NeZero L] [NeZero t]
    (hj : j ≤ J) (g : ℕ → StepGrid) :
    BlockEmbedding
      (rectChain (towerSide L (L^(J-j)*t) j) (towerSide L (L^(J-j)*t) j))
      (rectChain (towerSide L t J) (towerSide L t J)) g j := by
  let : NeZero (L^(J-j)*t) := ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne t)⟩
  refine ⟨fun i => squareEmbed (prefix_side_le (NeZero.pos L) hj i), ?_⟩
  intro i hi z k
  exact embed_child_eq (prefix_side_eq hj hi.le) (prefix_side_eq hj (by omega)) (g i) z k

theorem pointPred_prefix {n l L t j J : ℕ} [NeZero L] [NeZero t]
    (hn : 2 ≤ n) (hj : j ≤ J) {g : ℕ → StepGrid} {b : ℕ → ℝ} {Ag : ℕ → ℝ}
    (hr : ∀ i < j, (g i).IsRegular Ag ∧ 0 < b i)
    (D : SpinPredictionData n l g b 0) (β B : ℝ) (x : Lattice)
    (hD : Continuous (fun q : Config (spinPredWindow g b 0 j x) n =>
      D.test j x (Bg.ambientConfig q))) :
    let Y := rectChain (towerSide L t J) (towerSide L t J)
    let X := rectChain (towerSide L (L^(J-j)*t) j) (towerSide L (L^(J-j)*t) j)
    ∀ q : Config (X.Grp 0) n,
      pointPred X D β B j x q =
        pointPred Y D β B j x
          (fun z => q (squareEmbed (prefix_side_eq hj (Nat.zero_le j)).le z)) := by
  intro Y X q
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let E := prefix_embedding (L := L) (t := t) hj g
  have heval (v : Config (X.Grp j) n) :
      D.eval (X.per j) j x v = D.eval (Y.per j) j x (fun z => v (E.site j z)) := by
    unfold SpinPredictionData.eval
    congr 1
    funext z
    change (v ((X.per j).proj z.1) : Amb n) = (v (E.site j ((Y.per j).proj z.1)) : Amb n)
    rw [show E.site j ((Y.per j).proj z.1) = (X.per j).proj z.1 from
      embed_proj_eq (prefix_side_eq hj le_rfl) z.1]
  unfold pointPred
  congr 1
  apply congrArg (WithLp.toLp 2)
  funext I
  simp_rw [heval]
  exact terminal_hat_restriction X Y g b E Ag hn hr q
    (fun v => D.eval (Y.per j) j x v I)
    ((PiLp.continuous_apply 2 _ I).comp
      (hD.comp (continuous_pi fun k => continuous_apply ((Y.per j).proj k.1)))).measurable

theorem squareEmbed_toTorus {a c : ℕ} [NeZero a] (he : a = c) (z : Site 0 0) :
    squareEmbed he.le (toTorus a z) = toTorus c z := by
  subst c
  apply Prod.ext <;> simp [squareEmbed]

end SigmaModel.PointPredictAux
