module

public import SigmaModel.Proofs.Exp.ReferenceWindows.Precision
public import SigmaModel.Proofs.Exp.ReferenceWindows.PrecisionSupport

/-! Equality of cut precision entries on a common lift (paper L1505, L2112). -/

public section

open scoped Matrix Classical

namespace SigmaModel.TorusWeightsProof

open ExpReferenceWindows

/-- The cut precision agrees with its periodization whenever the displacement plus the support
radius excludes every competing lift. -/
theorem prec_project {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : Periods.IsCoarse X.g X.T X.T') {ε : EdgeCoef}
    (hroot : X.O.root = edgeKer ε) (ha : X.O.avg = X.g.avg)
    (habs : ObsFold.AbsBound X.O.root) {p : ℝ} (hT : X.T.Long p)
    {x y : Lattice} (hxy : euclNorm (x - y) + (2 * cutRange X.M + 4 * X.g.side + 4 : ℝ) < p) :
    X.prec (X.T.proj x) (X.T.proj y) = X.cutO.gram unitStep X.S.c₀ x y := by
  classical
  let A := X.cutO.gram unitStep X.S.c₀
  have hf := fold_cut_gram X.T X.T' hg hc (s := cutRange X.M) (c₀ := X.S.c₀) hroot ha habs
  change X.ker.gram X.T.step X.S.c₀ _ _ = A x y
  rw [show X.ker = (X.O.cut X.g (cutRange X.M)).fold X.T X.T' from rfl, ← hf]
  obtain ⟨Y, hY⟩ := lift_eq_add_grid hc x
  let a := X.g.mat *ᵥ Y
  have hp : X.T.proj a = 0 := by
    have h := congrArg X.T.proj hY
    rw [X.T.proj_lift, map_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  let y' : {z : Lattice // X.T.proj z = X.T.proj y} :=
    ⟨y + a, by simp [hp]⟩
  change (∑' z : {z : Lattice // X.T.proj z = X.T.proj y}, A (X.T.lift (X.T.proj x)) z.val) =
    A x y
  rw [hY, tsum_eq_single y']
  · exact cut_gram_translate hroot ha Y x y
  · intro z hne
    by_contra hn
    have hq := cut_gram_support hg (Nat.cast_nonneg (cutRange X.M)) ha hn
    have hdist := ObsTorus.euclNorm_add_le (-(x + a - z.val)) (x - y)
    rw [ObsTorus.euclNorm_neg, show -(x + a - z.val) + (x - y) = z.val - y'.val by
      dsimp [y']; abel] at hdist
    exact hne (Subtype.ext (eq_of_proj_eq X.T hT (z.property.trans y'.property.symm)
      (hdist.trans_lt (by linarith))))

end SigmaModel.TorusWeightsProof
