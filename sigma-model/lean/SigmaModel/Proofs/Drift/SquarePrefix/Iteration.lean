module

public import SigmaModel.Defs.Observations

/-! Reassociate the iterated observations of L327–332 and L762–772 for SquarePrefix. -/

public section

namespace SigmaModel.SquarePrefix

private theorem obsSide_shift (L w j : ℕ) :
    obsSide L (L * w) j = obsSide L w (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [obsSide, ih]

private theorem obsStep_heq {n L a a' : ℕ} [NeZero L] [NeZero a] [NeZero a']
    (φ : ℝ → ℝ) (b : ℝ) (h : a = a')
    (f : Config (Site (L * a) (L * a)) n → ℝ)
    (f' : Config (Site (L * a') (L * a')) n → ℝ) (hf : HEq f f') :
    HEq (obsStep φ L a b f) (obsStep φ L a' b f') := by
  subst a'
  cases hf
  rfl

/-- Performing the last observation after the first `j` gives the same literal iteration. -/
theorem obsIter_last {n L w : ℕ} [NeZero L] [NeZero w] (φ : ℝ → ℝ)
    (j : ℕ) (b : ℕ → ℝ)
    (f : Config (Site (obsSide L (L * w) j) (obsSide L (L * w) j)) n → ℝ)
    (f' : Config (Site (obsSide L w (j + 1)) (obsSide L w (j + 1))) n → ℝ)
    (hf : HEq f f') :
    obsStep φ L w (b j) (obsIter φ L (L * w) j b f) =
      obsIter φ L w (j + 1) b f' := by
  induction j generalizing b with
  | zero =>
    cases hf
    rfl
  | succ j ih =>
    simp only [obsIter]
    exact ih (fun i => b (i + 1)) _ _
      (obsStep_heq φ (b 0) (obsSide_shift L w j) _ _ hf)

end SigmaModel.SquarePrefix
