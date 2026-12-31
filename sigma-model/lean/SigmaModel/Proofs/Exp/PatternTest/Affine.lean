module

public import SigmaModel.Statements.Exp.ProductStages

/-!
# The affine reciprocal in FixedPatternTestBound (L1433, L1494–L1499)

At fixed finite volume the inverse of the affine half-square factor is continuous and
bounded on the compact space of spin configurations.
-/

public section

namespace SigmaModel.FixedPatternTestBound

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private theorem continuous_coord (V : Config G' n) (x : G) :
    Continuous (fun q : Config G n => X.coord V q x) := by
  have h : Continuous (fun q : Config G n => (q x : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply x)
  unfold StepOn.coord tang
  have hi : Continuous (fun q : Config G n => inner ℝ (X.parent V x : Amb n) (q x)) :=
    continuous_const.inner h
  exact h.sub (hi.smul continuous_const)

private theorem continuous_chartCut (V : Config G' n) (x : G) :
    Continuous (fun q : Config G n => X.cutA (X.turnSq V q x)) := by
  have h : Continuous (fun q : Config G n => (q x : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply x)
  unfold StepOn.cutA StepOn.turnSq Bg.descendingCutoff
  exact continuous_const.sub (Real.smoothTransition.continuous.comp
    ((((h.sub continuous_const).norm.pow 2).sub continuous_const).div_const _))

private theorem continuous_affineAt (B : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) (h : RowOf G ⊕ G') :
    Continuous (fun q : Config G n =>
      X.affineAt ⟨B, m, V, q⟩ (X.coord V q) h) := by
  change Continuous (fun q =>
    (∑ x ∈ X.free B m, X.rowK h x • X.coord V q x) +
      (X.phys B (X.parent V) V h +
        ∑ x ∈ X.fixed B m, (X.rowK h x * X.cutA (X.turnSq V q x)) • X.coord V q x))
  apply Continuous.add
  · exact continuous_finsetSum _ fun x _ => (continuous_coord X V x).const_smul (X.rowK h x)
  · exact continuous_const.add (continuous_finsetSum _ fun x _ =>
      ((continuous_chartCut X V x).const_mul (X.rowK h x)).smul (continuous_coord X V x))

private theorem continuous_affineFactor (B : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) :
    Continuous (fun q : Config G n => X.freeAffineFactor ⟨B, m, V, q⟩) := by
  unfold StepOn.freeAffineFactor
  exact RCLike.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul (continuous_finsetSum (X.rows B m) fun h _ =>
      (continuous_affineAt X B m V h).norm.pow 2)))

/-- The reciprocal of the selected Gaussian factor is bounded and measurable. -/
theorem affineInverse [Fintype G] (B : Finset G') (m : Finset (Mark G G'))
    (V : Config G' n) :
    Measurable (fun q : Config G n => (X.freeAffineFactor ⟨B, m, V, q⟩)⁻¹) ∧
      ∃ C : ℝ, ∀ q, ‖(X.freeAffineFactor ⟨B, m, V, q⟩)⁻¹‖ ≤ C := by
  have hc := (continuous_affineFactor X B m V).inv₀ (fun q => by
    unfold StepOn.freeAffineFactor
    exact RCLike.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.measurable, C, fun q => hC q (Set.mem_univ q)⟩

end SigmaModel.FixedPatternTestBound
