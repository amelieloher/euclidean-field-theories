module

public import SigmaModel.Proofs.Exp.WeightFactor.Root
public import SigmaModel.Proofs.Exp.WeightFactor.ProductSeries

/-! # Kinetic tail comparison for WeightFactorContinuity (L7071–L7078) -/

public section

namespace SigmaModel.WeightFactor

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

private theorem diff_bound {G : Type} [AddCommGroup G] (T : Periods G)
    (q : Config G n) (e : EdgeOf G) : ‖T.diff q e‖ ≤ 2 := by
  unfold Periods.diff
  exact (norm_sub_le _ _).trans (by simp; norm_num)

private theorem inner_diff_bound {G : Type} [AddCommGroup G] (T : Periods G)
    (q : Config G n) (e f : EdgeOf G) :
    |inner ℝ (T.diff q e) (T.diff q f)| ≤ 4 := by
  exact (abs_real_inner_le_norm _ _).trans (by
    have h := mul_le_mul (diff_bound T q e) (diff_bound T q f) (norm_nonneg _) (by norm_num)
    norm_num at h
    exact h)

open Classical in
private noncomputable def inputTest (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (P : Finset G') (e : EdgeOf G) (f : EdgeOf Lattice × EdgeOf Lattice) : ℝ :=
  let e₀ : EdgeOf Lattice := (X.T.lift e.1, e.2)
  if blocksOf X.g X.T X.T' ((bondPathSites e₀ f.1 ∪ bondPathSites e₀ f.2).image X.T.proj) = P ∧
      ¬ (placeDist (edgePlace e₀) (edgePlace f.1) ≤ cutRange X.M ∧
        placeDist (edgePlace e₀) (edgePlace f.2) ≤ cutRange X.M) then
    inner ℝ (X.T.diff s.q (X.T.projEdge f.1)) (X.T.diff s.q (X.T.projEdge f.2))
  else 0

open Classical in
private noncomputable def outputTest (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (P : Finset G') (e : EdgeOf G') (f : EdgeOf Lattice × EdgeOf Lattice) : ℝ :=
  let e₀ : EdgeOf Lattice := (X.T'.lift e.1, e.2)
  if (bondPathSites e₀ f.1 ∪ bondPathSites e₀ f.2).image X.T'.proj = P ∧
      ¬ (placeDist (X.g.coarsePlace e₀) (X.g.coarsePlace f.1) ≤ cutRange X.M ∧
        placeDist (X.g.coarsePlace e₀) (X.g.coarsePlace f.2) ≤ cutRange X.M) then
    inner ℝ (X.T'.diff s.V (X.T'.projEdge f.1)) (X.T'.diff s.V (X.T'.projEdge f.2))
  else 0

private theorem inputTest_bound (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (P : Finset G') (e : EdgeOf G) (f : EdgeOf Lattice × EdgeOf Lattice) :
    |inputTest X s P e f| ≤ 4 := by
  unfold inputTest
  dsimp only
  split
  · exact inner_diff_bound _ _ _ _
  · norm_num

private theorem outputTest_bound (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (P : Finset G') (e : EdgeOf G') (f : EdgeOf Lattice × EdgeOf Lattice) :
    |outputTest X s P e f| ≤ 4 := by
  unfold outputTest
  dsimp only
  split
  · exact inner_diff_bound _ _ _ _
  · norm_num

private theorem tailInSummand_eq (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (P : Finset G') (e : EdgeOf G) (f : EdgeOf Lattice × EdgeOf Lattice) :
    X.tailInSummand s P e f =
      X.O.root (X.T.lift e.1, e.2) f.1 * X.O.root (X.T.lift e.1,e.2) f.2 *
        inputTest X s P e f := by
  unfold StepOn.tailInSummand inputTest
  dsimp only
  split <;> simp [*]

private theorem tailOutSummand_eq (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (P : Finset G') (e : EdgeOf G') (f : EdgeOf Lattice × EdgeOf Lattice) :
    X.tailOutSummand s P e f =
      X.O.root' (X.T'.lift e.1, e.2) f.1 * X.O.root' (X.T'.lift e.1,e.2) f.2 *
        outputTest X s P e f := by
  unfold StepOn.tailOutSummand outputTest
  dsimp only
  split <;> simp [*]

/-- The fixed physical-spin tail series changes by at most the root-row perturbation. -/
theorem tailIn_row_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') (P : Finset G') (e : EdgeOf G) {B t : ℝ}
    (hf : Summable (fun f => |X.O.root (X.T.lift e.1, e.2) f|))
    (hg : Summable (fun f => |Y.O.root (X.T.lift e.1, e.2) f|))
    (hfB : (∑' f, |X.O.root (X.T.lift e.1,e.2) f|) ≤ B)
    (hgB : (∑' f, |Y.O.root (X.T.lift e.1,e.2) f|) ≤ B)
    (ht : (∑' f, |X.O.root (X.T.lift e.1,e.2) f - Y.O.root (X.T.lift e.1,e.2) f|) ≤ t) :
    |(∑' f, X.tailInSummand s P e f) - (∑' f, Y.tailInSummand s P e f)| ≤ 8 * B * t := by
  have htest : inputTest Y s P e = inputTest X s P e := by rw [h.same]; rfl
  have hT : Y.T = X.T := by rw [h.same]
  simp_rw [tailInSummand_eq, htest, hT]
  have hq := quadratic_series_difference hf hg hfB hgB ht (by norm_num : 0 ≤ (4 : ℝ))
    (inputTest X s P e) (inputTest_bound X s P e)
  norm_num at hq
  exact hq

/-- The corresponding comparison for the output roots. -/
theorem tailOut_row_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') (P : Finset G') (e : EdgeOf G') {B t : ℝ}
    (hf : Summable (fun f => |X.O.root' (X.T'.lift e.1, e.2) f|))
    (hg : Summable (fun f => |Y.O.root' (X.T'.lift e.1, e.2) f|))
    (hfB : (∑' f, |X.O.root' (X.T'.lift e.1,e.2) f|) ≤ B)
    (hgB : (∑' f, |Y.O.root' (X.T'.lift e.1,e.2) f|) ≤ B)
    (ht : (∑' f, |X.O.root' (X.T'.lift e.1,e.2) f - Y.O.root' (X.T'.lift e.1,e.2) f|) ≤ t) :
    |(∑' f, X.tailOutSummand s P e f) - (∑' f, Y.tailOutSummand s P e f)| ≤ 8 * B * t := by
  have htest : outputTest Y s P e = outputTest X s P e := by rw [h.same]; rfl
  have hT : Y.T' = X.T' := by rw [h.same]
  simp_rw [tailOutSummand_eq, htest, hT]
  have hq := quadratic_series_difference hf hg hfB hgB ht (by norm_num : 0 ≤ (4 : ℝ))
    (outputTest X s P e) (outputTest_bound X s P e)
  norm_num at hq
  exact hq

open Classical in
/-- Summing the fixed physical-spin tail rows preserves their quantitative modulus. -/
theorem tailIn_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') (P : Finset G') (o : G') {B t : ℝ}
    (hrow : ∀ e : EdgeOf G, |(∑' f, X.tailInSummand s P e f) -
      (∑' f, Y.tailInSummand s P e f)| ≤ 8 * B * t) :
    |X.tailIn s o P - Y.tailIn s o P| ≤
      (∑ e ∈ X.edges s.B,
        |endWeight X.g X.T X.T' e o * (X.T.mask X.S.rStar X.u s.q e / 2)|) * (8 * B * t) := by
  have hE : Y.edges s.B = X.edges s.B := by rw [h.same]; rfl
  have hw (e : EdgeOf G) :
      endWeight Y.g Y.T Y.T' e o * (Y.T.mask Y.S.rStar Y.u s.q e / 2) =
      endWeight X.g X.T X.T' e o * (X.T.mask X.S.rStar X.u s.q e / 2) := by
    rw [← h.rStar]
    rw [h.same]
  unfold StepOn.tailIn
  simp only [hE, hw]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro e _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hrow e) (abs_nonneg _)

open Classical in
/-- The output mask also agrees, including on marked outputs. -/
theorem tailOut_difference {X Y : StepOn 𝕜 n G G'} (h : Common X Y)
    (s : StepState n G G') (P : Finset G') (o : G') {B t : ℝ}
    (hrow : ∀ e : EdgeOf G', |(∑' f, X.tailOutSummand s P e f) -
      (∑' f, Y.tailOutSummand s P e f)| ≤ 8 * B * t) :
    |X.tailOut s o P - Y.tailOut s o P| ≤
      (∑ e ∈ X.T'.bondsIn s.B, |coarseEndWeight X.T' e o *
        ((if hasOutput s.m then X.T'.mask X.S.rStar X.u' s.V e else 1) / 2)|) * (8 * B * t) := by
  have hE : Y.T'.bondsIn s.B = X.T'.bondsIn s.B := by rw [h.same]
  have hw (e : EdgeOf G') :
      coarseEndWeight Y.T' e o *
        ((if hasOutput s.m then Y.T'.mask Y.S.rStar Y.u' s.V e else 1) / 2) =
      coarseEndWeight X.T' e o *
        ((if hasOutput s.m then X.T'.mask X.S.rStar X.u' s.V e else 1) / 2) := by
    rw [← h.rStar]
    rw [h.same]
  unfold StepOn.tailOut
  simp only [hE, hw]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro e _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hrow e) (abs_nonneg _)

end SigmaModel.WeightFactor
