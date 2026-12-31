module

public import SigmaModel.Proofs.Grad.ProjectionVariance.Gradient
public import SigmaModel.Proofs.Compact.LocalCentres.Decay

/-!
# Weighted fine gradient of the history mean

P2:L3837–3846. Restrict the block bound for the history mean to the fine
field, and sum the deletion terms using the farthest distance of each word.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist
open SigmaModel.GradProjectionVariance

namespace SigmaModel.DelReverseResidualBias

private theorem farthest_triangle {R : ℕ} (S : Finset (Site R R)) (o y : Site R R) :
    S.sup (siteDist o) ≤ siteDist o y + S.sup (siteDist y) := by
  refine Finset.sup_le fun z hz => ?_
  exact (CompactLocalCentres.siteDist_triangle o y z).trans
    (Nat.add_le_add_left (Finset.le_sup (f := siteDist y) hz) _)

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
/-- Changing the centre of a removal weight consumes the exponential weight on the
distance between centres. A separate rate on the words allows the centre sum to converge. -/
theorem change_removal_centre (p : StepData X Y (Site R R) J n) {u u₀ : ℝ}
    (hu : 0 ≤ u) (hu₀ : u ≤ u₀) (o y : Site R R) (w : p.Word) :
    Real.exp (-u₀ * siteDist o y) * spatialWeight p y u₀ w ≤
      Real.exp (-(u₀ - u) * siteDist o y) * spatialWeight p o u w := by
  unfold spatialWeight
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left
    (show (↑(w.sites.sup (siteDist o)) : ℝ) ≤
        (siteDist o y : ℝ) + ↑(w.sites.sup (siteDist y)) by
      exact_mod_cast farthest_triangle w.sites o y) hu
  have h' := mul_le_mul_of_nonneg_right hu₀
    (show 0 ≤ (↑(w.sites.sup (siteDist y)) : ℝ) by positivity)
  linarith

/-- The pointwise block estimate for the derivative restricted to the fine spins. -/
theorem fine_block_sq_le (p : StepData X Y (Site R R) J n) {f : Config X n → ℂ}
    {r : State X Y n} (hr : r ∈ p.chart) (hopen : IsOpen p.chart)
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (historyMean p f ∘ splitState))
      (ambientChart (splitState ⁻¹' p.chart))) (y : Site R R) :
    (∑ x, if p.block x = y then complexSiteSq (fun q => historyMean p f (q, r.2)) r.1 x
      else 0) ≤ gradBlockSq p (historyMean p f) r y := by
  have hmem : Bg.ambientConfig (joinState r) ∈ ambientChart (splitState ⁻¹' p.chart) :=
    CompactLocalCentres.ambientChart_coe _ _ (show splitState (joinState r) ∈ p.chart from hr)
  have hD : DifferentiableAt ℝ (normalizedExtension (historyMean p f ∘ splitState))
      (Bg.ambientConfig (joinState r)) :=
    let hcd := hsm.contDiffAt ((HistoryPartitionSmooth.isOpen_chartSet hopen).mem_nhds hmem)
    hcd.differentiableAt (by simp)
  unfold gradBlockSq
  rw [Fintype.sum_sum_type]
  refine le_add_of_le_of_nonneg ?_ ?_
  · refine Finset.sum_le_sum fun x _ => ?_
    change (if p.block x = y then complexSiteSq (fun q => historyMean p f (q, r.2)) r.1 x
      else 0) ≤ if p.block x = y then _ else 0
    split_ifs
    · exact le_of_eq (complexSiteSq_restrict (historyMean p f ∘ splitState) r.2 r.1 hD x)
    · exact le_rfl
  · exact Finset.sum_nonneg fun z _ => by
      split_ifs
      · exact siteSq_nonneg _ _ _
      · exact le_rfl

private noncomputable def removalIntegrand (p : StepData X Y (Site R R) J n)
    (u : ℝ) (o : Site R R) (f : Config X n → ℂ) (r : State X Y n) (γ : p.Collection) : ℝ :=
  ∑ j, (Sum.elim (fun _ => 0) (spatialWeight p o u) (γ j)) *
    ‖historyTest p f r γ - historyTest p f r (Collection.erase γ j)‖ ^ 2

private theorem removal_eq (p : StepData X Y (Site R R) J n)
    (u : ℝ) (o : Site R R) (f : Config X n → ℂ) (r : State X Y n) :
    historyRemoval p u (some o) f r = ∫ γ, removalIntegrand p u o f r γ ∂p.π ∅ r := by
  unfold historyRemoval StepData.form
  congr 1
  funext γ
  simp only [members, Finset.sum_filter, removalIntegrand]
  exact Finset.sum_congr rfl fun j _ => by cases γ j <;> simp

private theorem removal_integrable (p : StepData X Y (Site R R) J n)
    {u M : ℝ} (hu : 0 ≤ u) (o : Site R R) {f : Config X n → ℂ}
    (hf : Measurable f) (hM : ∀ q, ‖f q‖ ≤ M)
    (hnorm : ∀ j, (p.rules j).Normalized) (r : State X Y n) [IsFiniteMeasure (p.π ∅ r)] :
    Integrable (removalIntegrand p u o f r) (p.π ∅ r) := by
  have hw := (HistoryInverseEnergy.bounded_spatialWeight (d := p) o u).measurable
  have htest : Measurable (historyTest p f r) :=
    hf.comp (((HistorySiteOmission.measurable_collection_undo hnorm).comp
      measurable_prodMk_left).fst)
  unfold removalIntegrand
  refine integrable_finsetSum _ fun j _ => ?_
  have hj : Measurable fun γ : p.Collection =>
      Sum.elim (fun _ => 0) (spatialWeight p o u) (γ j) :=
    (measurable_const.sumElim hw).comp (measurable_pi_apply j)
  have hd := ((htest.sub (htest.comp
    (HistoryInverseEnergy.measurable_erase (d := p) j))).norm).pow_const 2
  refine Integrable.of_bound (hj.mul hd).aestronglyMeasurable ((M + M) ^ 2)
    (.of_forall fun γ => ?_)
  have hsq := pow_le_pow_left₀ (norm_nonneg (historyTest p f r γ -
    historyTest p f r (Collection.erase γ j)))
    ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) 2
  have hweight : 0 ≤ Sum.elim (fun _ => 0) (spatialWeight p o u) (γ j) ∧
      Sum.elim (fun _ => 0) (spatialWeight p o u) (γ j) ≤ 1 := by
    rcases γ j with z | w
    · simp
    · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Nat.cast_nonneg _))⟩
  obtain ⟨hzero, hone⟩ := hweight
  rw [Real.norm_of_nonneg (mul_nonneg hzero (sq_nonneg _))]
  exact (mul_le_mul hone hsq (sq_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Integrating the comparison of removal weights at one endpoint. -/
theorem history_removal_change_centre (p : StepData X Y (Site R R) J n)
    {u u₀ M : ℝ} (hu : 0 ≤ u) (hu₀ : u ≤ u₀) (o y : Site R R)
    {f : Config X n → ℂ} (hf : Measurable f) (hM : ∀ q, ‖f q‖ ≤ M)
    (hnorm : ∀ j, (p.rules j).Normalized) (r : State X Y n) [IsFiniteMeasure (p.π ∅ r)] :
    Real.exp (-u₀ * siteDist o y) * historyRemoval p u₀ (some y) f r ≤
      Real.exp (-(u₀ - u) * siteDist o y) * historyRemoval p u (some o) f r := by
  rw [removal_eq, removal_eq, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((removal_integrable p (hu.trans hu₀) y hf hM hnorm r).const_mul _)
    ((removal_integrable p hu o hf hM hnorm r).const_mul _) fun γ => ?_
  simp only [removalIntegrand, Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rcases γ j with z | w
  · simp
  · exact change_removal_centre p hu hu₀ o y w

omit [DecidableEq X] in
private theorem reweight_blocks (block : X → Site R R) (w : Site R R → ℝ) (a : X → ℝ) :
    ∑ y, w y * (∑ x, if block x = y then a x else 0) = ∑ x, w (block x) * a x := by
  classical
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp

/-- The weighted fine gradient bound at one endpoint. Its removal term uses the
centre of the weight in the target cost and a rate smaller than the block rate. -/
theorem weighted_fine_gradient (p : StepData X Y (Site R R) J n) {f : Config X n → ℂ}
    {r : State X Y n} (hr : r ∈ p.chart) (hopen : IsOpen p.chart)
    (hnorm : ∀ j, (p.rules j).Normalized) [IsFiniteMeasure (p.π ∅ r)]
    (hsm : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (historyMean p f ∘ splitState))
      (ambientChart (splitState ⁻¹' p.chart)))
    {u u₀ B e N M : ℝ} (hu : 0 ≤ u) (hu₀ : u ≤ u₀) (hBe : 0 ≤ B * e)
    (o : Site R R) (hN : ∑ y, Real.exp (-(u₀ - u) * siteDist o y) ≤ N)
    (hf : Measurable f) (hM : ∀ q, ‖f q‖ ≤ M)
    (hi : ∀ x, Integrable (fun γ => complexSiteSq f (Collection.undo γ r).1 x) (p.π ∅ r))
    (hblock : ∀ y, gradBlockSq p (historyMean p f) r y ≤
      B * (∫ γ, ∑ x, if p.block x = y then
        complexSiteSq f (Collection.undo γ r).1 x else 0 ∂p.π ∅ r) +
      B * e * historyRemoval p u₀ (some y) f r) :
    (∑ x, Real.exp (-u₀ * siteDist o (p.block x)) *
      complexSiteSq (fun q => historyMean p f (q, r.2)) r.1 x) ≤
      B * (∫ γ, ∑ x, Real.exp (-u₀ * siteDist o (p.block x)) *
        complexSiteSq f (Collection.undo γ r).1 x ∂p.π ∅ r) +
      B * e * N * historyRemoval p u (some o) f r := by
  classical
  let w (y : Site R R) := Real.exp (-u₀ * siteDist o y)
  let I (y : Site R R) := ∫ γ, ∑ x, if p.block x = y then
    complexSiteSq f (Collection.undo γ r).1 x else 0 ∂p.π ∅ r
  let R₀ (y : Site R R) := historyRemoval p u₀ (some y) f r
  let R₁ := historyRemoval p u (some o) f r
  have hR : ∑ y, w y * R₀ y ≤ N * R₁ := by
    calc
      _ ≤ ∑ y, Real.exp (-(u₀ - u) * siteDist o y) * R₁ :=
        Finset.sum_le_sum fun y _ => history_removal_change_centre p hu hu₀ o y hf hM hnorm r
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hN (historyRemoval_nonneg p hu _ _ _)
  have hI : ∑ y, w y * I y = ∫ γ, ∑ x, w (p.block x) *
      complexSiteSq f (Collection.undo γ r).1 x ∂p.π ∅ r := by
    simp only [I, ← integral_const_mul]
    rw [← integral_finsetSum]
    · exact integral_congr_ae (.of_forall fun γ => reweight_blocks p.block w _)
    · intro y _
      refine (integrable_finsetSum _ fun x _ => ?_).const_mul _
      by_cases hx : p.block x = y
      · simpa only [hx, ite_true] using hi x
      · simp only [hx, ite_false]
        exact integrable_zero _ _ _
  calc
    _ = ∑ y, w y * (∑ x, if p.block x = y then
        complexSiteSq (fun q => historyMean p f (q, r.2)) r.1 x else 0) :=
      (reweight_blocks p.block w _).symm
    _ ≤ ∑ y, w y * (B * I y + B * e * R₀ y) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        ((fine_block_sq_le p hr hopen hsm y).trans (hblock y)) (Real.exp_nonneg _)
    _ = B * (∑ y, w y * I y) + B * e * (∑ y, w y * R₀ y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
      rw [hI, mul_assoc (B * e)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hR hBe)

end SigmaModel.DelReverseResidualBias
