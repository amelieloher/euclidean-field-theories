module

public import SigmaModel.Statements.Grad.Projection
public import SigmaModel.Proofs.Grad.HistoryBlock.Blocks
public import SigmaModel.Proofs.Moves.Mixture
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The velocity error of the reconstructed spins

`e.grad.block` for `GradHistoryBlock` (P2:L3538–3546): the pointwise block bound for one
collection is dominated by the site moment of `HistoryMoments`, whose order depends only on the
bound of the move derivatives.
-/

public section

open MeasureTheory Set Filter SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad
open scoped Topology

namespace SigmaModel.GradHistoryBlock

open HistoryPartitionSmooth

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n) {C : ℝ} {P : ℕ} {c₀ cPath : ℝ}

/-- The order of the site moment which dominates `C²` to the number of moves. -/
noncomputable def momentOrder (C : ℝ) : ℝ := max 1 (2 * Real.log (C * C))

theorem one_le_momentOrder (C : ℝ) : 1 ≤ momentOrder C := le_max_left _ _

omit [DecidableEq X] in
private noncomputable def wordWeight (o : Site R R) (p : ℝ) (g : d.Word) : ℝ :=
  if o ∈ g.sites then Real.exp (p * (g.1.count + setDiameter g.sites)) else 0

/-- The sum over the members of a collection whose power is the integrand of the site moment. -/
noncomputable def siteSum (o : Site R R) (p : ℝ) (γ : d.Collection) : ℝ :=
  ∑ j ∈ members γ, match γ j with
    | Sum.inl _ => 0
    | Sum.inr g => if o ∈ g.sites then Real.exp (p * (g.1.count + setDiameter g.sites)) else 0

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem moment_eq_siteSum (E : Set d.Word) (r : State X Y n) (o : Site R R) (p : ℝ) :
    d.moment E r o p = ∫ γ, siteSum d o p γ ^ p ∂d.π E r := by
  unfold StepData.moment siteSum
  refine integral_congr_ae (.of_forall fun γ => ?_)
  dsimp only
  congr 1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem siteSum_eq (o : Site R R) (p : ℝ) (γ : d.Collection) :
    siteSum d o p γ = ∑ j, Sum.elim (fun _ => 0) (wordWeight d o p) (γ j) := by
  rw [siteSum, members, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases γ j with u | g
  · rfl
  · rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem wordWeight_nonneg (o : Site R R) (p : ℝ) (g : d.Word) :
    0 ≤ wordWeight d o p g := by
  unfold wordWeight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem slot_nonneg (o : Site R R) (p : ℝ) (z : Unit ⊕ d.Word) :
    0 ≤ Sum.elim (fun _ => 0) (wordWeight d o p) z := by
  cases z
  · exact le_rfl
  · exact wordWeight_nonneg d o p _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem siteSum_nonneg (o : Site R R) (p : ℝ) (γ : d.Collection) :
    0 ≤ siteSum d o p γ := by
  rw [siteSum_eq]
  exact Finset.sum_nonneg fun j _ => slot_nonneg d o p _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] in
/-- The moment integrand is integrable: it is measurable and bounded at fixed volume. -/
private theorem integrable_siteSum_rpow (o : Site R R) {p : ℝ} (hp : 0 ≤ p)
    (μ : Measure d.Collection) [IsFiniteMeasure μ] :
    Integrable (fun γ => siteSum d o p γ ^ p) μ := by
  have hw : Measurable (wordWeight d o p) := by
    refine Compact.measurable_sigma_iff fun s => ?_
    exact measurable_const (a := if o ∈ s.1.biUnion fun j => (d.rules j).patch then
      Real.exp (p * (s.count + setDiameter (s.1.biUnion fun j => (d.rules j).patch))) else 0)
  have hm : Measurable (siteSum d o p) := by
    rw [show siteSum d o p = fun γ => ∑ j, Sum.elim (fun _ => 0) (wordWeight d o p) (γ j) from
      funext (siteSum_eq d o p)]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_const.sumElim hw).comp (measurable_pi_apply j)
  set M := Real.exp (p * (d.budget + setDiameter (Finset.univ : Finset (Site R R)))) with hM
  have hbound (g : d.Word) : wordWeight d o p g ≤ M := by
    unfold wordWeight
    split_ifs
    swap
    · exact (Real.exp_pos _).le
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hp)
    · have h1 : g.1.count ≤ d.budget := by
        refine (Finset.card_le_univ _).trans ?_
        rw [Fintype.card_fin]
        exact Nat.le_of_lt_succ g.1.2.1.isLt
      exact_mod_cast h1
    · have h1 : setDiameter g.sites ≤ setDiameter (Finset.univ : Finset (Site R R)) :=
        (Finset.sup_mono_fun fun x _ => Finset.sup_mono (Finset.subset_univ _)).trans
          (Finset.sup_mono (Finset.subset_univ _))
      exact_mod_cast h1
  refine Integrable.of_bound (hm.pow_const p).aestronglyMeasurable
    ((Fintype.card J * M) ^ p) (.of_forall fun γ => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (siteSum_nonneg d o p γ) _)]
  refine Real.rpow_le_rpow (siteSum_nonneg d o p γ) ?_ hp
  rw [siteSum_eq]
  refine (Finset.sum_le_card_nsmul _ _ M fun j _ => ?_).trans_eq
    (by rw [nsmul_eq_mul, Finset.card_univ])
  rcases γ j with u | g
  · exact (Real.exp_pos _).le
  · exact hbound g

/-- The velocity error at one block of one valid collection. -/
private theorem pointwise_bound (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (o : Site R R) {γ : d.Collection} (hγ : Collection.Valid d.cap γ) (s : State X Y n)
    (w : X ⊕ Y → Amb n) (hw : Tangent (joinState s) w) :
    ∑ z ∈ Finset.univ.filter (fun z => d.blockOf z = o),
        ‖fderiv ℝ (transport (Collection.undo γ)) (amb s) w z - w z‖ ^ 2 ≤
      4 * C * (∑ z ∈ Finset.univ.filter (fun z => d.blockOf z = o), ‖w z‖ ^ 2) *
        siteSum d o (momentOrder C) γ ^ momentOrder C := by
  classical
  obtain ⟨N, hb, h0, h1⟩ := undo_block_bound d hp hs o hγ s w hw
  set D := fderiv ℝ (transport (Collection.undo γ)) (amb s) w with hD
  set B := Finset.univ.filter (fun z => d.blockOf z = o) with hB
  set Q := ∑ z ∈ B, ‖w z‖ ^ 2 with hQ
  set p := momentOrder C with hp'
  have hC : 1 ≤ C := hp.positive.1
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS0 := siteSum_nonneg d o p γ
  have hp1 : 1 ≤ p := one_le_momentOrder C
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  by_cases hN : N = 0
  · rw [Finset.sum_eq_zero fun z hz => by
      rw [h0 hN z (Finset.mem_filter.mp hz).2, sub_self, norm_zero, zero_pow two_ne_zero]]
    exact mul_nonneg (mul_nonneg (by positivity) hQ0) (Real.rpow_nonneg hS0 _)
  obtain ⟨j, g, hg, ho, hNg⟩ := h1 hN
  set K := C * C with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC hC
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hsum : Real.exp (p * N) ≤ siteSum d o p γ := by
    rw [siteSum_eq]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => slot_nonneg d o p (γ i))
      (Finset.mem_univ j))
    rw [hg, Sum.elim_inr, wordWeight, ite_eq_left ho]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hp0)
    exact le_add_of_le_of_nonneg (by exact_mod_cast hNg) (Nat.cast_nonneg _)
  have hpow : (K ^ N) ^ 2 ≤ siteSum d o p γ ^ p := by
    refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le hsum hp0)
    rw [← Real.exp_mul, ← pow_mul]
    conv_lhs => rw [← Real.exp_log hK0, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h2 : 2 * Real.log K ≤ p := le_max_right _ _
    have h3 : p ≤ p * p := le_mul_of_one_le_left hp0 hp1
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3) (Nat.cast_nonneg (α := ℝ) N)]
  set S := blockNorm d o w with hS
  have hSn : 0 ≤ S := blockNorm_nonneg d o w
  have hSQ : S ^ 2 ≤ C * Q := by
    refine (sq_sum_le_card_mul_sum_sq (s := B) (f := fun z => ‖w z‖)).trans ?_
    exact mul_le_mul_of_nonneg_right (hp.blockSize o) hQ0
  have hdiff : ∑ z ∈ B, ‖D z - w z‖ ≤ 2 * K ^ N * S := by
    refine (Finset.sum_le_sum fun z _ => norm_sub_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    have h2 : S ≤ K ^ N * S := le_mul_of_one_le_left hSn (one_le_pow₀ hK1)
    change blockNorm d o D + S ≤ _
    rw [mul_assoc, two_mul]
    exact add_le_add hb h2
  have hdn : 0 ≤ ∑ z ∈ B, ‖D z - w z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ∑ z ∈ B, ‖D z - w z‖ ^ 2
      ≤ (∑ z ∈ B, ‖D z - w z‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ (2 * K ^ N * S) ^ 2 := pow_le_pow_left₀ hdn hdiff 2
    _ = 4 * (K ^ N) ^ 2 * S ^ 2 := by ring
    _ ≤ 4 * siteSum d o p γ ^ p * (C * Q) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) hSQ (sq_nonneg _)
          (mul_nonneg (by norm_num) (Real.rpow_nonneg hS0 _))
    _ = 4 * C * Q * siteSum d o p γ ^ p := by ring

/-- The restored velocity is the differential of the reconstructed state at the fine sites. -/
theorem gradUndoVelocity_eq (hs : RuleSmooth d C P) (r : State X Y n) (γ : d.Collection)
    (u : X ⊕ Y → Amb n) (x : X) :
    gradUndoVelocity d r γ u x =
      fderiv ℝ (transport (Collection.undo γ)) (amb r) u (.inl x) := by
  set Φ := CompactLocalCentres.readSites (n := n) (Sum.inl : X → X ⊕ Y) with hΦ
  have he : (normalizedExtension fun q : Config (X ⊕ Y) n =>
      Bg.ambientConfig (Collection.undo γ (splitState q)).1) =
      Φ ∘ transport (Collection.undo γ) := by
    funext v
    by_cases hv : v ∈ nonzero X Y n
    · have h' : ∀ z, v z ≠ 0 := hv
      rw [normalizedExtension, dite_eq_left h', Function.comp_apply, transport_of_mem _ hv]
      funext x'
      rw [hΦ, CompactLocalCentres.readSites_apply]
      rfl
    · have h' : ¬∀ z, v z ≠ 0 := hv
      rw [normalizedExtension, dite_eq_right h', Function.comp_apply]
      funext x'
      rw [hΦ, CompactLocalCentres.readSites_apply]
      exact (lift_of_notMem _ hv).symm
  have hd : DifferentiableAt ℝ (transport (Collection.undo γ)) (amb r) := by
    obtain ⟨B, hB⟩ := uniformJets_undo d hs 1
    exact (hB γ (amb r) ⟨r, rfl⟩).smooth.differentiableAt (by simp)
  have hv : Bg.ambientConfig (joinState r) = amb r := rfl
  unfold gradUndoVelocity
  rw [he, hv, fderiv_comp _ Φ.differentiableAt hd, Φ.fderiv, ContinuousLinearMap.comp_apply,
    hΦ, CompactLocalCentres.readSites_apply]

/-- The restored velocity is measurable in the collection. -/
theorem measurable_gradUndoVelocity (hs : RuleSmooth d C P)
    (hu : ∀ s : State X Y n, Measurable fun γ : d.Collection => (Collection.undo γ s).1)
    (r : State X Y n) (u : X ⊕ Y → Amb n) (x : X) :
    Measurable fun γ : d.Collection => gradUndoVelocity d r γ u x := by
  set Φ := fun (γ : d.Collection) (v : X ⊕ Y → Amb n) =>
    transport (Collection.undo γ) v (.inl x) with hΦ
  have hΦm (v : X ⊕ Y → Amb n) : Measurable fun γ => Φ γ v := by
    by_cases hv : v ∈ nonzero X Y n
    · have : (fun γ => Φ γ v) =
          fun γ : d.Collection => ((Collection.undo γ (stateOf v hv)).1 x : Amb n) := by
        funext γ
        exact lift_of_mem _ hv
      rw [this]
      exact measurable_subtype_coe.comp ((measurable_pi_apply x).comp (hu _))
    · have : (fun γ => Φ γ v) = fun _ : d.Collection => (0 : Amb n) := by
        funext γ
        exact lift_of_notMem _ hv
      rw [this]
      exact measurable_const
  set t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with ht
  have htl : Tendsto t atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun k => (show (0 : ℝ) < t k by positivity).ne'⟩
  refine measurable_of_tendsto_metrizable
    (f := fun k γ => (t k)⁻¹ • (Φ γ (amb r + t k • u) - Φ γ (amb r)))
    (fun k => by exact ((hΦm (amb r + t k • u)).sub (hΦm (amb r))).const_smul (t k)⁻¹)
    (tendsto_pi_nhds.mpr fun γ => ?_)
  have hd : DifferentiableAt ℝ (transport (Collection.undo γ)) (amb r) := by
    obtain ⟨B, hB⟩ := uniformJets_undo d hs 1
    exact (hB γ (amb r) ⟨r, rfl⟩).smooth.differentiableAt (by simp)
  have hz : HasFDerivAt (Φ γ)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ⊕ Y => Amb n) (.inl x)).comp
        (fderiv ℝ (transport (Collection.undo γ)) (amb r))) (amb r) :=
    hasFDerivAt_pi'.mp hd.hasFDerivAt (.inl x)
  have hline : HasDerivAt (fun s : ℝ => amb r + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (amb r)
  have h1 := (hz.comp_hasDerivAt_of_eq 0 hline (by simp)).tendsto_slope_zero.comp htl
  rw [gradUndoVelocity_eq d hs]
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero]

/-- The velocity error at one block, integrated in the history law. -/
theorem velocity_bound (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (hu : ∀ s : State X Y n, Measurable fun γ : d.Collection => (Collection.undo γ s).1)
    (r : State X Y n) [IsFiniteMeasure (d.π ∅ r)]
    (hact : ∀ᵐ γ ∂d.π ∅ r, d.active ∅ r γ) (u : X ⊕ Y → Amb n)
    (htan : Tangent (joinState r) u) (o : Site R R) :
    Integrable (fun γ => ∑ x : X, if d.block x = o then
      ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2 else 0) (d.π ∅ r) ∧
    (∫ γ, ∑ x : X, if d.block x = o then
      ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2 else 0 ∂d.π ∅ r) ≤
      4 * C * d.moment ∅ r o (momentOrder C) *
        ∑ z : X ⊕ Y, if d.blockOf z = o then ‖u z‖ ^ 2 else 0 := by
  set p := momentOrder C with hp'
  set Q := ∑ z ∈ Finset.univ.filter (fun z => d.blockOf z = o), ‖u z‖ ^ 2 with hQ
  have hQ' : (∑ z : X ⊕ Y, if d.blockOf z = o then ‖u z‖ ^ 2 else 0) = Q := by
    rw [hQ, Finset.sum_filter]
  set F := fun γ : d.Collection => ∑ x : X, if d.block x = o then
    ‖gradUndoVelocity d r γ u x - u (.inl x)‖ ^ 2 else 0 with hF
  have hFm : Measurable F := by
    refine Finset.measurable_sum _ fun x _ => ?_
    split_ifs
    · exact ((measurable_gradUndoVelocity d hs hu r u x).sub_const _).norm.pow_const 2
    · exact measurable_const
  have hF0 (γ : d.Collection) : 0 ≤ F γ := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hle : ∀ᵐ γ ∂d.π ∅ r, F γ ≤ 4 * C * Q * siteSum d o p γ ^ p := by
    filter_upwards [hact] with γ hγ
    refine le_trans ?_ (pointwise_bound d hp hs o hγ.2.1 r u htan)
    simp only [hF, gradUndoVelocity_eq d hs, Finset.sum_filter, Fintype.sum_sum_type]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => ?_)
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hint : Integrable (fun γ => 4 * C * Q * siteSum d o p γ ^ p) (d.π ∅ r) :=
    (integrable_siteSum_rpow d o (zero_le_one.trans (one_le_momentOrder C)) _).const_mul _
  have hFi : Integrable F (d.π ∅ r) := by
    refine hint.mono' hFm.aestronglyMeasurable ?_
    filter_upwards [hle] with γ hγ
    rwa [Real.norm_of_nonneg (hF0 γ)]
  refine ⟨hFi, (integral_mono_ae hFi hint hle).trans_eq ?_⟩
  rw [integral_const_mul, hQ', moment_eq_siteSum]
  ring

end SigmaModel.GradHistoryBlock

end
