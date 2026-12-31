module

public import SigmaModel.Defs.Grad.Cost
public import SigmaModel.Proofs.Grad.ProjectionDirect.Basic
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.InverseEnergy.Interaction
public import SigmaModel.Proofs.Hist.InverseEnergy.Measure
public import SigmaModel.Proofs.Hist.Omission.Measurable
public import SigmaModel.Proofs.Hist.BirthScore.Words

/-!
# GradProjectionDirect: removal forms and the block sum of the score covariance
P2:L3534–3537, L3573. The removal form of the history average is measurable in the
endpoint and bounded on compact subsets of the chart. The score covariance of a
tangent direction is the sum of its block restrictions, each bounded by the removal
form centred at that block.
-/

public section

namespace SigmaModel.GradProjectionDirect

open MeasureTheory Compact Hist Grad
open scoped ENNReal ComplexConjugate

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (h : StepData X Y (Site R R) J n)

/-! ### Measurability of the removal form -/

theorem measurable_removal (hnorm : ∀ j, (h.rules j).Normalized)
    (hw : Measurable (Function.uncurry (h.weight ∅)))
    [IsFiniteMeasure (h.weights ∅).reference] (u₀ : ℝ) (o : Site R R)
    (f : Config X n → ℂ) (hf : Measurable f) :
    Measurable (fun r => historyRemoval h u₀ (some o) f r) := by
  classical
  let T : Unit ⊕ h.Word → ℝ := Sum.elim (fun _ => 0) (spatialWeight h o u₀)
  have hT : Measurable T := measurable_const.sumElim
    (HistoryInverseEnergy.bounded_spatialWeight (d := h) o u₀).measurable
  let F : State X Y n × h.Collection → ℂ := fun z => f (Collection.undo z.2 z.1).1
  have hF : Measurable F :=
    hf.comp (HistorySiteOmission.measurable_collection_undo hnorm).fst
  let term : State X Y n × h.Collection → ℝ := fun z =>
    ∑ j, T (z.2 j) * ‖F z - F (z.1, Collection.erase z.2 j)‖ ^ 2
  have hterm : Measurable term := by
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    refine (hT.comp ((measurable_pi_apply j).comp measurable_snd)).mul ?_
    refine ((hF.sub (hF.comp (measurable_fst.prodMk
      ((HistoryInverseEnergy.measurable_erase (d := h) j).comp measurable_snd)))).norm).pow_const 2
  have hZ : Measurable (fun r => (h.weights ∅).Z r) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := (h.weights ∅).reference)).measurable
  have hd : Measurable (fun z : State X Y n × h.Collection =>
      ENNReal.ofReal (h.weight ∅ z.1 z.2 / (h.weights ∅).Z z.1)) :=
    (hw.div (hZ.comp measurable_fst)).ennreal_ofReal
  have he (r : State X Y n) : historyRemoval h u₀ (some o) f r =
      ∫ γ, (ENNReal.ofReal (h.weight ∅ r γ / (h.weights ∅).Z r)).toReal • term (r, γ)
        ∂(h.weights ∅).reference := by
    rw [← integral_withDensity_eq_integral_toReal_smul
      (f := fun γ => ENNReal.ofReal (h.weight ∅ r γ / (h.weights ∅).Z r))
      (hd.comp measurable_prodMk_left) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    change (∫ γ, _ ∂h.π ∅ r) = ∫ γ, term (r, γ) ∂h.π ∅ r
    refine integral_congr_ae (.of_forall fun γ => ?_)
    change (∑ j ∈ members γ, _) = ∑ j, _
    unfold members
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hj : γ j with a | g
    · simp [T, hj]
    · simp [T, F, hj, historyTest]
  simp_rw [he]
  exact (((hd.ennreal_toReal.smul hterm).stronglyMeasurable).integral_prod_right'
    (ν := (h.weights ∅).reference)).measurable

/-! ### Boundedness on compact subsets of the chart -/

theorem removal_bounded {C c₀ cPath : ℝ} {P : ℕ} (hp : RuleProperties h C P c₀ cPath)
    (hs : RuleSmooth h C P)
    (hlaw : ∀ r ∈ h.chart, IsProbabilityMeasure (h.π ∅ r) ∧ ∀ᵐ γ ∂h.π ∅ r, h.active ∅ r γ)
    (u₀ : ℝ) (hu₀ : 0 ≤ u₀) (o : Site R R) (f : Config X n → ℂ)
    (hf : ContinuousOn f (Prod.fst '' h.chart)) (K : Set (State X Y n)) (hK : IsCompact K)
    (hKc : K ⊆ h.chart) :
    ∃ M : ℝ, ∀ r ∈ K, historyRemoval h u₀ (some o) f r ≤ M := by
  classical
  obtain ⟨K', hK', hK'c, hpre⟩ := HistoryInverseSupport.compact_preimages hp hs K hK hKc
  obtain ⟨B, hB⟩ := (hK'.image continuous_fst).exists_bound_of_continuousOn
    (hf.mono (Set.image_mono hK'c))
  refine ⟨∑ _j : J, (B + B) ^ 2, fun r hr => ?_⟩
  obtain ⟨hprob, hact⟩ := hlaw r (hKc hr)
  unfold historyRemoval StepData.form
  refine (integral_mono_of_nonneg (.of_forall fun γ => ?_)
    (integrable_const (∑ _j : J, (B + B) ^ 2)) ?_).trans_eq (by simp)
  · refine Finset.sum_nonneg fun j _ => ?_
    split
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  filter_upwards [hact] with γ hγ
  obtain ⟨-, hvalid, hpos⟩ := hγ
  have hsup : ∀ g ∈ memberList γ, r ∈ h.closedSupport g :=
    fun g hg => subset_closure (hpos g hg).2
  have hbound (η : h.Collection) (hη : Collection.Valid h.cap η)
      (hsub : ∀ g ∈ memberList η, g ∈ memberList γ) :
      ‖f (Collection.undo η r).1‖ ≤ B :=
    hB _ (Set.mem_image_of_mem _ (hpre r hr η hη fun g hg => hsup g (hsub g hg)))
  refine le_trans (Finset.sum_le_sum (g := fun _ => (B + B) ^ 2) fun j _ => ?_)
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
  split
  · exact sq_nonneg _
  rename_i g _
  have herase (k : J) (g' : h.Word) (hk : Collection.erase γ j k = Sum.inr g') :
      k ≠ j ∧ γ k = Sum.inr g' := by
    by_cases hkj : k = j
    · subst hkj
      simp [Collection.erase] at hk
    · simpa [Collection.erase, Function.update_of_ne hkj, hkj] using hk
  have hv : Collection.Valid h.cap (Collection.erase γ j) := by
    refine ⟨fun k g' hk => hvalid.1 k g' (herase k g' hk).2, fun k l g' g'' hkl hk hl => ?_⟩
    exact hvalid.2 k l g' g'' hkl (herase k g' hk).2 (herase l g'' hl).2
  have hsub : ∀ g' ∈ memberList (Collection.erase γ j), g' ∈ memberList γ := by
    intro g' hg'
    obtain ⟨k, hk⟩ := (HistoryBirthScore.mem_memberList _ _).1 hg'
    exact (HistoryBirthScore.mem_memberList _ _).2 ⟨k, (herase k g' hk).2⟩
  have h1 : ‖historyTest h f r γ - historyTest h f r (Collection.erase γ j)‖ ≤ B + B :=
    (norm_sub_le _ _).trans (add_le_add (hbound γ hvalid fun _ hg => hg) (hbound _ hv hsub))
  have h2 : spatialWeight h o u₀ g ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu₀)
      (Nat.cast_nonneg _))
  exact (mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
    zero_le_one).trans_eq (one_mul _)

/-! ### The score covariance -/

private theorem jointJet_smul (f : State X Y n → ℝ)
    (r : State X Y n) (z : X ⊕ Y) (c : ℝ) (v : Amb n) :
    Hist.jointJet f r ![z] ![c • v] = c * Hist.jointJet f r ![z] ![v] := by
  unfold Hist.jointJet Compact.jet
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply]
  simp only [Matrix.cons_val_fin_one, Pi.single_smul', map_smul, smul_eq_mul]

omit [NeZero R] in
theorem score_smul (r : State X Y n) (z : X ⊕ Y) (c : ℝ) (v : Amb n) (γ : h.Collection) :
    h.score ∅ r z (c • v) γ = c * h.score ∅ r z v γ := by
  unfold StepData.score
  split
  · exact jointJet_smul _ _ _ _ _
  · rw [mul_zero]

omit [NeZero R] in
theorem score_zero (r : State X Y n) (z : X ⊕ Y) (γ : h.Collection) :
    h.score ∅ r z 0 γ = 0 := by
  have := score_smul h r z 0 0 γ
  simpa using this

omit [NeZero R] in
theorem score_memLp (r : State X Y n)
    (hsq : ∀ z (v : Amb n), ‖v‖ ≤ 1 → Measurable (h.score ∅ r z v) ∧
      Integrable (fun γ => h.score ∅ r z v γ ^ 2) (h.π ∅ r))
    (z : X ⊕ Y) (v : Amb n) : MemLp (h.score ∅ r z v) 2 (h.π ∅ r) := by
  have h1 : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  obtain ⟨hm, hi⟩ := hsq z _ h1
  have h2 := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi).const_mul ‖v‖
  refine h2.ae_eq (.of_forall fun γ => ?_)
  change ‖v‖ * h.score ∅ r z (‖v‖⁻¹ • v) γ = h.score ∅ r z v γ
  rw [← score_smul]
  congr 1
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hv)]

theorem histCov_sum {S : Type} {ι : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ]
    (s : Finset ι) (F : ι → S → ℂ) (G : S → ℂ) (hF : ∀ i ∈ s, MemLp (F i) 2 μ)
    (hG : MemLp G 2 μ) :
    histCov μ (fun x => ∑ i ∈ s, F i x) G = ∑ i ∈ s, histCov μ (F i) G := by
  have hG' : MemLp (fun x => G x - ∫ y, G y ∂μ) 2 μ := hG.sub (memLp_const _)
  have hF' (i : ι) (hi : i ∈ s) : MemLp (fun x => conj (F i x - ∫ y, F i y ∂μ)) 2 μ :=
    ((hF i hi).sub (memLp_const _)).star
  unfold histCov
  rw [← integral_finsetSum s (f := fun i x =>
    conj (F i x - ∫ y, F i y ∂μ) * (G x - ∫ y, G y ∂μ))
    (fun i hi => (hF' i hi).integrable_mul hG')]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [integral_finsetSum s (fun i hi => (hF i hi).integrable one_le_two),
    ← Finset.sum_sub_distrib, map_sum, Finset.sum_mul]

/-- The velocity restricted to one block. -/
@[expose] def blockPart (o : Site R R) (u : X ⊕ Y → Amb n) : X ⊕ Y → Amb n :=
  fun z => if h.blockOf z = o then u z else 0

omit [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem sum_countSq_blockPart (u : X ⊕ Y → Amb n) :
    ∑ o, countSq (blockPart h o u) = countSq u := by
  unfold countSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single (h.blockOf z)]
  · simp [blockPart]
  · intro o _ ho
    simp [blockPart, ho.symm]
  · simp

/-- The block bounds add up to a Young bound of the whole score covariance. -/
theorem score_bound (r : State X Y n) [IsProbabilityMeasure (h.π ∅ r)]
    (F : h.Collection → ℂ) (hF : MemLp F 2 (h.π ∅ r))
    (hsc : ∀ z v, MemLp (h.score ∅ r z v) 2 (h.π ∅ r))
    (u : X ⊕ Y → Amb n) (Rm : Site R R → ℝ) (hRm : ∀ o, 0 ≤ Rm o) {κ t : ℝ}
    (hκ : 0 ≤ κ) (ht : 0 < t)
    (hblock : ∀ o, ‖histCov (h.π ∅ r)
        (fun γ => (∑ z, h.score ∅ r z (blockPart h o u z) γ : ℝ)) F‖ ^ 2 ≤
      κ ^ 2 * (countSq (blockPart h o u) * Rm o)) :
    ‖histCov (h.π ∅ r) (fun γ => (∑ z, h.score ∅ r z (u z) γ : ℝ)) F‖ ≤
      κ * ((t * countSq u + (∑ o, Rm o) / t) / 2) := by
  have he : (fun γ => ((∑ z, h.score ∅ r z (u z) γ : ℝ) : ℂ)) =
      fun γ => ∑ o, ((∑ z, h.score ∅ r z (blockPart h o u z) γ : ℝ) : ℂ) := by
    funext γ
    rw [← Complex.ofReal_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (h.blockOf z)]
    · simp [blockPart]
    · intro o _ ho
      simp [blockPart, ho.symm, score_zero]
    · simp
  have hmem (o : Site R R) : MemLp (fun γ =>
      ((∑ z, h.score ∅ r z (blockPart h o u z) γ : ℝ) : ℂ)) 2 (h.π ∅ r) :=
    (memLp_finsetSum Finset.univ fun z _ => hsc z _).ofReal
  rw [he, histCov_sum _ _ _ _ (fun o _ => hmem o) hF]
  have hsum : (t * countSq u + (∑ o, Rm o) / t) / 2 =
      ∑ o, (t * countSq (blockPart h o u) + Rm o / t) / 2 := by
    rw [← sum_countSq_blockPart h u, Finset.mul_sum, Finset.sum_div _ _ t,
      ← Finset.sum_add_distrib, Finset.sum_div]
  rw [hsum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  have h1 : 0 ≤ countSq (blockPart h o u) := countSq_nonneg _
  have h2 := Real.le_sqrt_of_sq_le (hblock o)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hκ] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (sqrt_mul_le_young h1 (hRm o) ht) hκ)

end

end SigmaModel.GradProjectionDirect
