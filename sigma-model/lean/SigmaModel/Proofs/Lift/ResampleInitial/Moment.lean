module

public import SigmaModel.Proofs.Lift.ResampleInitial.Geometry
public import SigmaModel.Proofs.Cost.FixedPrediction.ChordBounds

/-! The expected maximum chord at the initial resampling level (L3826–L3828).
A path of length at most eighteen reaches a site shared by both histories. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.LiftInitial

/-- An L² bound under a probability law controls the first absolute moment. -/
theorem integral_norm_le_of_eLpNorm_two {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → E)
    (hf : Integrable f μ) {C : ℝ} (hC : 0 ≤ C)
    (h : eLpNorm f 2 μ ≤ ENNReal.ofReal C) : ∫ q, ‖f q‖ ∂μ ≤ C := by
  have h₁ := (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := f)
    (show (1 : ℝ≥0∞) ≤ 2 by norm_num)).trans h
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable] at h₁
  have he := ofReal_integral_eq_lintegral_ofReal hf.norm
    (ae_of_all _ fun q => norm_nonneg (f q))
  have hle : ENNReal.ofReal (∫ q, ‖f q‖ ∂μ) ≤ ENNReal.ofReal C := by
    rw [he]
    simpa only [ofReal_norm] using h₁
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hle

variable {n J : ℕ} {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]

local notation "X" => rectChain t w

/-- Maximum discrepancy at one level, as the nonnegative finite supremum. -/
@[expose] noncomputable def maxChord (i : Fin (J + 1))
    (v : (X).LocHistory J n × (X).LocHistory J n) : ℝ :=
  ((Finset.univ.sup fun x : (X).Grp i =>
      (‖(v.1 i x : Amb n) - v.2 i x‖).toNNReal : ℝ≥0) : ℝ)

theorem continuous_maxChord (i : Fin (J + 1)) :
    Continuous (maxChord (n := n) (t := t) (w := w) i) := by
  classical
  unfold maxChord
  generalize (Finset.univ : Finset ((X).Grp i)) = T
  induction T using Finset.induction_on with
  | empty => simpa using (continuous_const (y := (0 : ℝ)) :
      Continuous (fun _ : (X).LocHistory J n × (X).LocHistory J n => (0 : ℝ)))
  | insert x T hx ih =>
    simp only [Finset.sup_insert]
    change Continuous (fun v : (X).LocHistory J n × (X).LocHistory J n =>
      max ((‖(v.1 i x : Amb n) - v.2 i x‖).toNNReal : ℝ)
        ((T.sup fun y => (‖(v.1 i y : Amb n) - v.2 i y‖).toNNReal : ℝ≥0) : ℝ))
    exact (continuous_subtype_val.comp (continuous_real_toNNReal.comp (by fun_prop))).max ih

private theorem maxChord_le_path (i : Fin (J + 1)) (S : Finset ((X).Grp i))
    (hS : S.card ≤ 18) (ht : 19 ≤ t i)
    (v : (X).LocHistory J n × (X).LocHistory J n) (he : ∀ x ∉ S, v.1 i x = v.2 i x) :
    maxChord i v ≤ ∑ y ∈ S, ∑ j ∈ Finset.range 18,
      (‖(v.1 i (y + (j + 1) • step (t i) (w i) 0) : Amb n) -
          v.1 i (y + j • step (t i) (w i) 0)‖ +
        ‖(v.2 i (y + (j + 1) • step (t i) (w i) 0) : Amb n) -
          v.2 i (y + j • step (t i) (w i) 0)‖) := by
  classical
  let R := ∑ y ∈ S, ∑ j ∈ Finset.range 18,
      (‖(v.1 i (y + (j + 1) • step (t i) (w i) 0) : Amb n) -
          v.1 i (y + j • step (t i) (w i) 0)‖ +
        ‖(v.2 i (y + (j + 1) • step (t i) (w i) 0) : Amb n) -
          v.2 i (y + j • step (t i) (w i) 0)‖)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  change maxChord i v ≤ R
  rw [← Real.coe_toNNReal R hR]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro x _
  apply Real.toNNReal_le_toNNReal
  exact max_discrepancy_path S (step (t i) (w i) 0) hS (horizontal_injective ht)
    (fun a => (v.1 i a : Amb n)) (fun a => (v.2 i a : Amb n))
    (fun a ha => congrArg Subtype.val (he a ha)) x

private theorem chordVector_horizontal (g : ℕ → StepGrid) (i : Fin J)
    (h : (X).LocHistory J n) (y : (X).Grp i) (j : ℕ) :
    CostFixedPrediction.chordVector g i (.inl (y + j • step (t i) (w i) 0, 0)) h =
      (h i.castSucc (y + (j + 1) • step (t i) (w i) 0) : Amb n) -
        h i.castSucc (y + j • step (t i) (w i) 0) := by
  unfold CostFixedPrediction.chordVector Periods.diff Periods.tip
  dsimp only
  have hstep : ((X).per i).step 0 = step (t i) (w i) 0 := by
    change (Periods.square (t i) (w i)).step 0 = _
    simp [Periods.step, Periods.square, unitStep, step]
  rw [hstep]
  change (h i.castSucc (y + j • step (t i) (w i) 0 + step (t i) (w i) 0) : Amb n) -
    h i.castSucc (y + j • step (t i) (w i) 0) = _
  rw [succ_nsmul, add_assoc]

/-- Expected maximum discrepancy when the two histories agree off eighteen sites. -/
theorem expected_maxChord (g : ℕ → StepGrid) (b : ℕ → ℝ) (β : ℝ) (i : Fin J)
    (S : Finset ((X).Grp i)) (hS : S.card ≤ 18) (ht : 19 ≤ t i)
    (ν : Measure ((X).LocHistory J n × (X).LocHistory J n))
    (hν₁ : ν.map Prod.fst = (X).locHistoryLaw g b β J)
    (hν₂ : ν.map Prod.snd = (X).locHistoryLaw g b β J)
    [IsProbabilityMeasure ((X).locHistoryLaw (n := n) g b β J)]
    (he : ∀ᵐ v ∂ν, ∀ x ∉ S, v.1 i.castSucc x = v.2 i.castSucc x)
    {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ e : EdgeOf ((X).Grp i),
      eLpNorm (CostFixedPrediction.chordVector g i (.inl e)) 2
        ((X).locHistoryLaw (n := n) g b β J) ≤ ENNReal.ofReal C) :
    Integrable (maxChord i.castSucc) ν ∧
      ∫ v, maxChord i.castSucc v ∂ν ≤ 648 * C := by
  classical
  let μ := (X).locHistoryLaw (n := n) g b β J
  have : IsProbabilityMeasure ν := ⟨by
    have h := congrArg (fun m : Measure ((X).LocHistory J n) => m Set.univ) hν₁
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := (X).locHistoryLaw (n := n) g b β J)] at h
    exact h⟩
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hInt := (continuous_maxChord (n := n) (t := t) (w := w) i.castSucc)
    |>.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  refine ⟨hInt, ?_⟩
  let c (e : EdgeOf ((X).Grp i)) := CostFixedPrediction.chordVector (n := n) g i (.inl e)
  have hc (e : EdgeOf ((X).Grp i)) : Continuous (c e) :=
    CostFixedPrediction.continuous_chordVector g i (.inl e)
  have hIc (e : EdgeOf ((X).Grp i)) : Integrable (c e) μ :=
    (hc e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (e : EdgeOf ((X).Grp i)) : (∫ q, ‖c e q‖ ∂μ) ≤ C :=
    integral_norm_le_of_eLpNorm_two μ (c e) (hIc e) hC (hM e)
  let F (e : EdgeOf ((X).Grp i)) (v : (X).LocHistory J n × (X).LocHistory J n) :=
    ‖c e v.1‖ + ‖c e v.2‖
  have hF (e : EdgeOf ((X).Grp i)) : Integrable (F e) ν :=
    ((hc e).comp continuous_fst).norm.add ((hc e).comp continuous_snd).norm
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFbound (e : EdgeOf ((X).Grp i)) : ∫ v, F e v ∂ν ≤ 2 * C := by
    have h₁ := ((hc e).comp continuous_fst).norm.integrable_of_hasCompactSupport
      (μ := ν) (HasCompactSupport.of_compactSpace _)
    have h₂ := ((hc e).comp continuous_snd).norm.integrable_of_hasCompactSupport
      (μ := ν) (HasCompactSupport.of_compactSpace _)
    unfold F
    change Integrable (fun v : (X).LocHistory J n × (X).LocHistory J n => ‖c e v.1‖) ν at h₁
    change Integrable (fun v : (X).LocHistory J n × (X).LocHistory J n => ‖c e v.2‖) ν at h₂
    rw [integral_add h₁ h₂]
    have hm₁ := integral_map (μ := ν)
      (f := fun q : (X).LocHistory J n => ‖c e q‖)
      measurable_fst.aemeasurable (hc e).norm.aestronglyMeasurable
    have hm₂ := integral_map (μ := ν)
      (f := fun q : (X).LocHistory J n => ‖c e q‖)
      measurable_snd.aemeasurable (hc e).norm.aestronglyMeasurable
    rw [hν₁] at hm₁
    rw [hν₂] at hm₂
    linarith only [hb e, hm₁, hm₂]
  let E (y : (X).Grp i) (j : ℕ) : EdgeOf ((X).Grp i) :=
    (y + j • step (t i) (w i) 0, 0)
  have hsum : Integrable (fun v => ∑ y ∈ S, ∑ j ∈ Finset.range 18, F (E y j) v) ν :=
    integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun j _ => hF (E y j)
  calc
    _ ≤ ∫ v, ∑ y ∈ S, ∑ j ∈ Finset.range 18, F (E y j) v ∂ν := by
      apply integral_mono_ae hInt hsum
      filter_upwards [he] with v hv
      have hh := maxChord_le_path i.castSucc S hS ht v hv
      refine hh.trans_eq ?_
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro j _
      change _ = ‖CostFixedPrediction.chordVector g i (.inl (E y j)) v.1‖ +
        ‖CostFixedPrediction.chordVector g i (.inl (E y j)) v.2‖
      dsimp [E]
      rw [chordVector_horizontal (t := t) (w := w) g i v.1 y j,
        chordVector_horizontal (t := t) (w := w) g i v.2 y j]
    _ = ∑ y ∈ S, ∑ j ∈ Finset.range 18, ∫ v, F (E y j) v ∂ν := by
      rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun j _ => hF (E y j))]
      exact Finset.sum_congr rfl fun y _ => integral_finsetSum _ fun j _ => hF (E y j)
    _ ≤ ∑ y ∈ S, ∑ _j ∈ Finset.range 18, 2 * C :=
      Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ => hFbound (E y j)
    _ ≤ 648 * C := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
      have hcS : (S.card : ℝ) ≤ 18 := by exact_mod_cast hS
      nlinarith only [mul_le_mul_of_nonneg_right hcS hC]

end SigmaModel.LiftInitial

