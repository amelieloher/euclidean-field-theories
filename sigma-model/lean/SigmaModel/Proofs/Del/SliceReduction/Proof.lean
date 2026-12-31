module

public import SigmaModel.Statements.Del.Balls
public import SigmaModel.Proofs.Del.SliceReduction.Fibres
public import SigmaModel.Proofs.Del.SliceReduction.Measurable
public import SigmaModel.Proofs.Hist.ObservationKernel.Tools
public import SigmaModel.Proofs.Grad.PrefixPath.Tangent

/-!
# `DelSliceReduction.Stmt`, P2:L3927–3932

The uniform product law splits into the exterior of `P` and the spins on `P`, so the
compact law is the mixture of the fibre laws `sliceLaw` over the exterior. A pair with
both marginals below the compact law and agreeing off `P` is the mixture of pairs on the
fibres, and the fibre estimate integrates.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.DelSliceReduction

open SigmaModel.Compact SigmaModel.Del SigmaModel.Grad SigmaModel.Hist

variable {R : ℕ} [NeZero R]

private theorem isProbabilityMeasure_uniform :
    IsProbabilityMeasure (productUnif (Site R R) 3) := by
  have := isProbabilityMeasure_sphUnif (n := 3) (by norm_num)
  unfold productUnif
  infer_instance

omit [NeZero R] in
private theorem measurable_glue (P : Finset (Site R R)) :
    Measurable fun z : Spins R 3 × Spins R 3 => Del.glue P z.1 z.2 := by
  refine Measurable.of_eval fun x => ?_
  by_cases h : x ∈ P
  · simp only [Del.glue, Finset.piecewise_eq_of_mem _ _ _ h]
    exact (measurable_pi_apply x).comp measurable_snd
  · simp only [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ h]
    exact (measurable_pi_apply x).comp measurable_fst

/-- Exterior and interior drawn independently give the uniform law. -/
private theorem lintegral_glue (P : Finset (Site R R)) {F : Spins R 3 → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ q, F q ∂productUnif (Site R R) 3 =
      ∫⁻ x, ∫⁻ s, F (Del.glue P x s) ∂productUnif (Site R R) 3 ∂productUnif (Site R R) 3 := by
  have := isProbabilityMeasure_sphUnif (n := 3) (by norm_num)
  have := isProbabilityMeasure_uniform (R := R)
  have h : ((productUnif (Site R R) 3).prod (productUnif (Site R R) 3)).map
      (fun z => Del.glue P z.1 z.2) = productUnif (Site R R) 3 :=
    map_piecewise_prod (fun _ : Site R R => sphUnif 3) P
  conv_lhs => rw [← h]
  rw [lintegral_map hF (measurable_glue P), lintegral_prod]
  exact (hF.comp (measurable_glue P)).aemeasurable

private theorem measurable_compactWeight (t : Tests) (b : ℝ) (U : Spins R 3 → ℝ)
    (hU : ContinuousOn U (chart t.τ)) : Measurable (compactWeight t b U) := by
  classical
  have hopen : MeasurableSet (chart (R := R) (n := 3) t.τ) :=
    (CompactLaws.isOpen_chart t.τ).measurableSet
  have h : ContinuousOn
      (fun q => Real.exp (-b * (U q + t.V q)) * ∏ x, t.χ q x) (chart t.τ) := by
    refine (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (hU.add (CompactLaws.continuous_V t).continuousOn))).mul ?_
    exact (continuous_finsetProd _ fun x _ => CompactLaws.continuous_χ t x).continuousOn
  have e : compactWeight t b U = (chart t.τ).piecewise
      (fun q => Real.exp (-b * (U q + t.V q)) * ∏ x, t.χ q x) (fun _ => 0) := by
    funext q
    unfold compactWeight Set.piecewise
    split_ifs <;> rfl
  rw [e]
  exact h.measurable_piecewise continuousOn_const hopen

omit [NeZero R] in
private theorem measurableSet_agreesOff (P : Finset (Site R R)) :
    MeasurableSet {z : Spins R 3 × Spins R 3 | agreesOff P z.1 z.2} := by
  have h : {z : Spins R 3 × Spins R 3 | agreesOff P z.1 z.2} =
      ⋂ x : Site R R, ⋂ (_ : x ∉ P), {z | z.1 x = z.2 x} := by
    ext z
    simp only [agreesOff, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  refine .iInter fun x => .iInter fun _ => ?_
  exact (isClosed_eq ((continuous_apply x).comp continuous_fst)
    ((continuous_apply x).comp continuous_snd)).measurableSet

/-- The compact law is the mixture of the fibre laws over the exterior; `c` fills `P`. -/
private theorem compactLaw_eq_mixture (t : Tests) (b : ℝ) (U : Spins R 3 → ℝ)
    (hU : ContinuousOn U (chart t.τ)) (P : Finset (Site R R)) (c : Spins R 3) :
    Measurable (fun e => sliceLaw t b U P e) ∧
    ∀ T : Set (Spins R 3 × Spins R 3), MeasurableSet T →
      compactLaw t b U ((fun q => (Del.glue P q c, q)) ⁻¹' T) =
        ∫⁻ e, sliceLaw t b U P e (Prod.mk e ⁻¹' T)
          ∂(productUnif (Site R R) 3).map (fun q => Del.glue P q c) := by
  have := isProbabilityMeasure_sphUnif (n := 3) (by norm_num)
  have := isProbabilityMeasure_uniform (R := R)
  set u := productUnif (Site R R) 3 with hu
  set ρ : Spins R 3 → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (compactWeight t b U q / compactZ t b U) with hρ_def
  have hρ : Measurable ρ := ((measurable_compactWeight t b U hU).div_const _).ennreal_ofReal
  set r : Spins R 3 → Spins R 3 := fun q => Del.glue P q c with hr_def
  have hr : Measurable r := (measurable_glue P).comp (measurable_id.prodMk measurable_const)
  have hglue : ∀ x y : Spins R 3, Del.glue P (r x) y = Del.glue P x y := by
    intro x y
    funext z
    by_cases hz : z ∈ P <;> simp [hr_def, Del.glue, hz]
  have hread : ∀ x y : Spins R 3, r (Del.glue P x y) = r x := by
    intro x y
    funext z
    by_cases hz : z ∈ P <;> simp [hr_def, Del.glue, hz]
  have hslice : ∀ (e : Spins R 3) (F : Spins R 3 → ℝ≥0∞), Measurable F →
      ∫⁻ q, F q ∂sliceLaw t b U P e = ∫⁻ y, ρ (Del.glue P e y) * F (Del.glue P e y) ∂u := by
    intro e F hF
    have hg : Measurable (Del.glue P e) := (measurable_glue P).comp measurable_prodMk_left
    change ∫⁻ q, F q ∂(u.map (Del.glue P e)).withDensity ρ = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hρ hF]
    exact lintegral_map (hρ.mul hF) hg
  have hL : Measurable fun e => sliceLaw t b U P e := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have e1 : ∀ e, sliceLaw t b U P e A =
        ∫⁻ y, ρ (Del.glue P e y) * A.indicator 1 (Del.glue P e y) ∂u := by
      intro e
      rw [← lintegral_indicator_one hA, hslice e _ (measurable_one.indicator hA)]
    simp only [e1]
    exact Measurable.lintegral_prod_right'
      (f := fun z => ρ (Del.glue P z.1 z.2) * A.indicator 1 (Del.glue P z.1 z.2))
      ((hρ.mul (measurable_one.indicator hA)).comp (measurable_glue P))
  refine ⟨hL, fun T hT => ?_⟩
  have hpre : MeasurableSet ((fun q => (r q, q)) ⁻¹' T) := (hr.prodMk measurable_id) hT
  have hmk : Measurable fun e => sliceLaw t b U P e (Prod.mk e ⁻¹' T) := by
    have e1 : ∀ e, sliceLaw t b U P e (Prod.mk e ⁻¹' T) =
        ∫⁻ y, ρ (Del.glue P e y) * T.indicator 1 (e, Del.glue P e y) ∂u := by
      intro e
      rw [← lintegral_indicator_one (measurable_prodMk_left hT)]
      exact hslice e _ (measurable_one.indicator (measurable_prodMk_left hT))
    simp only [e1]
    refine Measurable.lintegral_prod_right'
      (f := fun z => ρ (Del.glue P z.1 z.2) * T.indicator 1 (z.1, Del.glue P z.1 z.2))
      ((hρ.comp (measurable_glue P)).mul ?_)
    exact (measurable_one.indicator hT).comp (measurable_fst.prodMk (measurable_glue P))
  have hF : Measurable fun q => ρ q * T.indicator 1 (r q, q) :=
    hρ.mul ((measurable_one.indicator hT).comp (hr.prodMk measurable_id))
  calc compactLaw t b U ((fun q => (r q, q)) ⁻¹' T)
      = ∫⁻ q, ρ q * T.indicator 1 (r q, q) ∂u := by
        change (u.withDensity ρ) _ = _
        rw [withDensity_apply _ hpre, ← lintegral_indicator hpre]
        refine lintegral_congr fun q => ?_
        by_cases h : (r q, q) ∈ T <;> simp [h]
    _ = ∫⁻ x, ∫⁻ y, ρ (Del.glue P x y) *
          T.indicator 1 (r (Del.glue P x y), Del.glue P x y) ∂u ∂u := lintegral_glue P hF
    _ = ∫⁻ x, sliceLaw t b U P (r x) (Prod.mk (r x) ⁻¹' T) ∂u := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_indicator_one (measurable_prodMk_left hT),
          hslice (r x) _ (measurable_one.indicator (measurable_prodMk_left hT))]
        refine lintegral_congr fun y => ?_
        rw [hglue, hread]
        rfl
    _ = ∫⁻ e, sliceLaw t b U P e (Prod.mk e ⁻¹' T) ∂u.map r := (lintegral_map hmk hr).symm

end SigmaModel.DelSliceReduction

namespace SigmaModel

open Compact Grad Del Hist DelSliceReduction

theorem DelSliceReduction.proof : DelSliceReduction.Stmt := by
  intro t _ C rate _ _ ψ _ D s _ _ frame hframe R _ _ _ b U _ hU _ hprob P faces _ pair h₁ h₂
    hag S hS hSae f hf _ _ B₁ B₂ hfib
  have c : Spins R 3 := fun _ => ⟨EuclideanSpace.single 0 1, by simp⟩
  have hUc : ContinuousOn U (chart t.τ) :=
    HistoryObservationKernel.continuousOn_of_normalizedExtension hU.1.continuousOn
  have := isProbabilityMeasure_sphUnif (n := 3) (by norm_num)
  have := isProbabilityMeasure_uniform (R := R)
  -- the base point of a configuration: its exterior, filled with `c` on `P`
  set r : Spins R 3 → Spins R 3 := fun q => Del.glue P q c with hr_def
  have hr : Measurable r := (measurable_glue P).comp (measurable_id.prodMk measurable_const)
  set μ := (productUnif (Site R R) 3).map r with hμ
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.map_apply hr .univ]
    exact measure_lt_top _ _
  obtain ⟨hL, hdis⟩ := compactLaw_eq_mixture t b U hUc P c
  have hbind : ∀ F : Spins R 3 → ℝ≥0∞, Measurable F →
      ∫⁻ e, ∫⁻ q, F q ∂sliceLaw t b U P e ∂μ = ∫⁻ q, F q ∂compactLaw t b U := by
    intro F hF
    have h : μ.bind (fun e => sliceLaw t b U P e) = compactLaw t b U := by
      ext A hA
      rw [Measure.bind_apply hA hL.aemeasurable]
      exact (hdis (Prod.snd ⁻¹' A) (measurable_snd hA)).symm
    rw [← h, Measure.lintegral_bind hL.aemeasurable hF.aemeasurable]
  have hrag : ∀ᵐ z ∂pair, r z.1 = r z.2 := by
    filter_upwards [hag] with z hz
    funext x
    by_cases hx : x ∈ P
    · simp [hr_def, Del.glue, hx]
    · simp [hr_def, Del.glue, hx, hz x hx]
  have : Nonempty (Spins R 3) := ⟨c⟩
  obtain ⟨ν, hint, haeW, hmarg⟩ := exists_fibre_pairs μ (fun e => sliceLaw t b U P e) hL
    (compactLaw t b U) r hr hdis pair h₁ h₂ hrag
  -- the support condition on the fibres
  have hW : MeasurableSet {p : Spins R 3 × (Spins R 3 × Spins R 3) |
      p.2 ∈ S ∧ agreesOff P p.1 p.2.1 ∧ agreesOff P p.1 p.2.2} := by
    refine (measurable_snd hS).inter (.inter ?_ ?_)
    · exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
        (measurableSet_agreesOff P)
    · exact (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
        (measurableSet_agreesOff P)
  have hsupp := haeW _ hW (by
    filter_upwards [hSae, hag] with z hz hz'
    refine ⟨hz, fun x hx => ?_, fun x hx => ?_⟩
    · simp [hr_def, Del.glue, hx]
    · simp [hr_def, Del.glue, hx, hz' x hx])
  -- the integrands of the two sides
  set F : Spins R 3 → ℝ≥0∞ := fun q => ENNReal.ofReal (∑ x ∈ P, complexSiteSq f q x) with hF_def
  have hF : Measurable F :=
    (Finset.measurable_sum _ fun x _ =>
      GradPrefixPathCost.measurable_complexSiteSq f x).ennreal_ofReal
  set G : Site R R → Spins R 3 → ℝ≥0∞ := fun p q => (∑ sign : Fin 2, ∫⁻ v, ENNReal.ofReal
    (‖f (insertionMap ψ (D*s) s frame p (baseSite D s p) v sign q) - f q‖ ^ 2)
    ∂sphUnif 2) / 2 with hG_def
  have hG : ∀ p, Measurable ((insertionEvent D s p).indicator (G p)) := fun p =>
    (measurable_insertionTerm ψ (D*s) s frame hframe.1 p _ f hf).indicator
      (measurableSet_insertionEvent D s p)
  have hcost : ∀ κ : Measure (Spins R 3),
      insertionCostOn ψ D s frame (baseSite D s) κ f faces =
        ∑ p ∈ faces, ∫⁻ q, (insertionEvent D s p).indicator (G p) q ∂κ := by
    intro κ
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (lintegral_indicator (measurableSet_insertionEvent D s p) _).symm
  have hm1 : ∀ H : Spins R 3 → ℝ≥0∞, Measurable H →
      Measurable fun e => ∫⁻ q, H q ∂sliceLaw t b U P e := fun H hH =>
    (Measure.measurable_lintegral hH).comp hL
  have hc : Measurable fun z : Spins R 3 × Spins R 3 =>
      ENNReal.ofReal (‖f z.1 - f z.2‖ ^ 2) :=
    (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
  calc pairCost f pair = ∫⁻ e, pairCost f (ν e) ∂μ := hint _ hc
    _ ≤ ∫⁻ e, B₁ * (∫⁻ q, F q ∂sliceLaw t b U P e) +
          B₂ * ∑ p ∈ faces, ∫⁻ q, (insertionEvent D s p).indicator (G p) q
            ∂sliceLaw t b U P e ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsupp, hmarg] with e he hm
        rw [← hcost]
        exact hfib e (ν e) hm.1 hm.2 he
    _ = B₁ * (∫⁻ q, F q ∂compactLaw t b U) +
          B₂ * insertionCostOn ψ D s frame (baseSite D s) (compactLaw t b U) f faces := by
        rw [lintegral_add_left ((hm1 F hF).const_mul B₁),
          lintegral_const_mul B₁ (hm1 F hF),
          lintegral_const_mul B₂ (Finset.measurable_sum _ fun p _ => hm1 _ (hG p)),
          lintegral_finsetSum _ fun p _ => hm1 _ (hG p), hbind F hF, hcost]
        congr 2
        exact Finset.sum_congr rfl fun p _ => hbind _ (hG p)

end SigmaModel
