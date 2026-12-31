module

public import SigmaModel.Proofs.Point.ConditionalWave.Restrictions
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Field
public import SigmaModel.Proofs.FormCalc.Response.Graph

/-!
# Conditional graph projections at unit speed, L7407

Measurable fibre minimizers are pulled back along the exterior and interior coordinates.
The construction adapts the representatives in Cost/Adjoint/Representatives.lean.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.ConditionalWave

open Bg FormCalc

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)}
  (Q : Finset (Site t w))

local notation "Ω" => Config (Site t w) n
local notation "ν" => condLaw β Q
local notation "G" => FormCalc.partialGraph μ (Q : Set (Site t w))

/-- The partial graph is closed by its definition as a closure. -/
theorem partial_complete (μ : Measure (Config (Site t w) n)) (Q : Finset (Site t w)) :
    CompleteSpace (FormCalc.partialGraph μ (Q : Set (Site t w))) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

attribute [local instance] partial_complete

@[expose] noncomputable def fibreProjection (f : FunL2 μ) (η : Ω) :=
  minPair (extGraph ℂ (ν η) (fun _ => 1) 0)
    (cls (ν η) fun q => funArr (f (glue Q q η)))

private theorem raw_representatives (hn : 0 < n) (f : FunL2 μ) :
    ∃ (Y : Ω → ℂ) (D : Ω → Q → EuclideanSpace ℂ (Fin n)),
      Measurable Y ∧ (∀ x, Measurable fun q => D q x) ∧
      ∀ η, IsClass (fibreProjection Q (β := β) f η).fst
          (fun q => funArr (Y (glue Q q η))) ∧
        IsClass (fibreProjection Q (β := β) f η).snd
          (fun q => oneArr fun x i => D (glue Q q η) x i) := by
  classical
  obtain ⟨κ, hκ, hk⟩ := CondLawKernel.proof n t w hn β Q
  let := hκ
  have := isProbabilityMeasure_sphUnif hn
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphUnif n)
  let X := Config {x : Site t w // x ∉ Q} n
  let base (ξ : X) (x : Site t w) : Sph n :=
    if h : x ∉ Q then ξ ⟨x, h⟩ else s
  have hb : Measurable base := by
    apply Measurable.of_eval
    intro x
    by_cases h : x ∉ Q
    · simpa [base, h] using (measurable_pi_apply (⟨x, h⟩ : {x // x ∉ Q}) :
        Measurable (fun ξ : X => ξ ⟨x, h⟩))
    · simp only [base, dite_eq_right h]
      exact measurable_const
  have hext : Measurable (exterior Q : Ω → X) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  have hrestrict (η : Ω) (q : Config Q n) : Q.restrict (glue Q q η) = q := by
    funext x
    exact glue_of_mem q η x.property
  have houter (η : Ω) (q : Config Q n) : exterior Q (glue Q q η) = exterior Q η := by
    funext x
    exact glue_of_notMem q η x.property
  have hbase (η : Ω) (q : Config Q n) : glue Q q (base (exterior Q η)) = glue Q q η := by
    funext x
    by_cases hx : x ∈ Q <;> simp [glue, base, exterior, hx]
  let W (z : X × Config Q n) : Idx Q n 0 → ℂ := funArr (f (glue Q z.2 (base z.1)))
  have hW : Measurable W := by
    apply Measurable.of_eval
    intro J
    change Measurable fun z : X × Config Q n => f (glue Q z.2 (base z.1))
    exact (Lp.stronglyMeasurable f).measurable.comp
      ((LawKernel.continuous_glue_joint Q).measurable.comp
        ((hb.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨Y, T, hY, hT, hrep⟩ := FibreFields.exists_joint_representatives
    κ (fun _ => inferInstance) (fun _ => 1) W hW
  let J₀ : Idx Q n 0 := fun k => k.elim0
  let y (q : Ω) := Y (exterior Q q, Q.restrict q) J₀
  let d (q : Ω) (x : Q) : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 fun i => T (exterior Q q, Q.restrict q) (fun _ => (x, i))
  have hmap : Measurable (fun q : Ω => (exterior Q q, Q.restrict q)) :=
    hext.prodMk (Finset.measurable_restrict Q)
  refine ⟨y, d, (measurable_pi_apply J₀).comp (hY.comp hmap), ?_, ?_⟩
  · intro x
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    exact Measurable.of_eval fun i => (measurable_pi_apply _).comp (hT.comp hmap)
  · intro η
    have hA : (fun q => W (exterior Q η, q)) = fun q => funArr (f (glue Q q η)) := by
      funext q
      simp only [W, hbase]
    have h := hrep (exterior Q η)
    dsimp only at h
    rw [hk η, hA] at h
    change IsClass (fibreProjection Q f η).fst _ ∧
      IsClass (fibreProjection Q f η).snd _ at h
    refine ⟨?_, ?_⟩
    · apply h.1.trans
      filter_upwards [] with q
      congr 1
      funext J
      have he : J = J₀ := Subsingleton.elim _ _
      simp [y, houter, hrestrict, funArr, he]
    · apply h.2.trans
      filter_upwards [] with q
      congr 1
      funext J
      have he : (fun _ => J 0) = J := funext fun k => congrArg J (by omega)
      simp [d, houter, hrestrict, oneArr, he]

private theorem cls_norm_bound {ι : Type*} [Fintype ι] {p : ℕ}
    {m : Measure (Config ι n)} (A : Config ι n → Idx ι n p → ℂ) :
    ENNReal.ofReal (‖cls m A‖ ^ 2) ≤ ∫⁻ q, ENNReal.ofReal (‖arr (A q)‖ ^ 2) ∂m := by
  classical
  by_cases h : MemLp (fun q => arr (A q)) 2 m
  · rw [cls, dite_eq_left h]
    apply le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      ((formSpace ℂ m p).norm_orthogonalProjectionOnto_apply_le (h.toLp _)) 2))
    rw [lp_lintegral_sq]
    exact le_of_eq (lintegral_congr_ae (h.coeFn_toLp.mono fun q hq =>
      congrArg (fun v => ENNReal.ofReal (‖v‖ ^ 2)) hq))
  · simp [cls, h]

private theorem projection_bounds (f : FunL2 μ) (η : Ω) :
    ENNReal.ofReal (‖(fibreProjection Q (β := β) f η).fst‖ ^ 2) ≤
      ∫⁻ q, ENNReal.ofReal (‖f (glue Q q η)‖ ^ 2) ∂ν η ∧
    ENNReal.ofReal (‖(fibreProjection Q (β := β) f η).snd‖ ^ 2) ≤
      ∫⁻ q, ENNReal.ofReal (‖f (glue Q q η)‖ ^ 2) ∂ν η := by
  let U := cls (ν η) (fun q => funArr (f (glue Q q η)))
  let P := fibreProjection Q (β := β) f η
  have hP : ‖P‖ ≤ ‖U‖ := by
    unfold P fibreProjection minPair
    exact ((extGraph ℂ (ν η) (fun _ => 1) 0).norm_starProjection_apply_le
      (WithLp.toLp 2 (U, 0))).trans_eq (by simp)
  have hU := cls_norm_bound (m := ν η) (fun q => funArr (f (glue Q q η)))
  simp_rw [scalarArray_norm_sq_raw] at hU
  refine ⟨?_, ?_⟩
  · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      ((WithLp.norm_fst_le _ P).trans hP) 2)).trans hU
  · exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      ((WithLp.norm_snd_le _ P).trans hP) 2)).trans hU

private theorem raw_memLp (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (f : FunL2 μ) (Y : Ω → ℂ) (D : Ω → Q → EuclideanSpace ℂ (Fin n))
    (hY : Measurable Y) (hD : ∀ x, Measurable fun q => D q x)
    (hrep : ∀ η, IsClass (fibreProjection Q (β := β) f η).fst
        (fun q => funArr (Y (glue Q q η))) ∧
      IsClass (fibreProjection Q (β := β) f η).snd
        (fun q => oneArr fun x i => D (glue Q q η) x i)) [SFinite μ] :
    MemLp Y 2 μ ∧ MemLp (extendField Q D) 2 (μ.prod Measure.count) := by
  have h₀ (η : Ω) :
      (∫⁻ q, ENNReal.ofReal (‖Y (glue Q q η)‖ ^ 2) ∂ν η) ≤
        ∫⁻ q, ENNReal.ofReal (‖f (glue Q q η)‖ ^ 2) ∂ν η := by
    have he := class_lintegral_sq (hrep η).1
    simp_rw [scalarArray_norm_sq_raw] at he
    rw [← he]
    exact (projection_bounds Q f η).1
  have h₁ (η : Ω) :
      (∫⁻ q, ENNReal.ofReal (‖arr (oneArr fun x i => D (glue Q q η) x i)‖ ^ 2) ∂ν η) ≤
        ∫⁻ q, ENNReal.ofReal (‖f (glue Q q η)‖ ^ 2) ∂ν η := by
    rw [← class_lintegral_sq (hrep η).2]
    exact (projection_bounds Q f η).2
  have hF := CostAdjoint.lintegral_cond Q hn hμ
    (fun q => ENNReal.ofReal (‖f q‖ ^ 2))
    ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal
  have hfin : (∫⁻ q, ENNReal.ofReal (‖f q‖ ^ 2) ∂μ) ≠ ∞ := by
    rw [← lp_lintegral_sq]
    exact ENNReal.ofReal_ne_top
  have hDarr : Measurable fun q => arr (oneArr fun x i => D q x i) := by
    apply FibreFields.continuous_arr.measurable.comp
    exact Measurable.of_eval fun J => (PiLp.continuous_apply 2 _ (J 0).2).measurable.comp
      (hD (J 0).1)
  refine ⟨memLp_of_lintegral_sq_ne_top hY.aestronglyMeasurable ?_,
    memLp_of_lintegral_sq_ne_top (extendField_measurable Q D hD).aestronglyMeasurable ?_⟩
  · rw [← CostAdjoint.lintegral_cond Q hn hμ _ (hY.norm.pow_const 2).ennreal_ofReal]
    exact ne_top_of_le_ne_top (hF.symm ▸ hfin) (lintegral_mono h₀)
  · rw [extendField_lintegral Q D hD,
      ← CostAdjoint.lintegral_cond Q hn hμ _ (hDarr.norm.pow_const 2).ennreal_ofReal]
    exact ne_top_of_le_ne_top (hF.symm ▸ hfin) (lintegral_mono h₁)

private theorem exists_candidate [IsProbabilityMeasure μ]
    (hPF : FormCalc.PartialFibre.Stmt)
    (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ) (f : FunL2 μ) :
    ∃ p : RangeState μ, p ∈ G ∧
      (∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ Q → p.snd z = 0) ∧
      ∀ᵐ η ∂μ, IsClass (fibreProjection Q (β := β) f η).fst
          (fun q => funArr (p.fst (glue Q q η))) ∧
        IsClass (fibreProjection Q (β := β) f η).snd
          (fun q => oneArr fun x i => p.snd (glue Q q η, (x : Site t w)) i) := by
  obtain ⟨Y, D, hY, hD, hrep⟩ := raw_representatives Q (β := β) hn f
  obtain ⟨hYL, hDL⟩ := raw_memLp Q hn hμ f Y D hY hD hrep
  let a : FunL2 μ := hYL.toLp Y
  let b : FormL2 μ := hDL.toLp (extendField Q D)
  have hb : ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ Q → b z = 0 := by
    filter_upwards [hDL.coeFn_toLp] with z hz h
    change b z = extendField Q D z at hz
    rw [hz]
    simp [extendField, h]
  have hclass : ∀ᵐ η ∂μ, IsClass (fibreProjection Q (β := β) f η).fst
          (fun q => funArr (a (glue Q q η))) ∧
        IsClass (fibreProjection Q (β := β) f η).snd
          (fun q => oneArr fun x i => b (glue Q q η, (x : Site t w)) i) := by
    have hb' := (Measure.ae_ae_of_ae_prod hDL.coeFn_toLp).mono fun q hq =>
      Measure.ae_count_iff.mp hq
    filter_upwards [ae_glue hn Q hμ hYL.coeFn_toLp, ae_glue hn Q hμ hb'] with η ha hd
    refine ⟨(hrep η).1.trans ?_, (hrep η).2.trans ?_⟩
    · filter_upwards [ha] with q hq
      change a (glue Q q η) = Y (glue Q q η) at hq
      rw [hq]
    · filter_upwards [hd] with q hq
      apply PiLp.ext
      intro J
      have he := hq ((J 0).1 : Site t w)
      change b (glue Q q η, (J 0).1) = extendField Q D (glue Q q η, (J 0).1) at he
      rw [show extendField Q D (glue Q q η, (J 0).1) = D (glue Q q η) (J 0).1 by
        simp [extendField, (J 0).1.property]] at he
      simp [arr, oneArr, he]
  refine ⟨WithLp.toLp 2 (a, b), ?_, hb, hclass⟩
  apply (hPF n t w hn β μ Q hμ a b).mpr
  refine ⟨hb, ?_⟩
  filter_upwards [hclass] with η hη
  dsimp only
  rw [class_eq_of_rep hη.1, class_eq_of_rep hη.2]
  exact ⟨hη.1, hη.2, Response.minPair_mem _ _⟩

/-- Scalar restriction is square integrable and agrees with the degree-zero class. -/
theorem scalar_class_ae (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ)
    (f : FunL2 μ) :
    ∀ᵐ η ∂μ, IsClass (cls (ν η) fun q => funArr (f (glue Q q η)))
      (fun q => funArr (f (glue Q q η))) := by
  filter_upwards [ae_memLp_glue hn Q hμ f (Lp.stronglyMeasurable f).measurable (Lp.memLp f)]
    with η hη
  have hc := functionIso_class (hη.toLp _) _ hη.coeFn_toLp
  rw [← class_eq_of_rep hc] at hc
  exact hc

private theorem scalar_sub_norm {ι : Type*} [Fintype ι] {m : Measure (Config ι n)}
    {A B : Config ι n → ℂ} {U V : FormSp ℂ m 0}
    (hU : IsClass U (fun q => funArr (A q))) (hV : IsClass V (fun q => funArr (B q))) :
    ENNReal.ofReal (‖U - V‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖A q - B q‖ ^ 2) ∂m := by
  rw [← Penalty.functionIso.symm.norm_map (U - V), map_sub, lp_lintegral_sq]
  apply lintegral_congr_ae
  filter_upwards [scalar_rep hU, scalar_rep hV,
    Lp.coeFn_sub (Penalty.functionIso.symm U) (Penalty.functionIso.symm V)] with q hq hq' he
  change ENNReal.ofReal (‖(Penalty.functionIso.symm U - Penalty.functionIso.symm V) q‖ ^ 2) =
    ENNReal.ofReal (‖A q - B q‖ ^ 2)
  rw [he, Pi.sub_apply, hq, hq']

private theorem fibre_distance_integral [SFinite μ]
    (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ) (f : FunL2 μ)
    (p : RangeState μ)
    (hp : ∀ᵐ z ∂μ.prod Measure.count, z.2 ∉ Q → p.snd z = 0)
    (V : ∀ η : Ω, WithLp 2 (FormSp ℂ (ν η) 0 × FormSp ℂ (ν η) 1))
    (hV : ∀ᵐ η ∂μ, IsClass (V η).fst (fun q => funArr (p.fst (glue Q q η))) ∧
      IsClass (V η).snd (fun q => oneArr fun x i => p.snd (glue Q q η, (x : Site t w)) i)) :
    ENNReal.ofReal (‖WithLp.toLp 2 (f, (0 : FormL2 μ)) - p‖ ^ 2) =
      ∫⁻ η, ENNReal.ofReal (‖WithLp.toLp 2
        (cls (ν η) fun q => funArr (f (glue Q q η)), (0 : FormSp ℂ (ν η) 1)) - V η‖ ^ 2) ∂μ := by
  let H (q : Ω) := ENNReal.ofReal (‖f q - p.fst q‖ ^ 2)
  let J (q : Ω) := ENNReal.ofReal (‖GradientFibre.gradientArray Q p.snd q‖ ^ 2)
  have hH : Measurable H := (((Lp.stronglyMeasurable f).measurable.sub
    (Lp.stronglyMeasurable p.fst).measurable).norm.pow_const 2).ennreal_ofReal
  have hJ : Measurable J :=
    ((GradientFibre.measurable_gradientArray Q p.snd).norm.pow_const 2).ennreal_ofReal
  have he₀ : ENNReal.ofReal (‖f - p.fst‖ ^ 2) = ∫⁻ q, H q ∂μ := by
    rw [lp_lintegral_sq]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub f p.fst] with q hq
    change ENNReal.ofReal (‖(f - p.fst) q‖ ^ 2) = H q
    rw [hq]
    rfl
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ENNReal.ofReal (‖f - p.fst‖ ^ 2 + ‖0 - p.snd‖ ^ 2) = _
  rw [zero_sub, norm_neg, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), he₀,
    supported_array_norm Q p.snd hp, ← lintegral_add_left hH]
  change (∫⁻ q, H q + J q ∂μ) = _
  rw [← CostAdjoint.lintegral_cond Q hn hμ (fun q => H q + J q) (hH.add hJ)]
  apply lintegral_congr_ae
  filter_upwards [scalar_class_ae Q hn hμ f, hV] with η hu hv
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change _ = ENNReal.ofReal
    (‖cls (ν η) (fun q => funArr (f (glue Q q η))) - (V η).fst‖ ^ 2 +
      ‖0 - (V η).snd‖ ^ 2)
  rw [zero_sub, norm_neg, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    scalar_sub_norm hu hv.1, class_lintegral_sq hv.2]
  have hHg : Measurable (fun q => H (glue Q q η)) :=
    hH.comp (continuous_glue Q η).measurable
  rw [lintegral_add_left hHg]
  have he (q : Ω) : GradientFibre.gradientArray Q p.snd q =
      arr (oneArr fun (x : Q) i => p.snd (q, (x : Site t w)) i) := by
    apply PiLp.ext
    intro I
    rw [GradientFibre.gradientArray_apply]
    simp [arr, oneArr]
  simp only [H, J, he]

private theorem projection_distance_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (x y : H) (hy : y ∈ K) : ‖x - K.starProjection x‖ ≤ ‖x - y‖ := by
  rw [K.starProjection_minimal]
  change _ ≤ ‖x - (⟨y, hy⟩ : K)‖
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ _

private theorem projection_eq_of_distance_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (x y : H) (hy : y ∈ K) (hle : ‖x - y‖ ^ 2 ≤ ‖x - K.starProjection x‖ ^ 2) :
    y = K.starProjection x := by
  have horth := K.starProjection_inner_eq_zero x (K.starProjection x - y)
    (K.sub_mem (K.starProjection_apply_mem _) hy)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsum : x - K.starProjection x + (K.starProjection x - y) = x - y := by abel
  rw [hsum] at he
  have hz : ‖K.starProjection x - y‖ = 0 := by nlinarith [norm_nonneg (K.starProjection x - y)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- The graph projection of a scalar disintegrates into the fibre graph projections. -/
theorem projection_restrict [IsProbabilityMeasure μ]
    (hPF : FormCalc.PartialFibre.Stmt) (hn : 0 < n)
    (hμ : μ.bind (condUpdate β Q) = μ) (f : FunL2 μ) :
    letI : CompleteSpace G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let p := minPair G f
    ∀ᵐ η ∂μ, IsClass (fibreProjection Q (β := β) f η).fst
          (fun q => funArr (p.fst (glue Q q η))) ∧
        IsClass (fibreProjection Q (β := β) f η).snd
          (fun q => oneArr fun x i => p.snd (glue Q q η, (x : Site t w)) i) := by
  dsimp only
  let : CompleteSpace G := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let p₀ := minPair G f
  let V (η : Ω) := WithLp.toLp 2
    (cls (ν η) (fun q => funArr (p₀.fst (glue Q q η))),
      cls (ν η) (fun q => oneArr fun x i => p₀.snd (glue Q q η, (x : Site t w)) i))
  have hp₀ : p₀ ∈ G := Submodule.starProjection_apply_mem _ _
  obtain ⟨hs, hV⟩ := (hPF n t w hn β μ Q hμ p₀.fst p₀.snd).mp hp₀
  obtain ⟨p, hp, hps, hrep⟩ := exists_candidate Q hPF hn hμ f
  have h₀ := fibre_distance_integral Q hn hμ f p₀ hs V (hV.mono fun η hη => ⟨hη.1, hη.2.1⟩)
  have h₁ := fibre_distance_integral Q hn hμ f p hps (fibreProjection Q f) hrep
  have hle : ‖WithLp.toLp 2 (f, (0 : FormL2 μ)) - p‖ ^ 2 ≤
      ‖WithLp.toLp 2 (f, (0 : FormL2 μ)) - p₀‖ ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [h₁, h₀]
    apply lintegral_mono_ae
    filter_upwards [hV] with η hη
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact projection_distance_le (extGraph ℂ (ν η) (fun _ => 1) 0) _ (V η) hη.2.2
  have he : p = p₀ := projection_eq_of_distance_le G _ p hp hle
  rwa [he] at hrep

/-- Scalar L² class of the restriction, with the usual default outside L² fibres. -/
@[expose] noncomputable def scalarRead (f : FunL2 μ) (η : Ω) : FunL2 (ν η) :=
  Penalty.functionIso.symm (cls (ν η) fun q => funArr (f (glue Q q η)))

theorem scalarRead_ae (hn : 0 < n) (hμ : μ.bind (condUpdate β Q) = μ) (f : FunL2 μ) :
    ∀ᵐ η ∂μ, scalarRead Q (β := β) f η =ᵐ[ν η] fun q => f (glue Q q η) :=
  (scalar_class_ae Q hn hμ f).mono fun _ h => scalar_rep h

theorem resolvent_restrict [IsProbabilityMeasure μ]
    (hPF : FormCalc.PartialFibre.Stmt) (hn : 0 < n)
    (hμ : μ.bind (condUpdate β Q) = μ) (f : FunL2 μ) :
    ∀ᵐ η ∂μ,
      graphResolvent (gradGraph (ν η)) (scalarRead Q f η) =
        scalarRead Q (graphResolvent G f) η := by
  filter_upwards [projection_restrict Q hPF hn hμ f] with η hη
  have := isProbabilityMeasure_condLaw hn β Q η
  rw [Penalty.gradient_resolvent]
  simp only [scalarRead, LinearIsometryEquiv.apply_symm_apply]
  have he := class_eq_of_rep hη.1
  change cls (ν η) (fun q => funArr (graphResolvent G f (glue Q q η))) = _ at he
  rw [he]
  rfl

end SigmaModel.ConditionalWave
