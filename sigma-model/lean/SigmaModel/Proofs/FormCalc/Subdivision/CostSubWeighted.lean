module

public import SigmaModel.Proofs.FormCalc.Subdivision.Cells
public import SigmaModel.Proofs.FormCalc.Subdivision.Integral
public import SigmaModel.Proofs.FormCalc.Subdivision.Conditional
public import SigmaModel.Proofs.FormCalc.Subdivision.Measurable
public import SigmaModel.Proofs.Bg.Forms.Fibres.SmoothFormFix

/-! CostSubWeighted, L4753–L4756 and L5799: condition the smooth dual tests. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.FormCalc.Subdivision

open Bg.FibreFields

private structure Parent (𝕜 : Type) [RCLike 𝕜] (n t w : ℕ) where
  hn : 0 < n
  β : ℝ
  Q : Finset (Site t w)
  η : Config (Site t w) n
  d : Config Q n → ℝ
  hd : Measurable d
  hd₀ : ∀ q, 0 < d q
  finite : IsFiniteMeasure ((condLaw β Q η).withDensity fun q => ENNReal.ofReal (d q))
  sp : Site t w → ℝ
  U : Config (Site t w) n → Idx (Site t w) n 1 → 𝕜
  hU : Measurable U
  hLp : MemLp (fun q => arr (boxArr Q U η q)) 2
    ((condLaw β Q η).withDensity fun q => ENNReal.ofReal (d q))

private noncomputable def Parent.ν {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ}
    (P : Parent 𝕜 n t w) : Measure (Config P.Q n) :=
  (condLaw P.β P.Q P.η).withDensity fun q => ENNReal.ofReal (P.d q)

private structure Child {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ} (P : Parent 𝕜 n t w) where
  E : Finset (Site t w)
  sub : E ⊆ P.Q
  fix : ∀ q r, P.d (resample P.Q E P.η q r) = P.d q
  θ : ℝ

private noncomputable def Child.cost {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ}
    {P : Parent 𝕜 n t w} (C : Child P) (q : Config P.Q n) : ℝ :=
  minCost (fun x : C.E => C.θ * P.sp x) (boxCls P.β C.E P.U (glue P.Q q P.η))

private theorem measurable_boxArr {𝕜 : Type} [RCLike 𝕜] {n t w p : ℕ}
    (Q : Finset (Site t w)) (η : Config (Site t w) n)
    {U : Config (Site t w) n → Idx (Site t w) n p → 𝕜} (hU : Measurable U) :
    Measurable (boxArr Q U η) := by
  apply Measurable.of_eval
  intro J
  exact (measurable_pi_apply _).comp (hU.comp (continuous_glue Q η).measurable)

private theorem measurable_restrictComponents {𝕜 : Type} [RCLike 𝕜] {n t w p : ℕ}
    {Q E : Finset (Site t w)} (h : E ⊆ Q) :
    Measurable (restrictComponents (𝕜 := 𝕜) (n := n) (p := p) h) := by
  apply Measurable.of_eval
  intro J
  exact measurable_pi_apply _

private theorem memLp_restrict {𝕜 : Type} [RCLike 𝕜] {n t w p : ℕ}
    {Q E : Finset (Site t w)} (h : E ⊆ Q) (ν : Measure (Config Q n))
    (W : Config Q n → Idx Q n p → 𝕜) (hW : Measurable W)
    (hLp : MemLp (fun q => arr (W q)) 2 ν) :
    MemLp (fun q => arr (restrictComponents h (W q))) 2 ν :=
  hLp.of_le (continuous_arr.measurable.comp
    ((measurable_restrictComponents h).comp hW)).aestronglyMeasurable
      (.of_forall fun q => norm_restrict_le h (W q))

private theorem child_source {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ}
    {P : Parent 𝕜 n t w} (C : Child P) (q : Config P.Q n) (r : Config C.E n) :
    restrictComponents C.sub (boxArr P.Q P.U P.η (resample P.Q C.E P.η q r)) =
      boxArr C.E P.U (glue P.Q q P.η) r := by
  funext J
  simp only [restrictComponents, Function.comp_def, boxArr, glue_resample C.sub]; rfl

private theorem child_norm_fubini {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ}
    {P : Parent 𝕜 n t w} (C : Child P) :
    (∀ᵐ q ∂P.ν, MemLp (fun r => arr (boxArr C.E P.U (glue P.Q q P.η) r)) 2
      (condLaw P.β C.E (glue P.Q q P.η))) ∧ Integrable C.cost P.ν := by
  let W := boxArr P.Q P.U P.η
  have hW := measurable_boxArr P.Q P.η P.hU
  let F : Config P.Q n → ℝ := fun q => ‖arr (restrictComponents C.sub (W q))‖ ^ 2
  have hm := memLp_restrict C.sub P.ν W hW P.hLp
  have hFm : Measurable F := (continuous_arr.measurable.comp
    ((measurable_restrictComponents C.sub).comp hW)).norm.pow_const 2
  have hF : Integrable F P.ν := (memLp_two_iff_integrable_sq_norm
    hm.aestronglyMeasurable).mp hm
  obtain ⟨ha, hi, _⟩ := parent_fubini P.hn P.β C.sub P.η P.d P.hd P.hd₀ C.fix F hFm hF
  have he : ∀ᵐ q ∂P.ν, MemLp
      (fun r => arr (boxArr C.E P.U (glue P.Q q P.η) r)) 2
        (condLaw P.β C.E (glue P.Q q P.η)) := by
    filter_upwards [ha] with q hq
    apply (memLp_two_iff_integrable_sq_norm (continuous_arr.measurable.comp
      (measurable_boxArr C.E (glue P.Q q P.η) P.hU)).aestronglyMeasurable).mpr
    simpa only [F, W, child_source, Function.comp_def] using hq
  refine ⟨he, ?_⟩
  have hcost : Measurable C.cost :=
    (measurable_box_cost P.hn P.β C.E _ P.U P.hU).comp (continuous_glue P.Q P.η).measurable
  apply hi.mono' hcost.aestronglyMeasurable
  filter_upwards [he] with q hq
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [Child.cost, F, W, child_source, boxCls] using
    minCost_le_integral (fun x : C.E => C.θ * P.sp x) hq

private theorem child_smooth {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ}
    {P : Parent 𝕜 n t w} (C : Child P) (a : Smooth 𝕜 P.Q n 1) (q : Config P.Q n) :
    ∃ b : Smooth 𝕜 C.E n 1,
      (∀ r, b.val r = restrictComponents C.sub (a.val (resample P.Q C.E P.η q r))) ∧
      ∀ r J, b.ext (fun x : C.E => C.θ * P.sp x) r J =
        (C.θ : 𝕜) *
          restrictComponents C.sub (a.ext (fun x : P.Q => P.sp x)
            (resample P.Q C.E P.η q r)) J := by
  let s := incl C.sub
  have hs : Function.Injective s := fun _ _ h =>
    Subtype.ext (congrArg (fun x : P.Q => x.val) h)
  let e := resample P.Q C.E P.η q
  have hfix (r : Config C.E n) (x : C.E) : e r (s x) = r x :=
    glue_of_mem r (glue P.Q q P.η) x.property
  have hout (r : Config C.E n) (x : P.Q) (hx : x ∉ Set.range s) : e r x = q x := by
    have hx' : x.val ∉ C.E := fun hh => hx ⟨⟨x.val, hh⟩, rfl⟩
    change glue C.E r (glue P.Q q P.η) x.val = q x
    rw [glue_of_notMem _ _ hx', glue_of_mem _ _ x.property]
  obtain ⟨b, hb, hd⟩ := Bg.SmoothFormFix.proof 𝕜 P.Q C.E n 1 s hs q e hfix hout a
  refine ⟨b, fun r => funext (hb r), fun r J => ?_⟩
  have hscale : b.ext (fun x : C.E => C.θ * P.sp x) r J =
      (C.θ : 𝕜) * b.ext (fun x : C.E => P.sp x) r J := by
    simp only [Smooth.ext, RCLike.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hscale]
  exact congrArg ((C.θ : 𝕜) * ·) (hd (fun x : P.Q => P.sp x) r J)

private theorem child_density_eq {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ}
    {P : Parent 𝕜 n t w} (C : Child P) (a : Smooth 𝕜 P.Q n 1) (q : Config P.Q n) :
    ∃ b : Smooth 𝕜 C.E n 1, ∀ r,
      cellDensity C.sub C.θ (boxArr P.Q P.U P.η (resample P.Q C.E P.η q r))
          (a.val (resample P.Q C.E P.η q r))
          (a.ext (fun x : P.Q => P.sp x) (resample P.Q C.E P.η q r)) =
        testDensity (fun x : C.E => C.θ * P.sp x) (boxArr C.E P.U (glue P.Q q P.η)) b r := by
  obtain ⟨b, hb, hd⟩ := child_smooth C a q
  refine ⟨b, fun r => ?_⟩
  unfold cellDensity testDensity
  rw [child_source, ← hb]
  have h : arr (b.ext (fun x : C.E => C.θ * P.sp x) r) =
      (C.θ : 𝕜) • arr (restrictComponents C.sub
        (a.ext (fun x : P.Q => P.sp x) (resample P.Q C.E P.η q r))) := by
    apply PiLp.ext
    intro J
    simp [arr, hd, mul_left_comm, RCLike.real_smul_eq_coe_mul]
  rw [h, norm_smul, mul_pow, RCLike.norm_ofReal, sq_abs]

private theorem child_test_integrable {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ}
    {P : Parent 𝕜 n t w} (C : Child P) (a : Smooth 𝕜 P.Q n 1) :
    let F := fun q => cellDensity C.sub C.θ (boxArr P.Q P.U P.η q) (a.val q)
      (a.ext (fun x : P.Q => P.sp x) q)
    Measurable F ∧ Integrable F P.ν := by
  let : IsFiniteMeasure P.ν := P.finite
  let sp := fun x : P.Q => P.sp x
  let W := boxArr P.Q P.U P.η
  have hW := measurable_boxArr P.Q P.η P.hU
  have ha := (Bg.SmoothFormClass.proof 𝕜 P.Q n 1 a sp).2.1.measurable
  have hd := (Bg.SmoothFormClass.proof 𝕜 P.Q n 2 (a.d sp) sp).2.1.measurable
  rw [a.val_d] at hd
  have hmW := memLp_restrict C.sub P.ν W hW P.hLp
  obtain ⟨hca, hcd, _⟩ := (Bg.SmoothFormClass.proof 𝕜 P.Q n 1 a sp).2.2 P.ν
  have hmA := memLp_restrict C.sub P.ν a.val ha (class_memLp hca)
  have hmD := memLp_restrict C.sub P.ν (a.ext sp) hd (class_memLp hcd)
  have hmeas {p : ℕ} {Z : Config P.Q n → Idx P.Q n p → 𝕜} (hZ : Measurable Z) :
      Measurable (fun q => arr (restrictComponents C.sub (Z q))) :=
    continuous_arr.measurable.comp ((measurable_restrictComponents C.sub).comp hZ)
  have hpair := (continuous_inner (𝕜 := 𝕜)).measurable.comp
    ((hmeas hW).prodMk (hmeas ha))
  have hip : Integrable (fun q => ⟪arr (restrictComponents C.sub (W q)),
      arr (restrictComponents C.sub (a.val q))⟫_𝕜) P.ν := by
    apply (L2.integrable_inner (hmW.toLp _) (hmA.toLp _)).congr
    filter_upwards [hmW.coeFn_toLp, hmA.coeFn_toLp] with q hq hq'
    rw [hq, hq']
  have hir := (RCLike.reCLM (K := 𝕜)).integrable_comp hip
  have hina := (memLp_two_iff_integrable_sq_norm hmA.aestronglyMeasurable).mp hmA
  have hind := (memLp_two_iff_integrable_sq_norm hmD.aestronglyMeasurable).mp hmD
  have hreal := (RCLike.reCLM (K := 𝕜)).continuous.measurable.comp hpair
  exact ⟨((hreal.const_mul 2).sub ((hmeas ha).norm.pow_const 2)).sub
    (((hmeas hd).norm.pow_const 2).const_mul _),
    ((hir.const_mul 2).sub hina).sub (hind.const_mul _)⟩

private theorem child_test_le {𝕜 : Type} [RCLike 𝕜] {n t w : ℕ}
    {P : Parent 𝕜 n t w} (C : Child P) (a : Smooth 𝕜 P.Q n 1) :
    (∫ q, cellDensity C.sub C.θ (boxArr P.Q P.U P.η q) (a.val q)
      (a.ext (fun x : P.Q => P.sp x) q) ∂P.ν) ≤ ∫ q, C.cost q ∂P.ν := by
  let F := fun q => cellDensity C.sub C.θ (boxArr P.Q P.U P.η q) (a.val q)
    (a.ext (fun x : P.Q => P.sp x) q)
  obtain ⟨hm, hi⟩ := child_test_integrable C a
  obtain ⟨_, hinner, he⟩ := parent_fubini P.hn P.β C.sub P.η P.d P.hd P.hd₀ C.fix F hm hi
  obtain ⟨hLp, hc⟩ := child_norm_fubini C
  change (∫ q, (∫ r, F (resample P.Q C.E P.η q r) ∂condLaw P.β C.E
    (glue P.Q q P.η)) ∂P.ν) = ∫ q, F q ∂P.ν at he
  change (∫ q, F q ∂P.ν) ≤ _
  rw [← he]
  apply integral_mono_ae hinner hc
  filter_upwards [hLp] with q hq
  obtain ⟨b, hb⟩ := child_density_eq C a q
  let ν := condLaw P.β C.E (glue P.Q q P.η)
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw P.hn P.β C.E _
  change (∫ r, F (resample P.Q C.E P.η q r) ∂ν) ≤ C.cost q
  simp_rw [F, hb]
  rw [← testValue_eq_integral _ hq]
  exact (testValue_isLUB _ _).1 (Set.mem_range_self b)

end SigmaModel.FormCalc.Subdivision

namespace SigmaModel

open FormCalc FormCalc.Subdivision

theorem FormCalc.CostSubWeighted.proof : FormCalc.CostSubWeighted.Stmt := by
  classical
  intro 𝕜 _ n t w hn β Q η P K hK hfix I _ E hdis hE sp θ hθ U hU hs
  let d : Config Q n → ℝ := fun q => Real.exp (-K (ambient q))
  have hd : Continuous d := Real.continuous_exp.comp
    (hK.continuous.comp (continuous_pi fun x => continuous_subtype_val.comp
      (continuous_apply x))).neg
  have hd₀ (q) : 0 < d q := Real.exp_pos _
  let ν := (condLaw β Q η).withDensity fun q => ENNReal.ofReal (d q)
  intro ν₀ hLp cost
  let := isProbabilityMeasure_condLaw hn β Q η
  have hf : IsFiniteMeasure ν := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hd.continuousOn
    constructor
    rw [show ν = (condLaw β Q η).withDensity (fun q => ENNReal.ofReal (d q)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun q => ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (hB q (Set.mem_univ q)))).trans_lt (by simp)
  let : IsFiniteMeasure ν := hf
  let D : Parent 𝕜 n t w := ⟨hn, β, Q, η, d, hd.measurable, hd₀, hf, sp, U, hU, hLp⟩
  let C (i : I) : Child D :=
    ⟨E i, (hE i).1, fun q r => by
      change d (resample Q (E i) η q r) = d q
      unfold d
      apply congrArg (fun z : ℝ => Real.exp (-z))
      apply hfix
      intro x hx
      have he : x.val ∉ E i := fun he => Finset.disjoint_left.mp (hE i).2 he hx
      change (glue (E i) r (glue Q q η) x.val : Amb n) = q x
      rw [glue_of_notMem _ _ he, glue_of_mem _ _ x.property], θ i⟩
  change (∀ i, Integrable (C i).cost D.ν) ∧
    minCost (fun x : Q => sp x) (cls ν (boxArr Q U η)) ≤ ∑ i, ∫ q, (C i).cost q ∂D.ν
  refine ⟨fun i => (child_norm_fubini (C i)).2, ?_⟩
  apply (testValue_isLUB _ _).2
  rintro _ ⟨a, rfl⟩
  rw [testValue_eq_integral _ hLp]
  apply le_trans _ (Finset.sum_le_sum fun i _ => child_test_le (C i) a)
  rw [← integral_finsetSum]
  · apply integral_mono (testDensity_integrable _ hLp a)
      (integrable_finsetSum _ fun i _ => (child_test_integrable (C i) a).2)
    intro q
    apply density_le_cells E (fun i => (hE i).1) hdis θ hθ
    intro J hJ
    exact hs _ _ hJ
  · intro i _
    exact (child_test_integrable (C i) a).2

end SigmaModel
