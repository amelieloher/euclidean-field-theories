module

public import SigmaModel.Proofs.Euclid.ParamMoments.Zeroth
public import SigmaModel.Proofs.Euclid.ParamMoments.Propagator
public import SigmaModel.Proofs.Euclid.ParamMoments.TimeIntegral
public import SigmaModel.Proofs.Euclid.ParamMoments.ParameterJets
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
public import SigmaModel.Proofs.Euclid.Flow.Contraction
public import SigmaModel.Proofs.Euclid.Propagator.Exists

/-!
# EuclidParamUniformMoments

P2:L2627–2635. The finite-time Duhamel formula and the uniform
zeroth-order moment control furnish the induction on response orders.
-/

public section

open MeasureTheory Finset Filter Set
open scoped ENNReal NNReal Topology

namespace SigmaModel.ParamMoments

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {d : ℕ}

/-- A compact parameter region with common polynomial jet envelopes. -/
structure Region (U : Set (κ → ℝ)) (W : (κ → ℝ) → EuclidCoords ι d → ℝ)
    (K : Set (κ → ℝ)) : Prop where
  compact : IsCompact K
  subset : K ⊆ U
  jets : ∀ J, ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
    ∀ θ ∈ K, ∀ z, |euclidMixed W J θ z| ≤ C * (1 + ‖z‖) ^ k

theorem region_exists {U : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hW : EuclidParamTest U W) (θ : κ → ℝ) (hθ : θ ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ Region U W (Metric.closedBall θ ε) := by
  obtain ⟨r, hr, hrU, hJ⟩ := hW.2.2 θ hθ
  have hsub := Metric.closedBall_subset_ball (x := θ) (show r/2 < r by linarith)
  refine ⟨r/2, by positivity, isCompact_closedBall _ _, hsub.trans hrU, fun J => ?_⟩
  obtain ⟨C,k,hC,hb⟩ := hJ J
  exact ⟨C,k,hC,fun t ht => hb t (hsub ht)⟩

/-- The open inputs needed to use the deterministic response equation. -/
structure MomentInputs where
  normalize : EuclidNormalize.Stmt
  expectation : EuclidExpectationDerivative.Stmt
  invariant : EuclidFlowInvariant.Stmt
  contraction : EuclidFlowContraction.Stmt
  propagator : EuclidPropagatorExists.Stmt
  duhamel : EuclidParamDuhamel.Stmt

private theorem smaller_part {m : ℕ} {J D : Finset (Fin m)} (hD : D ⊆ J)
    (π : Finpartition (J \ D)) (hex : ¬ (D = ∅ ∧ π.parts = {J}))
    (B : π.parts) : B.1.card < J.card := by
  have hsub : B.1 ⊆ J := (π.subset B.2).trans sdiff_subset
  apply Finset.card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨hsub, fun heq => ?_⟩
  have hD0 : D = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxB : x ∈ B.1 := by rw [heq]; exact hD hx
    exact (mem_sdiff.mp (π.subset B.2 hxB)).2 hx
  have hπ : π.parts = {J} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    have hJ : J ∈ π.parts := (congrArg (fun A => A ∈ π.parts) heq).mp B.2
    refine ⟨hJ, fun A hA => ?_⟩
    obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hA
    have hxJ : x ∈ J := sdiff_subset (π.subset hA hx)
    exact π.eq_of_mem_parts hA hJ hx hxJ
  exact hex ⟨hD0,hπ⟩

variable {U K : Set (κ → ℝ)} {W : (κ → ℝ) → EuclidCoords ι d → ℝ}
  {N : EuclidNoise ι d} {X : EuclidParamFlow κ N}
  {γ b : ℝ}

private theorem flow_coord_measurable_time (hX : X.IsSolution N U W)
    (hU : IsOpen U) (θ : κ → ℝ) (hθ : θ ∈ U) (J : List κ) (c : EuclidCoord ι d) :
    letI := N.space
    Measurable (fun q : (EuclidCoords ι d × N.Ω) × ℝ =>
      euclidParamPartial (fun u => X u q.1.2 q.1.1 (max 0 q.2) c) J θ) := by
  let _ := N.space
  apply paramPartial_measurable hU _ _ J θ hθ
  · intro u hu
    exact (measurable_pi_apply c).comp ((hX.2.1 u hu).1.comp
      (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk
        (measurable_const.max measurable_snd))))
  · intro q
    exact (contDiff_apply ℝ ℝ c).contDiffOn.comp (t := univ)
      (hX.2.2 q.1.2 q.1.1 _ (le_max_left _ _)) (by intro u _; trivial)

omit [DecidableEq κ] in
private theorem flow_measurable_time (hX : X.IsSolution N U W)
    (θ : κ → ℝ) (hθ : θ ∈ U) :
    letI := N.space
    Measurable (fun q : (EuclidCoords ι d × N.Ω) × ℝ => X θ q.1.2 q.1.1 (max 0 q.2)) := by
  let _ := N.space
  exact (hX.2.1 θ hθ).1.comp (measurable_fst.snd.prodMk
    (measurable_fst.fst.prodMk (measurable_const.max measurable_snd)))

private theorem flow_coord_measurable (hX : X.IsSolution N U W)
    (hU : IsOpen U) (θ : κ → ℝ) (hθ : θ ∈ U) (t : ℝ) (ht : 0 ≤ t)
    (J : List κ) (c : EuclidCoord ι d) :
    letI := N.space
    Measurable (fun q : EuclidCoords ι d × N.Ω =>
      euclidParamPartial (fun u => X u q.2 q.1 t c) J θ) := by
  let _ := N.space
  simpa only [Function.comp_def, id_eq, max_eq_right ht] using
    (flow_coord_measurable_time hX hU θ hθ J c).comp
      (measurable_id.prodMk (measurable_const (a := t)))

private theorem source_measurable_time (hX : X.IsSolution N U W)
    (hW : EuclidFamily U W γ) (θ : κ → ℝ) (hθ : θ ∈ U)
    {m : ℕ} (label : Fin m → κ) (J : Finset (Fin m)) (e : EuclidCoord ι d) :
    letI := N.space
    Measurable (fun q : (EuclidCoords ι d × N.Ω) × ℝ =>
      euclidResponseSource W (fun u => X u q.1.2 q.1.1 (max 0 q.2)) label J θ e) := by
  classical
  let _ := N.space
  unfold euclidResponseSource
  refine Finset.measurable_sum _ fun D _ => Finset.measurable_sum _ fun π _ => ?_
  split
  · exact measurable_const
  · refine Finset.measurable_sum _ fun C _ => ?_
    apply Measurable.mul
    · exact (mixed_continuous hW.1 _ hθ).measurable.comp (flow_measurable_time hX θ hθ)
    · exact Finset.measurable_prod _ fun B _ =>
        flow_coord_measurable_time hX hW.1.1 θ hθ (B.1.toList.map label) (C B)

/-- Every mixed potential jet composed with the flow inherits all finite moments. -/
theorem mixed_uniform (hR : Region U W K) (hW : EuclidFamily U W γ)
    (hX : X.IsSolution N U W) (base : κ → ℝ) (hprob : IsProbabilityMeasure (euclidLaw b (W base)))
    (hnp : letI := N.space; IsProbabilityMeasure N.law)
    (h0 : letI := N.space; UniformLp ((euclidLaw b (W base)).prod N.law)
      (fun (i : K × Set.Ici (0 : ℝ)) (q : EuclidCoords ι d × N.Ω) =>
        hilbertNorm (X i.1.1 q.2 q.1 i.2.1)))
    (J : List (κ ⊕ EuclidCoord ι d)) :
    letI := N.space
    UniformLp ((euclidLaw b (W base)).prod N.law)
      (fun (i : K × Set.Ici (0 : ℝ)) (q : EuclidCoords ι d × N.Ω) =>
        euclidMixed W J i.1.1 (X i.1.1 q.2 q.1 i.2.1)) := by
  let _ := N.space
  obtain ⟨C,k,hC,hb⟩ := hR.jets J
  have hm (i : K × Set.Ici (0 : ℝ)) :
      Measurable (fun q : EuclidCoords ι d × N.Ω =>
        euclidMixed W J i.1.1 (X i.1.1 q.2 q.1 i.2.1)) := by
    have hY := (flow_measurable_time hX i.1.1 (hR.subset i.1.2)).comp
      (measurable_id.prodMk (measurable_const (a := i.2.1)))
    have hY' : Measurable (fun q : EuclidCoords ι d × N.Ω => X i.1.1 q.2 q.1 i.2.1) := by
      simpa only [Function.comp_def, id_eq, max_eq_right i.2.2] using hY
    exact (mixed_continuous hW.1 J (hR.subset i.1.2)).measurable.comp hY'
  let h := (UniformLp.const (1 : ℝ)).add h0
  have hdom := (UniformLp.const C).mul (h.pow k)
  apply hdom.mono (fun i => (hm i).aestronglyMeasurable)
  intro i
  filter_upwards [] with q
  have hz := norm_le_hilbertNorm (X i.1.1 q.2 q.1 i.2.1)
  refine (hb _ i.1.2 _).trans ?_
  rw [Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg hC (pow_nonneg
    (add_nonneg zero_le_one (hilbertNorm_nonneg _)) _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hz) _) hC

private theorem source_uniform (hR : Region U W K) (hW : EuclidFamily U W γ)
    (hX : X.IsSolution N U W) (base : κ → ℝ)
    (hprob : IsProbabilityMeasure (euclidLaw b (W base)))
    (hnp : letI := N.space; IsProbabilityMeasure N.law)
    (h0 : letI := N.space; UniformLp ((euclidLaw b (W base)).prod N.law)
      (fun (i : K × Set.Ici (0 : ℝ)) (q : EuclidCoords ι d × N.Ω) =>
        hilbertNorm (X i.1.1 q.2 q.1 i.2.1)))
    {m : ℕ} (label : Fin m → κ) (J : Finset (Fin m))
    (hsmall : letI := N.space; ∀ (L : List κ), L.length < J.card → ∀ c,
      UniformLp ((euclidLaw b (W base)).prod N.law)
        (fun (i : K × Set.Ici (0 : ℝ)) (q : EuclidCoords ι d × N.Ω) =>
          euclidParamPartial (fun u => X u q.2 q.1 i.2.1 c) L i.1.1))
    (e : EuclidCoord ι d) :
    letI := N.space
    UniformLp ((euclidLaw b (W base)).prod N.law)
      (fun (i : K × Set.Ici (0 : ℝ)) (q : EuclidCoords ι d × N.Ω) =>
        euclidResponseSource W (fun u => X u q.2 q.1 i.2.1) label J i.1.1 e) := by
  classical
  let _ := N.space
  unfold euclidResponseSource
  refine UniformLp.sum _ fun D hD => UniformLp.sum _ fun π _ => ?_
  by_cases hex : D = ∅ ∧ π.parts = {J}
  · simpa [hex] using (UniformLp.const (I := K × Set.Ici (0 : ℝ))
      (μ := (euclidLaw b (W base)).prod N.law) (0 : ℝ))
  · simp only [hex, ↓reduceIte]
    refine UniformLp.sum _ fun C _ => ?_
    apply UniformLp.mul
    · exact mixed_uniform hR hW hX base hprob hnp h0 _
    · refine UniformLp.prod _ fun B _ => hsmall _ ?_ (C B)
      simpa using smaller_part (mem_powerset.mp hD) π hex B

private theorem duhamel_domination {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℝ} {F f : Ω × ℝ → ℝ}
    {γ t : ℝ} (ht : 0 ≤ t) (hF : Measurable F)
    (hf : ∀ q, g q = -(∫ s in 0..t, f (q,s)))
    (hdom : ∀ q s, s ∈ Ioc 0 t →
      |f (q,s)| ≤ Real.exp (-γ * (t-s)) * |F (q,s)|) :
    ∀ q, ‖g q‖ₑ ≤ ∫⁻ s, ‖F (q,s)‖ₑ ∂timeMeasure γ t := by
  intro q
  rw [hf q, enorm_neg, intervalIntegral.integral_of_le ht]
  apply (enorm_integral_le_lintegral_enorm _).trans
  unfold timeMeasure
  have hm : Measurable (fun s => ‖F (q,s)‖ₑ) :=
    (hF.comp (measurable_const.prodMk measurable_id)).enorm
  rw [lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioc 0 t))
    (f := fun s => ENNReal.ofReal (Real.exp (-γ * (t-s)))) (by fun_prop) hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
  simp only [Pi.mul_apply, Real.enorm_eq_ofReal_abs]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (hdom q s hs)

private theorem duhamel_uniform (inp : MomentInputs)
    (hR : Region U W K) (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidFamily U W γ) (hX : X.IsSolution N U W)
    (base : κ → ℝ) (hbase : base ∈ U)
    {m : ℕ} (label : Fin m → κ) (J : Finset (Fin m)) (hJ : J.Nonempty)
    (hs : letI := N.space; ∀ e : EuclidCoord ι d,
      UniformLp ((euclidLaw b (W base)).prod N.law)
        (fun (i : K × Set.Ici (0 : ℝ)) (q : EuclidCoords ι d × N.Ω) =>
          euclidResponseSource W (fun u => X u q.2 q.1 i.2.1) label J i.1.1 e))
    (c : EuclidCoord ι d) :
    letI := N.space
    UniformLp ((euclidLaw b (W base)).prod N.law)
      (fun (i : K × Set.Ici (0 : ℝ)) (q : EuclidCoords ι d × N.Ω) =>
        euclidParamPartial (fun u => X u q.2 q.1 i.2.1 c) (J.toList.map label) i.1.1) := by
  let _ := N.space
  let μ := (euclidLaw b (W base)).prod N.law
  have := (inp.normalize d γ b _ hb (hW.2.1 base hbase)).2.2.1
  have := hN.1
  let Src : (K × Set.Ici (0 : ℝ)) → (EuclidCoords ι d × N.Ω) → ℝ :=
    fun i q => ∑ e, |euclidResponseSource W (fun u => X u q.2 q.1 i.2.1) label J i.1.1 e|
  have hSrc : UniformLp μ Src := UniformLp.sum univ fun e _ => (hs e).norm
  have hm (i : K × Set.Ici (0 : ℝ)) := flow_coord_measurable hX hW.1.1
    i.1.1 (hR.subset i.1.2) i.2.1 i.2.2 (J.toList.map label) c
  refine ⟨fun i => (hm i).aestronglyMeasurable, fun p hp => ?_⟩
  obtain ⟨C,hC,hCb⟩ := hSrc.bound p hp
  have hγ := (hW.2.1 base hbase).1
  let M : ℝ≥0∞ := max 1 (ENNReal.ofReal γ⁻¹)
  have hM : M < ⊤ := max_lt_iff.mpr ⟨by simp, ENNReal.ofReal_lt_top⟩
  have hp0 : 0 ≤ (p : ℝ) := p.coe_nonneg
  have hRHS : (M ^ (p : ℝ) * (C ^ (p : ℝ) * M)) ^ (1 / (p : ℝ)) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp0 hM.ne)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp0 hC.ne) hM)).ne
  refine ⟨_, hRHS, fun i => ?_⟩
  let θ := i.1.1
  let t := i.2.1
  have hθ := hR.subset i.1.2
  have ht := i.2.2
  have hsol := hX.2.1 θ hθ
  have hmeas : Measurable (Function.uncurry (fun q : N.Ω × EuclidCoords ι d => X θ q.1 q.2)) :=
    hsol.1.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  obtain ⟨G, hG⟩ := inp.propagator d γ (W θ)
    (fun q : N.Ω × EuclidCoords ι d => X θ q.1 q.2)
    (hW.2.1 θ hθ) hmeas (fun q => (hsol.2 q.1 q.2).1)
  let F : (EuclidCoords ι d × N.Ω) × ℝ → ℝ :=
    fun q => ∑ e, |euclidResponseSource W
      (fun u => X u q.1.2 q.1.1 (max 0 q.2)) label J θ e|
  have hF : Measurable F := Finset.measurable_sum _ fun e _ => by
    simpa only [Real.norm_eq_abs] using (source_measurable_time hX hW θ hθ label J e).norm
  let f : (EuclidCoords ι d × N.Ω) × ℝ → ℝ :=
    fun q => ∑ e, G (q.1.2,q.1.1) t q.2 c e *
      euclidResponseSource W (fun u => X u q.1.2 q.1.1 q.2) label J θ e
  let g : EuclidCoords ι d × N.Ω → ℝ := fun q =>
    euclidParamPartial (fun u => X u q.2 q.1 t c) (J.toList.map label) θ
  have hformula q : g q = -(∫ s in 0..t, f (q,s)) :=
    (inp.duhamel d γ b U W N X hb hN hW hX θ hθ G hG m label J hJ
      q.2 q.1 t c ht).2
  have hdom (q : EuclidCoords ι d × N.Ω) (s : ℝ) (hs : s ∈ Ioc 0 t) :
      |f (q,s)| ≤ Real.exp (-γ * (t-s)) * |F (q,s)| := by
    have hnn : 0 ≤ F (q,s) := Finset.sum_nonneg fun e _ => abs_nonneg _
    rw [abs_of_nonneg hnn]
    dsimp [f, F]
    rw [max_eq_right hs.1.le, mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      (propagator_entry (hW.2.1 θ hθ) hG (q.2,q.1) s t hs.2 c e) (abs_nonneg _)
  have hmass := timeMeasure_mass hγ ht
  have hη : IsFiniteMeasure (timeMeasure γ t) := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  have hsupp : ∀ᵐ s ∂timeMeasure γ t, s ∈ Ioc 0 t := by
    unfold timeMeasure
    rw [ae_withDensity_iff (by fun_prop)]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    exact fun _ => hs
  apply eLpNorm_le_of_lintegral (η := timeMeasure γ t) hp (hm i).aestronglyMeasurable
    hF (le_max_left _ _) (hmass.trans (le_max_right _ _)) _ _
  · filter_upwards [hsupp] with s hs
    have h := hCb (i.1, ⟨s, hs.1.le⟩)
    simpa only [Src, F, max_eq_right hs.1.le] using h
  · exact Eventually.of_forall (duhamel_domination ht hF hformula hdom)

omit [Fintype κ] [DecidableEq κ] in
private theorem label_list (L : List κ) :
    ∃ label : Fin L.length → κ, (univ : Finset (Fin L.length)).toList.map label = L := by
  classical
  let S := (univ : Finset (Fin L.length)).toList
  have hlen : S.length = L.length := by simp [S]
  have hnodup : S.Nodup := Finset.nodup_toList _
  let label (i : Fin L.length) : κ :=
    L.get ⟨S.idxOf i, (List.idxOf_lt_length_of_mem (by simp [S])).trans_eq hlen⟩
  refine ⟨label, ?_⟩
  change S.map label = L
  apply List.ext_getElem
  · simpa using hlen
  · intro j hj hj'
    rw [List.getElem_map]
    dsimp [label]
    simp only [hnodup.idxOf_getElem]

/-- Uniform jet moments for any fixed initial Gibbs law, on a compact chart region. -/
theorem flowJet_uniform (inp : MomentInputs)
    (hR : Region U W K) (hb : 0 < b) (hN : N.IsBrownian b)
    (hW : EuclidFamily U W γ) (hX : X.IsSolution N U W)
    (base : κ → ℝ) (hbase : base ∈ U) :
    letI := N.space
    ∀ (J : List κ) (c : EuclidCoord ι d),
      UniformLp ((euclidLaw b (W base)).prod N.law)
        (fun (i : K × Set.Ici (0 : ℝ)) (q : EuclidCoords ι d × N.Ω) =>
          euclidParamPartial (fun u => X u q.2 q.1 i.2.1 c) J i.1.1) := by
  let _ := N.space
  have hprob := (inp.normalize d γ b _ hb (hW.2.1 base hbase)).2.2.1
  have hnp := hN.1
  have h0 := flowNorm_bound inp.normalize inp.expectation inp.invariant inp.contraction
    hb hN hW hX hR.compact hR.subset base hbase
  suffices h : ∀ n : ℕ, ∀ L : List κ, L.length = n → ∀ c : EuclidCoord ι d,
      UniformLp ((euclidLaw b (W base)).prod N.law)
        (fun (i : K × Set.Ici (0 : ℝ)) (q : EuclidCoords ι d × N.Ω) =>
          euclidParamPartial (fun u => X u q.2 q.1 i.2.1 c) L i.1.1) by
    exact fun J c => h J.length J rfl c
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen c
    by_cases hL : L = []
    · subst L
      apply h0.mono
      · exact fun i => (flow_coord_measurable hX hW.1.1 i.1.1
          (hR.subset i.1.2) i.2.1 i.2.2 [] c).aestronglyMeasurable
      · intro i
        filter_upwards [] with q
        exact (norm_le_pi_norm _ c).trans ((norm_le_hilbertNorm _).trans
          (le_abs_self _))
    · obtain ⟨label,hlabel⟩ := label_list L
      let J : Finset (Fin L.length) := univ
      have hJ : J.Nonempty := by
        apply Finset.card_pos.mp
        simpa [J] using List.length_pos_of_ne_nil hL
      have hcard : J.card = n := by simp [J, hlen]
      have hs := source_uniform hR hW hX base hprob hnp h0 label J
        (fun L' hn c' => ih L'.length (hcard ▸ hn) L' rfl c')
      have h := duhamel_uniform inp hR hb hN hW hX base hbase label J hJ hs c
      simpa only [J, hlabel] using h

end

end SigmaModel.ParamMoments

namespace SigmaModel

/-- P2:L2635, uniform finite-time parameter response moments. -/
theorem EuclidParamUniformMoments.proof_of (hi : EuclidFlowInvariant.Stmt) (hd : EuclidParamDuhamel.Stmt) : EuclidParamUniformMoments.Stmt := by
  intro ι κ _ _ _ _ d γ b U W N X hb hN hW hX
  let _ := N.space
  intro θ hθ
  obtain ⟨ε,hε,hR⟩ := ParamMoments.region_exists hW.1 θ hθ
  refine ⟨ε,hε, (Metric.ball_subset_closedBall).trans hR.subset, fun J p hp => ?_⟩
  let inp : ParamMoments.MomentInputs :=
    ⟨EuclidNormalize.proof, EuclidExpectationDerivative.proof, hi,
      EuclidFlowContraction.proof, EuclidPropagatorExists.proof, hd⟩
  have hall := ParamMoments.flowJet_uniform inp hR hb hN hW hX θ hθ J
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp
  choose C hC hbC using fun c => (hall c).bound p hp1
  let D : ℝ≥0∞ := ∑ c, C c
  have hD : D < ⊤ := ENNReal.sum_lt_top.mpr fun c _ => hC c
  refine ⟨D.toReal, ENNReal.toReal_nonneg, fun θ' hθ' t c ht => ?_⟩
  let i : Metric.closedBall θ ε × Set.Ici (0 : ℝ) :=
    (⟨θ', Metric.ball_subset_closedBall hθ'⟩, ⟨t, ht⟩)
  have hmem := (hall c).memLp p hp1 i
  refine ⟨hmem, ?_⟩
  apply (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top hD.ne).mpr
  exact (hbC c i).trans (Finset.single_le_sum (fun _ _ => bot_le) (mem_univ c))

end SigmaModel




