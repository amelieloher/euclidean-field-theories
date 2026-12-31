module

public import SigmaModel.Proofs.FieldLimit.MeshTerminal.Past
public import SigmaModel.Proofs.FieldLimit.MeshTerminal.TimeCalculus
public import SigmaModel.Proofs.Field.Reverse.Generator
public import SigmaModel.Defs.FieldLimit.Mesh
import all SigmaModel.Proofs.Bg.Process.Torus.Existence
import SigmaModel.Proofs.Process.Path.FellerPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The time-dependent generator on the finite window

The drift in FieldMeshTerminal is the signed generator plus the time
derivative (L8186–L8191).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal InnerProductSpace Topology

namespace SigmaModel.MeshTerminal

open Bg FieldReverse

noncomputable section

variable {n R : ℕ} [NeZero R]
local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)

omit [NeZero R] in
theorem ambient_continuous : Continuous (ambient : State → Ambient) :=
  continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)

private theorem time_derivative {G : ℝ × Ambient → ℝ} (hG : Smooth G) (t : ℝ)
    (w : Ambient) :
    HasDerivAt (fun s => G (s, w)) (fderiv ℝ G (t, w) (1, 0)) t :=
  (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))

private theorem rotation_family_smooth {G : ℝ × Ambient → ℝ} (hG : Smooth G)
    (x : Site R R) (A : Amb n →L[ℝ] Amb n) :
    Smooth (fun p : ℝ × Ambient => rotDeriv x A (fun w => G (p.1, w)) p.2) := by
  have he (t : ℝ) (v : Ambient) :
      fderiv ℝ (fun w => G (t, w)) v =
        (fderiv ℝ G (t, v)).comp (ContinuousLinearMap.inr ℝ ℝ Ambient) := by
    have hh : HasFDerivAt (fun w : Ambient => (t, w))
        (ContinuousLinearMap.inr ℝ ℝ Ambient) v :=
      (hasFDerivAt_const t v).prodMk (hasFDerivAt_id v)
    exact ((hG.differentiable (by simp) _).hasFDerivAt.comp v hh).fderiv
  simp only [rotDeriv, he, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact (hG.fderiv_right (by simp)).clm_apply
    (contDiff_const.prodMk ((siteGenerator x A).contDiff.comp contDiff_snd))

/-- The drift is jointly continuous on time and states. -/
theorem drift_continuous {V : Ambient → ℝ} (hV : Smooth V)
    {G : ℝ × Ambient → ℝ} (hG : Smooth G) (θ : ℝ) :
    Continuous (fun p : ℝ × State => fderiv ℝ (fun s => G (s, ambient p.2)) p.1 1 +
      θ * spinDiffusionGen V (fun w => G (p.1, w)) (ambient p.2)) := by
  have ht (p : ℝ × Ambient) : fderiv ℝ (fun s => G (s, p.2)) p.1 1 =
      fderiv ℝ G p (1, 0) := by
    rw [(time_derivative hG p.1 p.2).hasFDerivAt.fderiv]
    simp
  have hd : Smooth (fun p : ℝ × Ambient => fderiv ℝ G p (1, 0) +
      θ * spinDiffusionGen V (fun w => G (p.1, w)) p.2) := by
    refine ((hG.fderiv_right (by simp)).clm_apply contDiff_const).add (contDiff_const.mul ?_)
    unfold spinDiffusionGen freeSpinGen
    refine (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_).sub
      (ContDiff.sum fun x _ => ContDiff.sum fun a _ => ?_)
    · exact rotation_family_smooth (rotation_family_smooth hG x (planeGenerator a))
        x (planeGenerator a)
    · exact (rotation_family_smooth (hV.comp contDiff_snd) x (planeGenerator a)).mul
        (rotation_family_smooth hG x (planeGenerator a))
  have hc := hd.continuous.comp (continuous_id.prodMap (ambient_continuous (R := R) (n := n)))
  convert hc using 1
  funext p
  exact congrArg (fun a => a + θ * spinDiffusionGen V (fun w => G (p.1, w))
    (ambient p.2)) (ht (p.1, ambient p.2))

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable [IsProbabilityMeasure P] {q : ℝ≥0 → Ω → Config (Site R R) n}
local notation "π" => torusLaw β R R n

/-- Transition data reused for the conditional drift calculation. -/
structure TransitionData (β : ℝ) (R n : ℕ) [NeZero R]
    [IsFiniteMeasure (torusLaw β R R n)] where
  Q : ℝ≥0 → C(Config (Site R R) n, ℝ) →L[ℝ] C(Config (Site R R) n, ℝ)
  K : ℝ≥0 → Kernel (Config (Site R R) n) (Config (Site R R) n)
  feller : IsProcessFeller Q
  markov : ∀ t, IsMarkovKernel (K t)
  agrees : ∀ (t : ℝ≥0) f, heat (torusLaw β R R n) t
    (continuousToL2 (torusLaw β R R n) f) = continuousToL2 (torusLaw β R R n) (Q t f)
  kernel : ∀ t f x, Q t f x = ∫ y, f y ∂K t x

variable [IsProbabilityMeasure (torusLaw β R R n)]

theorem transition_exists (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β) :
    Nonempty (TransitionData β R n) := by
  obtain ⟨V, Q, hV, hF, hQ, hgen⟩ := exists_torus_transition (n := n) hn hR hβ
  obtain ⟨K, hMarkov, -, -, hK⟩ := FellerKernel.proof Q hF
  exact ⟨⟨Q, K, hF, hMarkov, hQ, hK⟩⟩

omit [IsProbabilityMeasure (torusLaw β R R n)] in
private theorem generator_for_energy (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    {V F : Ambient → ℝ} (hV : Smooth V) (hF : Smooth F)
    (hEnergy : ∀ x : State, V (ambient x) = torusEnergy β x) :
    HasProcessGenerator (fun t => (heat π t).restrictScalars ℝ)
      (continuousToL2 π (onSpins F hF.continuous))
      (continuousToL2 π (onSpins (spinDiffusionGen V F)
        (generator_smooth hV hF).continuous)) := by
  have hμ : π = spinEnergyLaw V := by
    unfold spinEnergyLaw torusLaw
    congr 2
    funext x
    rw [show ambientConfig x = ambient x from rfl, hEnergy]
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  exact TorusProcessExists.processGenerator_of_closedGraph (by omega) hV hF π hμ hcl
    _ (fun _ => rfl)

omit [IsProbabilityMeasure (torusLaw β R R n)] in
private theorem set_pairing (u : ℝ≥0) (hpres : MeasurePreserving (q u) P π)
    (S : Set Ω) (hS : MeasurableSet S) :
    ∃ L : FunL2 π →L[ℝ] ℝ,
      ∀ f : C(State, ℝ), L (continuousToL2 π f) = ∫ o in S, f (q u o) ∂P := by
  let w := S.indicator (fun _ : Ω => (1 : ℂ))
  have hw : MemLp w 2 P := MemLp.of_bound
    (measurable_const.indicator hS).aestronglyMeasurable 1
    (.of_forall fun o => by by_cases ho : o ∈ S <;> simp [w, ho])
  let L := Complex.reCLM.comp ((innerSL ℂ (hw.toLp w)).restrictScalars ℝ)
  let J := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℝ (q u) hpres).toContinuousLinearMap
  refine ⟨L.comp J, fun f => ?_⟩
  change (inner ℂ (hw.toLp w) (J (continuousToL2 π f))).re = _
  rw [L2.inner_def]
  have hJ := (Lp.coeFn_compMeasurePreserving (continuousToL2 π f) hpres).trans
    (hpres.quasiMeasurePreserving.ae_eq_comp (continuousToL2_coe (β := β) f))
  have he : (∫ o, inner ℂ (hw.toLp w o) (J (continuousToL2 π f) o) ∂P) =
      ∫ o, ((S.indicator (fun o => f (q u o)) o : ℝ) : ℂ) ∂P := by
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp, hJ] with o ho hjo
    change J (continuousToL2 π f) o = _ at hjo
    rw [ho, hjo]
    by_cases h : o ∈ S <;> simp [w, h, RCLike.inner_apply]
  rw [he, integral_complex_ofReal, Complex.ofReal_re, integral_indicator hS]

omit [IsProbabilityMeasure (torusLaw β R R n)] in
private theorem timed_orbit_deriv (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    {V : Ambient → ℝ} (hV : Smooth V)
    (hEnergy : ∀ x : State, V (ambient x) = torusEnergy β x)
    {G : ℝ × Ambient → ℝ} (hG : Smooth G) (θ : ℝ) (hθ : 0 ≤ θ) (t : ℝ) :
    let f (s : ℝ) := onSpins (fun w => G (s, w))
      (hG.continuous.comp (continuous_const.prodMk continuous_id))
    let g (s : ℝ) := onSpins (fun w => fderiv ℝ G (s, w) (1, 0))
      (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_const.prodMk continuous_id))
    let b := onSpins (spinDiffusionGen V (fun w => G (t, w)))
      (generator_smooth hV (hG.comp (contDiff_const.prodMk contDiff_id))).continuous
    HasDerivWithinAt (fun s => heat π ((θ * (s - t)).toNNReal : ℝ) (continuousToL2 π (f s)))
      (continuousToL2 π (g t) + θ • continuousToL2 π b) (Ioi t) t := by
  intro f g b
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_id.prodMap ambient_continuous))
  have hf : HasDerivAt f (g t) t :=
    continuousMap_hasDerivAt f g hg (fun s x => time_derivative hG s (ambient x)) t
  let A (s : ℝ) := (heat π ((θ * (s - t)).toNNReal : ℝ)).restrictScalars ℝ
  have hcl := (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨hC0, hcontract⟩ := TorusProcessExists.closedHeat_semigroup π hcl
  have hzero : A t = 1 := by simpa [A] using hC0.zero
  have hc (x : FunL2 π) : Tendsto (fun s => A s x) (𝓝[Ioi t] t) (𝓝 x) := by
    have h : Continuous (fun s => A s x) := (hC0.continuous x).comp
      (continuous_real_toNNReal.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))
    have hh := h.continuousAt (x := t)
    have he : A t x = x := by rw [hzero]; rfl
    simpa only [he] using hh.continuousWithinAt (s := Ioi t) |>.tendsto
  have hd := generator_for_energy hn hR hβ hV
    (hG.comp (contDiff_const.prodMk contDiff_id)) hEnergy (F := fun w => G (t, w))
  have htime : HasDerivAt (fun s : ℝ => θ * (s - t)) θ t := by
    simpa using ((hasDerivAt_id t).sub_const t).const_mul θ
  have hs : HasDerivWithinAt (fun s => A s (continuousToL2 π (f t)))
      (θ • continuousToL2 π b) (Ioi t) t := by
    exact (hd.scomp_of_eq t htime.hasDerivWithinAt
      (fun s hs => mul_nonneg hθ (sub_nonneg.mpr hs.le)) (by simp))
  exact contraction_hasDerivWithinAt A _ t _ _ hzero (fun s => hcontract _) hc
    ((continuousToL2 π).hasFDerivAt.comp_hasDerivAt t hf) hs

omit [IsProbabilityMeasure (torusLaw β R R n)] in
private theorem timed_setIntegral_deriv (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (C : TransitionData β R n)
    {V : Ambient → ℝ} (hV : Smooth V)
    (hEnergy : ∀ x : State, V (ambient x) = torusEnergy β x)
    {G : ℝ × Ambient → ℝ} (hG : Smooth G) (θ : ℝ) (hθ : 0 ≤ θ) (t : ℝ)
    (ht : 0 ≤ t) (S : Set Ω)
    (hS : MeasurableSet[⨆ (u : ℝ≥0) (_ : u ≤ (θ * t).toNNReal),
      MeasurableSpace.comap (q u) inferInstance] S) :
    HasDerivWithinAt (fun s => ∫ o in S, G (s, ambient (q ((θ * s).toNNReal) o)) ∂P)
      (∫ o in S,
        let v := ambient (q ((θ * t).toNNReal) o)
        fderiv ℝ (fun s => G (s, v)) t 1 +
          θ * spinDiffusionGen V (fun w => G (t, w)) v ∂P) (Ioi t) t := by
  let := C.markov
  let u := (θ * t).toNNReal
  have hM : MeasurableSet S := (iSup₂_le (fun s _ => (hq.measurable s).comap_le)) _ hS
  have hpres : MeasurePreserving (q u) P π :=
    ⟨hq.measurable _, time_map hn hR hβ hq C.feller C.agrees C.kernel u⟩
  obtain ⟨L, hL⟩ := set_pairing u hpres S hM
  let f (s : ℝ) := onSpins (fun w => G (s, w))
    (hG.continuous.comp (continuous_const.prodMk continuous_id))
  let g (s : ℝ) := onSpins (fun w => fderiv ℝ G (s, w) (1, 0))
    (((hG.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id))
  let b := onSpins (spinDiffusionGen V (fun w => G (t, w)))
    (generator_smooth hV (hG.comp (contDiff_const.prodMk contDiff_id))).continuous
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t
    (timed_orbit_deriv hn hR hβ hV hEnergy hG θ hθ t)
  change HasDerivWithinAt (fun s => L (heat π ((θ * (s - t)).toNNReal : ℝ)
    (continuousToL2 π (f s)))) (L (continuousToL2 π (g t) + θ • continuousToL2 π b))
    (Ioi t) t at hd
  have he (s : ℝ) (hs : t ≤ s) : L (heat π ((θ * (s - t)).toNNReal : ℝ)
      (continuousToL2 π (f s))) = ∫ o in S, G (s, ambient (q ((θ * s).toNNReal) o)) ∂P := by
    rw [C.agrees, hL]
    have h := past_setIntegral hn hR hβ hq C.feller C.agrees C.kernel u
      (θ * (s - t)).toNNReal (f s) S hS
    have hu : u + (θ * (s - t)).toNNReal = (θ * s).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg hθ (sub_nonneg.mpr hs)),
        show (u : ℝ) = θ * t from Real.coe_toNNReal _ (mul_nonneg hθ ht),
        Real.coe_toNNReal _ (mul_nonneg hθ (ht.trans hs))]
      ring
    rw [hu] at h
    exact h.symm
  have ht' (v : Ambient) : fderiv ℝ (fun s => G (s, v)) t 1 =
      fderiv ℝ G (t, v) (1, 0) := by
    rw [(time_derivative hG t v).hasFDerivAt.fderiv]
    simp
  rw [map_add, map_smul, hL, hL, smul_eq_mul] at hd
  have hgInt : Integrable (fun o => g t (q u o)) (P.restrict S) :=
    Integrable.of_bound ((g t).continuous.measurable.comp
      (hq.measurable u)).aestronglyMeasurable _ (.of_forall fun _ => (g t).norm_coe_le_norm _)
  have hbInt : Integrable (fun o => b (q u o)) (P.restrict S) :=
    Integrable.of_bound (b.continuous.measurable.comp
      (hq.measurable u)).aestronglyMeasurable _ (.of_forall fun _ => b.norm_coe_le_norm _)
  rw [← integral_const_mul, ← integral_add hgInt (hbInt.const_mul θ)] at hd
  have hd' := hd.congr (fun s hs => (he s hs.le).symm) (he t le_rfl).symm
  have hAmbient (x : State) : ambientConfig x = ambient x := rfl
  simpa only [g, b, u, onSpins, ContinuousMap.coe_mk, Function.comp_apply, ht',
    hAmbient] using hd'

omit [IsProbabilityMeasure P] [IsProbabilityMeasure (torusLaw β R R n)] in
/-- Joint measurability of a continuous time-dependent test along continuous paths. -/
theorem test_measurable (hq : IsLangevin β R P q) (θ : ℝ)
    {H : ℝ × State → ℝ} (hH : Continuous H) :
    Measurable (fun p : ℝ × Ω => H (p.1, q ((θ * p.1).toNNReal) p.2)) := by
  have hq' : Measurable (fun p : ℝ≥0 × Ω => q p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable hq.continuous hq.measurable
  exact hH.measurable.comp (measurable_fst.prodMk (hq'.comp
    (((measurable_const.mul measurable_fst).real_toNNReal).prodMk measurable_snd)))

omit [IsProbabilityMeasure (torusLaw β R R n)] in
private theorem test_continuousOn_integral (hq : IsLangevin β R P q) (θ : ℝ)
    {H : ℝ × State → ℝ} (hH : Continuous H) (a b : ℝ) (S : Set Ω) :
    ContinuousOn (fun t => ∫ o in S, H (t, q ((θ * t).toNNReal) o) ∂P) (Icc a b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := State))).exists_bound_of_continuousOn
    hH.continuousOn
  intro t ht
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => M)
  · exact .of_forall fun s => (hH.measurable.comp
      (measurable_const.prodMk (hq.measurable _))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact .of_forall fun o => hM (s, q ((θ * s).toNNReal) o) ⟨hs, trivial⟩
  · exact integrable_const _
  · exact .of_forall fun o => (hH.comp (continuous_id.prodMk
      ((hq.continuous o).comp (continuous_real_toNNReal.comp
        (continuous_const.mul continuous_id))))).continuousAt.continuousWithinAt

omit [IsProbabilityMeasure (torusLaw β R R n)] in
/-- Exact conditional-mean identity for the signed smooth generator
on an interval of the rescaled stationary diffusion. -/
theorem timed_setIntegral_increment (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    (hq : IsLangevin β R P q) (C : TransitionData β R n)
    {V : Ambient → ℝ} (hV : Smooth V)
    (hEnergy : ∀ x : State, V (ambient x) = torusEnergy β x)
    {G : ℝ × Ambient → ℝ} (hG : Smooth G) (θ : ℝ) (hθ : 0 ≤ θ)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (S : Set Ω)
    (hS : MeasurableSet[⨆ (u : ℝ≥0) (_ : u ≤ (θ * a).toNNReal),
      MeasurableSpace.comap (q u) inferInstance] S) :
    (∫ o in S, G (b, ambient (q ((θ * b).toNNReal) o)) -
      G (a, ambient (q ((θ * a).toNNReal) o)) ∂P) =
    ∫ o in S, (∫ t in Icc a b,
      let v := ambient (q ((θ * t).toNNReal) o)
      fderiv ℝ (fun s => G (s, v)) t 1 +
        θ * spinDiffusionGen V (fun w => G (t, w)) v) ∂P := by
  let H (p : ℝ × State) := G (p.1, ambient p.2)
  let D (p : ℝ × State) := fderiv ℝ (fun s => G (s, ambient p.2)) p.1 1 +
    θ * spinDiffusionGen V (fun w => G (p.1, w)) (ambient p.2)
  have hH : Continuous H := hG.continuous.comp
    (continuous_id.prodMap ambient_continuous)
  have hD : Continuous D := drift_continuous hV hG θ
  have hc := test_continuousOn_integral hq θ hH a b S
  have hd := test_continuousOn_integral hq θ hD a b S
  have hder (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt (fun t => ∫ o in S, H (t, q ((θ * t).toNNReal) o) ∂P)
      (∫ o in S, D (t, q ((θ * t).toNNReal) o) ∂P) (Ioi t) t := by
    apply timed_setIntegral_deriv hn hR hβ hq C hV hEnergy hG θ hθ t (ha.trans ht.1.le)
    have hm : (⨆ (u : ℝ≥0) (_ : u ≤ (θ * a).toNNReal),
        MeasurableSpace.comap (q u) inferInstance) ≤
        ⨆ (u : ℝ≥0) (_ : u ≤ (θ * t).toNNReal),
          MeasurableSpace.comap (q u) inferInstance := by
      refine iSup₂_le fun u hu => le_iSup_of_le u (le_iSup_of_le ?_ le_rfl)
      exact hu.trans (Real.toNNReal_mono (mul_le_mul_of_nonneg_left ht.1.le hθ))
    exact hm _ hS
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hc hder
    (hd.intervalIntegrable_of_Icc hab)
  have hI (s : ℝ) : Integrable (fun o => H (s, q ((θ * s).toNNReal) o)) (P.restrict S) := by
    have hf : Continuous (fun x : State => H (s, x)) :=
      hH.comp (continuous_const.prodMk continuous_id)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound (hf.measurable.comp (hq.measurable _)).aestronglyMeasurable
      M (.of_forall fun o => hM _ trivial)
  rw [← integral_sub (hI b) (hI a), intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc] at he
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := State))).exists_bound_of_continuousOn
    hD.continuousOn
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hprod : Integrable (fun p : ℝ × Ω => D (p.1, q ((θ * p.1).toNNReal) p.2))
      ((volume.restrict (Icc a b)).prod (P.restrict S)) := by
    apply Integrable.of_bound (test_measurable hq θ hD).aestronglyMeasurable M
    have h := ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc
    have hp : ∀ᵐ z ∂(volume.restrict (Icc a b)).prod (P.restrict S),
        z.1 ∈ Icc a b :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).mpr
        (h.mono fun t ht => .of_forall fun _ => ht)
    exact hp.mono fun z hz => hM _ ⟨hz, trivial⟩
  rw [← integral_prod _ hprod, integral_prod_symm _ hprod] at he
  exact he.symm

end

end SigmaModel.MeshTerminal



