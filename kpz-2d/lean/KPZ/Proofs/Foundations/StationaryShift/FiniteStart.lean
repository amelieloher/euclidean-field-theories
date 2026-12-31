module

public import KPZ.Statements.Foundations.StationaryShift
import KPZ.Proofs.Foundations.StationaryShift.Geometry
import KPZ.Proofs.Closed.FoundationsFlowLawPartJointNoise
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsStationaryInvariance
import KPZ.Proofs.Foundations.Flow.Pullback.Blocks
import KPZ.Proofs.Foundations.Flow.Stationary.Transport
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Maps.MapNoise

/-! # The joint law of heights and noise tests after a common start -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.StationaryShift

private noncomputable def translate (b : Plane) : Height → Height :=
  fun h => h.comp ⟨fun y => y + b, by fun_prop⟩

private theorem translate_measurable (b : Plane) : Measurable (translate b) :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem translate_periodic {l : ℝ≥0∞} {h : Height} (hh : IsPeriodic l h) (b : Plane) :
    IsPeriodic l (translate b h) := by
  intro w hw x
  change h (x + w + b) = h (x + b)
  rw [add_right_comm, hh w hw]

private theorem translate_zero (h : Height) : translate 0 h = h := by
  ext x
  change h (x + 0) = h x
  rw [add_zero]

private noncomputable def observe (l : ℝ≥0∞) {I : Type} {k m : ℕ}
    (i : Fin k → I) (j : Fin m → I) (base : I) (r : Fin m → ℝ) (x : Fin m → Plane)
    (F : I → Height) : (Fin k → Height) × (Fin m → ℝ) :=
  (fun n => center l (F (i n)),
    fun n => smoothedHeight (r n) (F (j n)) (x n) - smoothedHeight 1 (F base) 0)

private theorem measurable_observe {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {I : Type} {k m : ℕ} (i : Fin k → I) (j : Fin m → I) (base : I)
    (r : Fin m → ℝ) (x : Fin m → Plane) : Measurable (observe l i j base r x) := by
  have hs (s : ℝ) (a : I) (z : Plane) : Measurable (fun F : I → Height =>
      smoothedHeight s (F a) z) :=
    maximiserMeasurable.1.comp (show Measurable (fun F : I → Height => ((s, F a), z)) from
      (measurable_const.prodMk (measurable_pi_apply a)).prodMk measurable_const)
  exact (measurable_pi_iff.2 fun n =>
    (StationaryProof.measurable_center hl hlt).comp (measurable_pi_apply (i n))).prodMk
    (measurable_pi_iff.2 fun n => (hs _ _ _).sub (hs _ _ _))

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height} {H : ℝ → Ω → Height}

private theorem start_version (hl : 0 < l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hH : IsStationarySolution η d v ξ P H)
    (hLaw : ∀ s, P.map (fun ω => center l (H s ω)) = μ)
    (s : ℝ) (b : Plane) {ζ : NoiseSpace l → Ω → ℝ} {c : ℝ}
    (hσ : noiseSigma ζ (Ici c ×ˢ univ) ≤ noiseSigma ξ (Ici s ×ˢ univ))
    (hμb : μ.map (translate b) = μ) :
    ∃ U : Ω → Height, Measurable U ∧ P.map U = μ ∧
      Indep (MeasurableSpace.comap U inferInstance) (noiseSigma ζ (Ici c ×ˢ univ)) P ∧
      U =ᵐ[P] fun ω => translate b (center l (H s ω)) := by
  obtain ⟨φ, hφ, hφeq⟩ := hH.past s
  refine ⟨translate b ∘ φ, Pullback.slab_measurable hξ.toIsWhiteNoise
    ((translate_measurable b).comp hφ), ?_, ?_, hφeq.symm.mono fun ω hω => congrArg (translate b) hω⟩
  · calc
      P.map (translate b ∘ φ) =
          P.map (translate b ∘ fun ω => center l (H s ω)) :=
        Measure.map_congr (hφeq.symm.mono fun ω hω => congrArg (translate b) hω)
      _ = μ := by
        change P.map (translate b ∘ center l ∘ H s) = μ
        rw [← Measure.map_map (translate_measurable b)
          ((StationaryProof.measurable_center hl hlt).comp (hH.measurable s))]
        exact (congrArg (Measure.map (translate b)) (hLaw s)).trans hμb
  · exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (Pullback.time_indep hξ.toIsWhiteNoise s)
        ((translate_measurable b).comp hφ).comap_le) hσ

private theorem observed_flow (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hμ : IsStationaryLaw η d v l μ) (hH : IsStationarySolution η d v ξ P H)
    (hLaw : ∀ s, P.map (fun ω => center l (H s ω)) = μ)
    {ζ : NoiseSpace l → Ω → ℝ} {U : Ω → Height}
    (a : ℝ) (b : Plane) (c : ℝ) {N : ℕ} (T : Fin N → ℝ) (hT : ∀ i, c < T i)
    (hU : U =ᵐ[P] fun ω => translate b (center l (H (c + a) ω)))
    (hFlow : ∀ i, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      flow η d v ζ c (T i) (translate b h) ω =
        translate b (flow η d v ξ (c + a) (T i + a) h ω)) :
    ∀ᵐ ω ∂P, ∀ i, flow η d v ζ c (T i) (U ω) ω =
      translate b (H (T i + a) ω) + ContinuousMap.const Plane (-cellMean l (H (c + a) ω)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hper := StationaryProof.flow_periodic_of_center_law hl hlt hμ
    (hH.measurable (c + a)) (hLaw (c + a))
  have hs (i : Fin N) : c + a < T i + a := add_lt_add_left (hT i) a
  refine ae_all_iff.2 fun i => ?_
  have hbasic := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ _ _ (hs i).le).2.2.1
  filter_upwards [hU, hper, hFlow i, hH.flow _ _ (hs i), hbasic] with ω hω hp ht hh hb
  have he : center l (H (c + a) ω) =
      H (c + a) ω + ContinuousMap.const Plane (-cellMean l (H (c + a) ω)) := by
    ext x
    exact sub_eq_add_neg _ _
  rw [hω, ht _ (Pullback.periodic_center hp), he, (hb _ hp).2.1, ← hh]
  rfl

private theorem readout_observe (hl : 0 < l) (hlt : l < ⊤)
    {N k m : ℕ} (i : Fin k → Fin N) (j : Fin m → Fin N) (base : Fin N)
    (r : Fin m → ℝ) (x : Fin m → Plane) (hr : ∀ n, 0 < r n)
    (F : Fin N → Height) (hF : ∀ n, IsPeriodic l (F n)) (b : Plane) (z : ℝ) :
    observe l i j base r x (fun n => translate b (F n) + ContinuousMap.const Plane z) =
      ((fun n => translate b (center l (F (i n)))),
        fun n => smoothedHeight (r n) (F (j n)) (x n + b) -
          smoothedHeight 1 (F base) b) := by
  apply Prod.ext
  · funext n
    exact (center_add hl hlt _ z).trans (translate_center hl hlt (hF _) b)
  · funext n
    change smoothedHeight (r n) (translate b (F (j n)) + ContinuousMap.const Plane z) (x n) -
      smoothedHeight 1 (translate b (F base) + ContinuousMap.const Plane z) 0 = _
    rw [smooth_add hl hlt (hr n) (translate_periodic (hF _) b),
      smooth_add hl hlt one_pos (translate_periodic (hF _) b), add_sub_add_right_eq_sub, translate,
      translate_smooth, translate, translate_smooth, zero_add]

/-- At a start preceding every observed time, the shifted law agrees with the
unshifted law when every noise test is restricted to the future of that start. -/
public theorem truncated_joint (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hμ : IsStationaryLaw η d v l μ)
    (hH : IsStationarySolution η d v ξ P H)
    (hLaw : ∀ s, P.map (fun ω => center l (H s ω)) = μ)
    (a : ℝ) (b : Plane) (c : ℝ) {N k m : ℕ} (T : Fin N → ℝ) (hT : ∀ n, c < T n)
    (i : Fin k → Fin N) (j : Fin m → Fin N) (base : Fin N)
    (r : Fin m → ℝ) (x : Fin m → Plane) (hr : ∀ n, 0 < r n) :
    P.map (fun ω =>
      (((fun n => (center l (H (T (i n) + a) ω)).comp ⟨fun y => y + b, by fun_prop⟩),
        (fun n => smoothedHeight (r n) (H (T (j n) + a) ω) (x n + b) -
          smoothedHeight 1 (H (T base + a) ω) b)),
        fun f : NoiseSpace l => mapNoise (l' := l) (spaceTimeShift l (-a) (fun _ => -b)) 1 ξ
          (restrictTest (Ici c ×ˢ univ) f) ω)) =
    P.map (fun ω =>
      (((fun n => center l (H (T (i n)) ω)),
        (fun n => smoothedHeight (r n) (H (T (j n)) ω) (x n) -
          smoothedHeight 1 (H (T base) ω) 0)),
        fun f : NoiseSpace l => ξ (restrictTest (Ici c ×ˢ univ) f) ω)) := by
  let ζ := mapNoise (l' := l) (spaceTimeShift l (-a) (fun _ => -b)) 1 ξ
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hζ := shifted_regular hl hξ (-a) (-b)
  have hmp := shift_mp hl (-a) (-b)
  have hσ := (mapNoise_isWhiteNoise l l _ 1 hmp.measurable one_ne_zero
    (by simpa using hmp.map_eq) Ω P ξ hξ.toIsWhiteNoise).2.2 (Ici c ×ˢ univ)
  have hpre : spaceTimeShift l (-a) (fun _ => -b) ⁻¹' (Ici c ×ˢ (univ : Set Plane)) =
      Ici (c + a) ×ˢ univ := by
    ext p
    simp [spaceTimeShift, ← sub_eq_add_neg, le_sub_iff_add_le]
  rw [hpre] at hσ
  let e : Plane ≃ᵃⁱ[ℝ] Plane := AffineIsometryEquiv.constVAdd ℝ Plane b
  have he (y z : Plane) : y - z ∈ lattice l ↔ e y - e z ∈ lattice l := by
    change _ ↔ b + y - (b + z) ∈ lattice l
    rw [add_sub_add_left_eq_sub]
  have hμb : μ.map (translate b) = μ := by
    have h := (stationaryInvariance η d v l hd hv hdl hlt μ hμ).2 e he
    convert h using 2
    funext g
    ext y
    change g (y + b) = g (b + y)
    rw [add_comm]
  obtain ⟨U, hU, hUlaw, hUind, hUeq⟩ :=
    start_version hl hlt hξ hH hLaw (c + a) b hσ hμb
  have hμ0 : μ.map (translate 0) = μ := by
    rw [show translate 0 = id from funext translate_zero, Measure.map_id]
  obtain ⟨V, hV, hVlaw, hVind, hVeq⟩ :=
    start_version hl hlt hξ hH hLaw c 0 (ζ := ξ) (c := c) le_rfl hμ0
  have hFlo := flowLaw_partJointNoise η d v l hd hv hdl hlt Ω P ζ hζ Ω P ξ hξ
    c c U V hU hV (hUlaw.trans hVlaw.symm)
    ((StationaryProof.start_support hl hlt hμ hU hUlaw).mono fun _ h => h.1)
    hUind hVind N (fun n => T n - c) (fun n => sub_nonneg.2 (hT n).le)
  simp only [add_sub_cancel] at hFlo
  let B := (Fin k → Height) × (Fin m → ℝ)
  let A := Height × (Fin N → Height) × (NoiseSpace l → ℝ)
  let read (p : A) : B × (NoiseSpace l → ℝ) :=
    (observe l i j base r x p.2.1,
      fun f => p.2.2 (noisePullback l l (spaceTimeShift l c 0) 1 f))
  have hread : Measurable read :=
    ((measurable_observe hl hlt i j base r x).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
  have hmeas (χ : NoiseSpace l → Ω → ℝ) (hχ : IsRegularWhiteNoise l χ P)
      (W : Ω → Height) (hW : Measurable W) :
      Measurable (fun ω => (W ω, (fun n => flow η d v χ c (T n) (W ω) ω),
        fun f : NoiseSpace l => mapNoise (l' := l) (spaceTimeShift l (-c) 0) 1 χ
          (restrictTest (Ici 0 ×ˢ univ) f) ω)) :=
    hW.prodMk ((measurable_pi_iff.2 fun n =>
      StationaryProof.measurable_random_flow hd hv hdl hχ (hT n).le hW).prodMk
      (measurable_pi_iff.2 fun _ => hχ.measurable_uncurry.of_uncurry_left))
  have hreadlaw := congrArg (Measure.map read) hFlo
  rw [Measure.map_map hread (hmeas ζ hζ U hU),
      Measure.map_map hread (hmeas ξ hξ V hV)] at hreadlaw
  have hobs (a' : ℝ) (b' : Plane) (χ : NoiseSpace l → Ω → ℝ) (W : Ω → Height)
      (hW : W =ᵐ[P] fun ω => translate b' (center l (H (c + a') ω)))
      (hF : ∀ n, ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
        flow η d v χ c (T n) (translate b' h) ω =
          translate b' (flow η d v ξ (c + a') (T n + a') h ω)) :
      (read ∘ fun ω => (W ω, (fun n => flow η d v χ c (T n) (W ω) ω),
        fun f : NoiseSpace l => mapNoise (l' := l) (spaceTimeShift l (-c) 0) 1 χ
          (restrictTest (Ici 0 ×ˢ univ) f) ω)) =ᵐ[P]
      fun ω => (((fun n => translate b' (center l (H (T (i n) + a') ω))),
        (fun n => smoothedHeight (r n) (H (T (j n) + a') ω) (x n + b') -
          smoothedHeight 1 (H (T base + a') ω) b')),
        fun f : NoiseSpace l => χ (restrictTest (Ici c ×ˢ univ) f) ω) := by
    have hp : ∀ᵐ ω ∂P, ∀ n, IsPeriodic l (H (T n + a') ω) := ae_all_iff.2 fun n =>
      StationaryProof.flow_periodic_of_center_law hl hlt hμ (hH.measurable _) (hLaw _)
    filter_upwards [hp, observed_flow hd hv hdl hlt hξ hμ hH hLaw a' b' c T hT hW hF]
      with ω hper hf
    apply Prod.ext
    · change observe l i j base r x (fun n => flow η d v χ c (T n) (W ω) ω) = _
      rw [funext hf]
      exact readout_observe hl hlt i j base r x hr _ hper b' _
    · funext f
      exact congrArg (fun test => χ test ω) (relative_readout hl c f)
  have hleft := hobs a b ζ U hUeq fun n =>
    shifted_flow hd hv hdl hlt hξ (hT n).le a b
  have hVeq' : V =ᵐ[P] fun ω => translate 0 (center l (H (c + 0) ω)) := by
    simpa only [add_zero] using hVeq
  have hright := hobs 0 0 ξ V hVeq' fun n => ae_of_all _ fun ω h _ => by
    simp only [add_zero, translate_zero]
  rw [Measure.map_congr hleft, Measure.map_congr hright] at hreadlaw
  simp only [add_zero, translate_zero] at hreadlaw
  exact hreadlaw

end KPZ.Foundations.StationaryShift
