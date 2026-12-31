module

public import KPZ.Proofs.SHF.Stationary.Pieces.Mean
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Flow.Mass.Representation
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FieldAtFixedParametersPartMoments
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.SHF.Stationary.UniformBounds.Measure
import KPZ.Proofs.SHF.Stationary.UniformBounds.Moments
import KPZ.Proofs.Common.GaussianKernels

/-!
# Lemma 4.5(i): the heat masses of `ν_s` have finite mean

For the conditional mean of Lemma 4.5(i) (`paper-shf/sections/04-stationary.tex:121`) the
expressions `Γ_k` must be integrable, which reduces to `E[F_b(ν_s, 0)] < ∞`
(`lintegral_heatMass_lt_top`), for a stationary solution at fixed parameters:
* at `s = 0`, `F_T(ν_0, 0) ≤ e^{osc H_0}` (`heatMass_le_osc`) and `E[e^{osc H_0}] < ∞`
  (Proposition 5.1, `fieldAtFixedParameters_partMoments`);
* for `s > 0`, by the Feynman–Kac formula `e^{F_b(H_s, 0)} = ∫ Π^{[0,s]}_{0,s+b}(x, 0) e^{H_0(x)} dx`
  (`FlowMassProof.ae_smoothed_flow_exp`), the independence of `H_0` and the noise after `0`, and
  the mean `p_{s+b}(-x)` of the kernel: `E[F_b(ν_s, 0)] = E[F_{s+b}(ν_0, 0)]`
  (`lintegral_heatMass_shift`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.PiecesProof

open Foundations

/-- **At time `0`.** `F_T(ν_0, 0) ≤ e^{osc h}` for a bounded height `h` and
`ν_0 = e^{h - F_1(h, 0)} dx`. -/
theorem heatMass_le_osc {T : ℝ} (hT : 0 < T) (h : Height) (hb : ∃ K, ∀ x, |h x| ≤ K) :
    heatMass T (volume.withDensity fun x =>
      ENNReal.ofReal (Real.exp (h x - smoothedHeight (1 ^ 2) h 0))) 0 ≤
      ENNReal.ofReal (Real.exp (osc h)) := by
  obtain ⟨K, hK⟩ := hb
  have hbddA : BddAbove (range h) :=
    ⟨K, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (hK x)⟩
  have hbddB : BddBelow (range h) := ⟨-K, by rintro _ ⟨x, rfl⟩; exact (abs_le.1 (hK x)).1⟩
  have hM : ∀ x, h x ≤ sSup (range h) := fun x => le_csSup hbddA ⟨x, rfl⟩
  have hm : ∀ x, sInf (range h) ≤ h x := fun x => csInf_le hbddB ⟨x, rfl⟩
  have hk (t : ℝ) : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel t (0 - x))) :=
    (measurable_ofReal_heatKernel t).comp (measurable_const.sub measurable_id)
  have hd (c : ℝ) : Measurable (fun x => ENNReal.ofReal (Real.exp (h x - c))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (h.continuous.measurable.sub_const c))
  have hc : sInf (range h) ≤ smoothedHeight (1 ^ 2) h 0 := by
    have h1 := UniformBoundsProof.heatMass_withDensity (b := 1 ^ 2) (by norm_num)
      h.continuous.measurable hM 0 0
    have h2 : ENNReal.ofReal (Real.exp (sInf (range h) - 0)) ≤ heatMass (1 ^ 2)
        (volume.withDensity fun x => ENNReal.ofReal (Real.exp (h x - 0))) 0 := by
      rw [heatMass, lintegral_withDensity_eq_lintegral_mul _ (hd 0) (hk _)]
      calc ENNReal.ofReal (Real.exp (sInf (range h) - 0)) =
            ∫⁻ x, ENNReal.ofReal (Real.exp (sInf (range h) - 0)) *
              ENNReal.ofReal (heatKernel (1 ^ 2) (0 - x)) := by
            rw [lintegral_const_mul _ (hk _), lintegral_heatKernel_sub_left (by norm_num) 0,
              mul_one]
        _ ≤ _ := lintegral_mono fun x => by
            change _ ≤ ENNReal.ofReal (Real.exp (h x - 0)) *
              ENNReal.ofReal (heatKernel (1 ^ 2) (0 - x))
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.2 (show sInf (range h) - 0 ≤ h x - 0 by linarith [hm x]))) le_rfl
    rw [h1] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h2
    linarith [Real.exp_le_exp.1 h3]
  rw [heatMass, lintegral_withDensity_eq_lintegral_mul _ (hd _) (hk _)]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (h x - smoothedHeight (1 ^ 2) h 0)) *
        ENNReal.ofReal (heatKernel T (0 - x)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (osc h)) * ENNReal.ofReal (heatKernel T (0 - x)) :=
        lintegral_mono fun x => mul_le_mul' (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 (show h x - smoothedHeight (1 ^ 2) h 0 ≤ osc h by
            unfold osc; linarith [hM x]))) le_rfl
    _ = ENNReal.ofReal (Real.exp (osc h)) := by
        rw [lintegral_const_mul _ (hk _), lintegral_heatKernel_sub_left hT 0, mul_one]

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

omit [IsProbabilityMeasure P] in
/-- `E[e^{osc H_0}] < ∞`, Proposition 5.1. -/
theorem lintegral_exp_osc_lt_top (hd : 0 < d) (hv : 0 < v) (hdl : ENNReal.ofReal d ≤ l)
    (hl : 0 < l) (hlt : l < ⊤) (hH : IsStationarySolution η d v ξ P H) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (osc (H 0 ω))) ∂P < ⊤ := by
  have hmom := (KPZ.fieldAtFixedParameters_partMoments η d l hd hdl hlt 1 1 le_rfl
    le_rfl).1 v hv _ (hH.law 0)
  have hc : Measurable (fun ω => center l (H 0 ω)) :=
    (StationaryProof.measurable_center hl hlt).comp (hH.measurable 0)
  have hosc : Measurable (fun h : Height => ENNReal.ofReal (Real.exp (osc h))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp Tools.measurable_osc)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (osc (H 0 ω))) ∂P =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (osc (center l (H 0 ω)))) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [UniformBoundsProof.center_initial hH] with ω hω
        rw [hω]
    _ = ∫⁻ h, ENNReal.ofReal (Real.exp (osc h)) ∂(P.map fun ω => center l (H 0 ω)) :=
        (lintegral_map hosc hc).symm
    _ ≤ ∫⁻ h, (ENNReal.ofReal (Real.exp (1 * osc h)) +
          (⨆ x, ‖iteratedFDeriv ℝ 1 h x‖ₑ) ^ (1 : ℝ)) ∂(P.map fun ω => center l (H 0 ω)) :=
        lintegral_mono fun h => by rw [one_mul]; exact le_self_add
    _ < ⊤ := hmom.2

/-- The kernel `Π^{[0,s]}_{0,s+b}(x, 0)` of the Feynman–Kac formula. -/
@[expose] def kerFK (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (s b : ℝ) (x : Plane)
    (ω : Ω) : ℝ≥0∞ :=
  transitionKernel η d v ξ (Icc 0 s) 0 (s + b) x 0 ω

theorem measurable_kerFK (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s b : ℝ} (hsb : 0 < s + b) :
    Measurable (fun p : Plane × Ω => kerFK η d v ξ s b p.1 p.2) := by
  have hK : Measurable (fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc 0 s) 0 (s + b) p.1.1 p.1.2 p.2) :=
    ((measurability η d v l hd hv hdl Ω P ξ hξ 0 (s + b) hsb).2 (Icc 0 s)
      measurableSet_Icc).2.1
  exact hK.comp (f := fun p : Plane × Ω => ((p.1, (0 : Plane)), p.2))
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

/-- The mean of the kernel: `E[Π^{[0,s]}_{0,s+b}(x, 0)] = p_{s+b}(-x)`. -/
theorem lintegral_kerFK (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s b : ℝ} (hsb : 0 < s + b) (x : Plane) :
    ∫⁻ ω, kerFK η d v ξ s b x ω ∂P = ENNReal.ofReal (heatKernel (s + b) (0 - x)) := by
  have hmass := massMeanOne η d v l hd hv hdl Ω P ξ hξ (Icc 0 s) measurableSet_Icc 0 (s + b) hsb
    (Measure.dirac (x, 0)) inferInstance
  have hmeas := ((measurability η d v l hd hv hdl Ω P ξ hξ 0 (s + b) hsb).2
    (Icc 0 s) measurableSet_Icc).2.2 (Measure.dirac (x, 0)) inferInstance
  have he : ∀ ω, kerFK η d v ξ s b x ω = ENNReal.ofReal (heatKernel (s + b - 0) (0 - x)) *
      mass η d v ξ (Icc 0 s) 0 (s + b) (Kernel.const Ω (Measure.dirac (x, 0))) ω := by
    intro ω
    simp only [kerFK, transitionKernel, mass, Kernel.const_apply, lintegral_dirac]
  simp_rw [he]
  rw [lintegral_const_mul _ hmeas.1, hmass.2, mul_one, sub_zero]

/-- The kernel is almost surely a function of the noise after `0`. -/
theorem kerFK_aemeas (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {s b : ℝ} (hsb : 0 < s + b) (x : Plane) :
    AEMeas (noiseSigma ξ (Ici 0 ×ˢ univ)) P (kerFK η d v ξ s b x) := by
  obtain ⟨g, hg, hloc⟩ := locality η d v l hd hv hdl Ω P ξ hξ (Icc 0 s) measurableSet_Icc 0
    (s + b) hsb (fun _ => univ) (fun _ => isClosed_univ)
  set R : Set (ℝ × Plane) := {p : ℝ × Plane | p.1 ∈ Icc 0 s ∩ Icc 0 (s + b) ∧
    ∃ b ∈ (fun _ : ℝ => (univ : Set Plane)) p.1, torusNorm l (p.2 - b) ≤ d / 8} with hR
  have hRsub : R ⊆ Ici 0 ×ˢ univ := fun p hp => ⟨hp.1.1.1, trivial⟩
  have hgz : Measurable[noiseSigma ξ R] (fun ω => g ((x, (0 : Plane)), ω)) := by
    let _ : MeasurableSpace Ω := noiseSigma ξ R
    exact hg.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun ω => ENNReal.ofReal (heatKernel (s + b - 0) (0 - x)) * g ((x, 0), ω),
    (hgz.const_mul _).mono (Regional.noiseSigma_mono hRsub) le_rfl, ?_⟩
  filter_upwards [hloc (Kernel.const Ω (Measure.dirac (x, 0))) inferInstance] with ω hω
  simp only [Kernel.const_apply, lintegral_dirac] at hω
  rw [← hω]
  simp only [kerFK, transitionKernel, tubeMass, Kernel.const_apply, lintegral_dirac, mem_univ,
    implies_true, ofPred_true, indicator_univ]

/-- **The shift in time.** `E[F_b(ν_s, 0)] = E[F_{s+b}(ν_0, 0)]` for `s > 0`. -/
theorem lintegral_heatMass_shift (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    ∫⁻ ω, heatMass b (heightMeasure H 1 s ω) 0 ∂P =
      ∫⁻ ω, heatMass (s + b) (heightMeasure H 1 0 ω) 0 ∂P := by
  have hwn := hξ.toIsWhiteNoise
  have hsb : 0 < s + b := by linarith
  have hK := measurable_kerFK η hwn hd hv hdl hsb
  have hρ : Measurable (fun p : Plane × Ω => dens H 0 p.1 p.2) := measurable_density η hH 0
  have hk (t : ℝ) : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel t (0 - x))) :=
    (measurable_ofReal_heatKernel t).comp (measurable_const.sub measurable_id)
  -- the Feynman–Kac representation, almost surely
  have hrep : ∀ᵐ ω ∂P, heatMass b (heightMeasure H 1 s ω) 0 =
      ∫⁻ x, kerFK η d v ξ s b x ω * dens H 0 x ω := by
    filter_upwards [UniformBoundsProof.bounded_ae hl hlt hH s,
      UniformBoundsProof.carry_ae hH hs.le, UniformBoundsProof.periodic_ae hl hlt hH 0,
      FlowMassProof.ae_smoothed_flow_exp (η := η) flowBasic hd hv hdl hlt hξ hs hb 0]
      with ω ⟨K, hKb⟩ hcarry hper hflow
    have hC : ∀ x, H s ω x ≤ K := fun x => (le_abs_self _).trans (hKb x)
    have e1 := UniformBoundsProof.heatMass_withDensity hb (H s ω).continuous.measurable hC
      (smoothedHeight (1 ^ 2) (H 0 ω) 0) 0
    have hKx : Measurable (fun x => kerFK η d v ξ s b x ω) := section_helper hK ω
    have hm1 : Measurable (fun x => kerFK η d v ξ s b x ω *
        ENNReal.ofReal (Real.exp (H 0 ω x))) :=
      hKx.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (H 0 ω).continuous.measurable))
    rw [heightMeasure_eq]
    change heatMass b (volume.withDensity fun x =>
      ENNReal.ofReal (Real.exp (H s ω x - smoothedHeight (1 ^ 2) (H 0 ω) 0))) 0 = _
    rw [e1, sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, hcarry,
      ← hflow (H 0 ω) hper]
    change (∫⁻ x, kerFK η d v ξ s b x ω * ENNReal.ofReal (Real.exp (H 0 ω x))) * _ = _
    rw [← lintegral_mul_const _ hm1]
    refine lintegral_congr fun x => ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← sub_eq_add_neg]
    rfl
  -- independence of `H_0` and the noise after `0`
  have hind : Indep (noiseSigma ξ (Ici 0 ×ˢ univ))
      (MeasurableSpace.comap (H 0) inferInstance) P :=
    (UniformBoundsProof.indep_initial hξ hH).symm
  have hD (x : Plane) : AEMeas (MeasurableSpace.comap (H 0) inferInstance) P
      (fun ω => dens H 0 x ω) := by
    have hsm : Measurable fun g : Height => smoothedHeight (1 ^ 2) g 0 :=
      maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk
        measurable_const)
    have hF : Measurable (fun g : Height =>
        ENNReal.ofReal (Real.exp (g x - smoothedHeight (1 ^ 2) g 0))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((continuous_eval_const x).measurable.sub hsm))
    exact ⟨fun ω => ENNReal.ofReal (Real.exp (H 0 ω x - smoothedHeight (1 ^ 2) (H 0 ω) 0)),
      hF.comp (comap_measurable (H 0)), ae_of_all _ fun ω => rfl⟩
  have hj1 : Measurable (fun q : Ω × Plane => kerFK η d v ξ s b q.2 q.1 * dens H 0 q.2 q.1) :=
    (hK.comp measurable_swap).mul (hρ.comp measurable_swap)
  have hj2 : Measurable (fun q : Ω × Plane =>
      ENNReal.ofReal (heatKernel (s + b) (0 - q.2)) * dens H 0 q.2 q.1) :=
    ((hk _).comp measurable_snd).mul (hρ.comp measurable_swap)
  calc ∫⁻ ω, heatMass b (heightMeasure H 1 s ω) 0 ∂P =
        ∫⁻ ω, (∫⁻ x, kerFK η d v ξ s b x ω * dens H 0 x ω) ∂P := lintegral_congr_ae hrep
    _ = ∫⁻ x, ∫⁻ ω, kerFK η d v ξ s b x ω * dens H 0 x ω ∂P :=
        lintegral_lintegral_swap hj1.aemeasurable
    _ = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (heatKernel (s + b) (0 - x)) * dens H 0 x ω ∂P := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_mul_indep (Regional.noiseSigma_le hwn) (hH.measurable 0).comap_le hind
          ((kerFK_aemeas η hξ hd hv hdl hsb x)) (hD x), lintegral_kerFK η hwn hd hv hdl hsb x,
          lintegral_const_mul _ (show Measurable (fun ω => dens H 0 x ω) from
            hρ.comp (measurable_const.prodMk measurable_id))]
    _ = ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (heatKernel (s + b) (0 - x)) * dens H 0 x ω) ∂P :=
        (lintegral_lintegral_swap hj2.aemeasurable).symm
    _ = ∫⁻ ω, heatMass (s + b) (heightMeasure H 1 0 ω) 0 ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [heatMass, heightMeasure_eq,
          lintegral_withDensity_eq_lintegral_mul _ (section_helper hρ ω) (hk _)]
        exact lintegral_congr fun x => mul_comm _ _

/-- **`E[F_b(ν_s, 0)] < ∞`** for a stationary solution at a positive strength. -/
theorem lintegral_heatMass_lt_top (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 < v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s b : ℝ} (hs : 0 ≤ s) (hb : 0 < b) :
    ∫⁻ ω, heatMass b (heightMeasure H 1 s ω) 0 ∂P < ⊤ := by
  have h0 : ∀ T, 0 < T → ∫⁻ ω, heatMass T (heightMeasure H 1 0 ω) 0 ∂P < ⊤ := fun T hT =>
    lt_of_le_of_lt (lintegral_mono_ae (by
      filter_upwards [UniformBoundsProof.bounded_ae hl hlt hH 0] with ω hω
      exact heatMass_le_osc hT (H 0 ω) hω)) (lintegral_exp_osc_lt_top η hd hv hdl hl hlt hH)
  rcases hs.eq_or_lt with rfl | hs
  · exact h0 b hb
  · rw [lintegral_heatMass_shift η hξ hd hv.le hdl hl hlt hH hs hb]
    exact h0 (s + b) (by linarith)

end KPZ.SHF.PiecesProof
