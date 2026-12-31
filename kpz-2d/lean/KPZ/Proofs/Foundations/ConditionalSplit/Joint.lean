module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.ConditionalSplit.Bridge
import KPZ.Proofs.Foundations.ConditionalSplit.Mass
import KPZ.Proofs.Foundations.Flow.Mass.Representation
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! # Joint density of the two observed path positions

The Brownian factors cancel in the initial height mixture. Tonelli and the
free-unit flow identity give the prefix in Step 2 of the proof of Proposition 10.5.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.ConditionalSplitProof

open Measurability HeightHeat

private theorem lintegral_chain {K₁ K₂ : Plane × Plane → ℝ≥0∞}
    {B C f g : Plane → ℝ≥0∞}
    (h₁ : Measurable K₁) (h₂ : Measurable K₂) (hB : Measurable B) (hC : Measurable C)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ w, (∫⁻ z, (∫⁻ x, K₁ (w, x) * K₂ (x, z) * f x) * C z * g z) * B w) =
      ∫⁻ z, C z * (∫⁻ x, (∫⁻ w, K₁ (w, x) * B w) * K₂ (x, z) * f x) * g z := by
  let F (w z x : Plane) := K₁ (w, x) * K₂ (x, z) * f x
  have hF : Measurable (fun q : (Plane × Plane) × Plane => F q.1.1 q.1.2 q.2) :=
    ((h₁.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (h₂.comp (measurable_snd.prodMk measurable_fst.snd))).mul (hf.comp measurable_snd)
  have houter : Measurable (fun q : Plane × Plane =>
      (∫⁻ x, F q.1 q.2 x) * C q.2 * g q.2 * B q.1) :=
    (((hF.lintegral_prod_right').mul (hC.comp measurable_snd)).mul
      (hg.comp measurable_snd)).mul (hB.comp measurable_fst)
  have hI : Measurable (fun q : Plane × Plane => ∫⁻ x, F q.1 q.2 x) :=
    hF.lintegral_prod_right'
  calc
    _ = ∫⁻ w, ∫⁻ z, (∫⁻ x, F w z x) * C z * g z * B w := by
      apply lintegral_congr
      intro w
      have hm : Measurable (fun z => (∫⁻ x, F w z x) * C z * g z) :=
        ((hI.comp ((measurable_const (a := w)).prodMk measurable_id)).mul hC).mul hg
      exact (lintegral_mul_const (B w) hm).symm
    _ = ∫⁻ z, ∫⁻ w, (∫⁻ x, F w z x) * C z * g z * B w :=
      lintegral_lintegral_swap houter.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      have hFz : Measurable (fun q : Plane × Plane => F q.1 z q.2 * B q.1) :=
        (hF.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).mul
          (hB.comp measurable_fst)
      have hinner : Measurable (fun w => ∫⁻ x, F w z x * B w) :=
        hFz.lintegral_prod_right'
      calc
        _ = ∫⁻ w, C z * (∫⁻ x, F w z x * B w) * g z := by
          apply lintegral_congr
          intro w
          have hm : Measurable (F w z) :=
            hF.comp (measurable_prodMk_left (x := (w, z)))
          rw [lintegral_mul_const _ hm]
          ac_rfl
        _ = C z * (∫⁻ w, ∫⁻ x, F w z x * B w) * g z := by
          have hmul : Measurable (fun w => C z * ∫⁻ x, F w z x * B w) :=
            (measurable_const (a := C z)).mul hinner
          rw [lintegral_mul_const _ hmul, lintegral_const_mul _ hinner]
        _ = _ := by
          rw [lintegral_lintegral_swap hFz.aemeasurable]
          congr 2
          apply lintegral_congr
          intro x
          have hm : Measurable (fun w => K₁ (w, x) * B w) :=
            (h₁.comp (measurable_id.prodMk measurable_const)).mul hB
          have hm' : Measurable (fun w => K₁ (w, x) * B w * K₂ (x, z)) :=
            hm.mul measurable_const
          rw [← lintegral_mul_const _ hm, ← lintegral_mul_const _ hm']
          exact lintegral_congr fun w => by dsimp only [F]; ac_rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {η : Mollifier} {l : ℝ≥0∞} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}

private theorem ae_prefix (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) {s a : ℝ} (hs : s < a - 1)
    (H : Ω → Height) (hH : Measurable H) (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Plane),
      (∫⁻ w, transitionKernel η d v ξ (Icc s (a - 1)) s a w x ω *
        ENNReal.ofReal (Real.exp (H ω w))) =
      ENNReal.ofReal (Real.exp (smoothedHeight 1 (flow η d v ξ s (a - 1) (H ω) ω) x)) := by
  let I := Icc s (a - 1)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hK := measurable_transition (η := η) hd hv hl hξ.measurable_uncurry s a
    (I := I) measurableSet_Icc
  have hB : Measurable (fun q : Ω × Plane => ENNReal.ofReal (Real.exp (H q.1 q.2))) :=
    (continuous_eval.measurable.comp ((hH.comp measurable_fst).prodMk
      measurable_snd)).exp.ennreal_ofReal
  have hm : Measurable (fun q : (Plane × Ω) × Plane =>
      transitionKernel η d v ξ I s a q.2 q.1.1 q.1.2 *
        ENNReal.ofReal (Real.exp (H q.1.2 q.2))) :=
    (hK.comp ((measurable_snd.prodMk measurable_fst.fst).prodMk measurable_fst.snd)).mul
      (hB.comp (measurable_fst.snd.prodMk measurable_snd))
  have hF := (flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s (a - 1) hs.le).1
  have hF' := hF.comp ((hH.comp (measurable_snd : Measurable (Prod.snd : Plane × Ω → Ω))).prodMk
    measurable_snd)
  have hr : Measurable (fun q : Plane × Ω =>
      ENNReal.ofReal (Real.exp (smoothedHeight 1 (flow η d v ξ s (a - 1) (H q.2) q.2) q.1))) :=
    (maximiserMeasurable.1.comp ((measurable_const.prodMk hF').prodMk measurable_fst)).exp.ennreal_ofReal
  have hleft : Measurable (fun q : Plane × Ω => ∫⁻ w, transitionKernel η d v ξ I s a w q.1 q.2 *
      ENNReal.ofReal (Real.exp (H q.2 w))) := hm.lintegral_prod_right'
  apply (Measure.ae_ae_comm (μ := (volume : Measure Plane)) (ν := P)
    (p := fun x ω => (∫⁻ w, transitionKernel η d v ξ I s a w x ω *
      ENNReal.ofReal (Real.exp (H ω w))) =
      ENNReal.ofReal (Real.exp (smoothedHeight 1 (flow η d v ξ s (a - 1) (H ω) ω) x)))
    (measurableSet_eq_fun hleft hr)).mp
  refine Eventually.of_forall fun x => ?_
  filter_upwards [FlowMassProof.ae_smoothed_flow_exp (η := η) flowBasic hd hv hdl hlt hξ
    hs zero_lt_one x, hper] with ω hω hp
  simpa only [show a - 1 + 1 = a by ring] using hω (H ω) hp

public theorem ae_split_sections (hξ : IsRegularWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {s a r t u : ℝ} (hs : s < a - 1) (ha : a + 2 ≤ r) (hr : r ≤ t) (ht : t < u)
    (y : Plane) (H : Ω → Height) (hH : Measurable H)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (u - s) (H ω) y).prod (Measure.dirac y)) :
    let I₁ := Icc s (a - 1)
    let I₂ := Icc (a + 1) (r - 1)
    let I₃ := Icc r t
    let J := I₁ ∪ I₂ ∪ I₃
    let W (ω : Ω) (X : Path) := ENNReal.ofReal (weight η d v ξ J X ω)
    let φ (ω : Ω) (x : Plane) := ENNReal.ofReal
      (Real.exp (smoothedHeight 1 (flow η d v ξ s (a - 1) (H ω) ω) x))
    ∀ᵐ ω ∂P, ∀ (f g : Plane → ℝ≥0∞), Measurable f → Measurable g →
      (∫⁻ X, f (X a) * g (X r) * W ω X ∂(bridgeKernel s u ∘ₖ ν) ω) =
        ENNReal.ofReal (Real.exp (-smoothedHeight (u - s) (H ω) y)) *
          ∫⁻ z, transitionKernel η d v ξ I₃ r u z y ω *
            (∫⁻ x, φ ω x * transitionKernel η d v ξ I₂ a r x z ω * f x) * g z := by
  intro I₁ I₂ I₃ J W φ
  have hsa : s < a := by linarith
  have har : a < r := by linarith
  have hru := hr.trans_lt ht
  have hsu := hsa.trans (har.trans hru)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have h₁ : I₁ ⊆ Icc s a := Icc_subset_Icc le_rfl (by linarith)
  have h₂ : I₂ ⊆ Icc a r := Icc_subset_Icc (by linarith) (by linarith)
  have h₃ : I₃ ⊆ Icc r u := Icc_subset_Icc le_rfl ht.le
  have hJ : J ⊆ Icc s u :=
    union_subset (union_subset (h₁.trans (Icc_subset_Icc le_rfl (har.trans hru).le))
      (h₂.trans (Icc_subset_Icc hsa.le hru.le))) (h₃.trans (Icc_subset_Icc (hsa.trans har).le le_rfl))
  have hd₁₂ : Disjoint I₁ I₂ := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h := hx.2
    have h' := hx'.1
    linarith
  have hd₁₂₃ : Disjoint (I₁ ∪ I₂) I₃ := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hx'
    · have h := hx.2
      have h' := hx'.1
      linarith
    · have h := hx.2
      have h' := hx'.1
      linarith
  have hW (ω : Ω) : Measurable (W ω) :=
    (measurable_weight_path η hd hv hl hξ.measurable_uncurry
      ((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc)
      ((Metric.isBounded_Icc s u).subset hJ) ω).ennreal_ofReal
  have hA := weight_three_ae (η := η) hξ hd hv hdl hsu ν measurableSet_Icc
    measurableSet_Icc measurableSet_Icc measure_Icc_lt_top measure_Icc_lt_top measure_Icc_lt_top
    hd₁₂ hd₁₂₃
  filter_upwards [hA, hν, hper, ae_prefix (η := η) hξ hd hv hdl hlt hs H hH hper]
    with ω hω hνω hp hprefixω f g hf hg
  let μ := maximiser (u - s) (H ω) y
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H ω) hp
  let : IsProbabilityMeasure μ :=
    maximiser_probability (h := ⇑(H ω)) (sub_pos.mpr hsu) (H ω).continuous.measurable
      (fun x => (le_abs_self _).trans (hC x)) y
  let G (X : Path) := f (X a) * g (X r) * W ω X
  have hG : Measurable G := ((hf.comp (ContinuousMap.measurable_eval a)).mul
    (hg.comp (ContinuousMap.measurable_eval r))).mul (hW ω)
  rw [lintegral_start_mix s u ν ω μ y hνω hG]
  have hGμ : Measurable (fun w => ∫⁻ X, G X ∂bridge s u w y) := by
    have h := hG.lintegral_kernel (κ := bridgeKernel s u)
    simp only [bridgeKernel_apply] at h
    exact h.comp (measurable_id.prodMk (measurable_const (a := y)))
  rw [start_density_integral (sub_pos.mpr hsu) (H ω) y hGμ]
  have hω' : ∀ᵐ w ∂μ, ∀ᵐ X ∂bridge s u w y,
      W ω X = ENNReal.ofReal (weight η d v ξ I₁ X ω) *
        ENNReal.ofReal (weight η d v ξ I₂ X ω) *
        ENNReal.ofReal (weight η d v ξ I₃ X ω) := by
    rw [hνω] at hω
    have hsec := Measure.ae_ae_of_ae_prod hω
    filter_upwards [hsec] with w hw
    rwa [ae_dirac_eq, eventually_pure] at hw
  have hvol : (volume : Measure Plane) ≪ μ := by
    unfold μ maximiser
    apply withDensity_absolutelyContinuous' (by unfold heatKernel; fun_prop)
    exact Eventually.of_forall fun w => (ENNReal.ofReal_pos.2
      (mul_pos (kernel_pos (sub_pos.mpr hsu) _) (Real.exp_pos _))).ne'
  let A₁ (q : (Plane × Plane) × Ω) := transitionKernel η d v ξ I₁ s a q.1.1 q.1.2 q.2
  let A₂ (q : (Plane × Plane) × Ω) := transitionKernel η d v ξ I₂ a r q.1.1 q.1.2 q.2
  let A₃ (q : (Plane × Plane) × Ω) := transitionKernel η d v ξ I₃ r u q.1.1 q.1.2 q.2
  let e (p : Plane × Plane) := (p, ω)
  let e₃ (z : Plane) := ((z, y), ω)
  let K₁ := A₁ ∘ e
  let K₂ := A₂ ∘ e
  let K₃ := A₃ ∘ e₃
  have hm₁ : Measurable A₁ := measurable_transition (η := η) hd hv hl hξ.measurable_uncurry s a
    (I := I₁) measurableSet_Icc
  have hm₂ : Measurable A₂ := measurable_transition (η := η) hd hv hl hξ.measurable_uncurry a r
    (I := I₂) measurableSet_Icc
  have hm₃ : Measurable A₃ := measurable_transition (η := η) hd hv hl hξ.measurable_uncurry r u
    (I := I₃) measurableSet_Icc
  have he : Measurable e := measurable_id.prodMk measurable_const
  have he₃ : Measurable e₃ := (measurable_id.prodMk measurable_const).prodMk measurable_const
  have hK₁ : Measurable K₁ := hm₁.comp he
  have hK₂ : Measurable K₂ := hm₂.comp he
  have hK₃ : Measurable K₃ := hm₃.comp he₃
  apply congrArg (ENNReal.ofReal (Real.exp (-smoothedHeight (u - s) (H ω) y)) * ·)
  calc
    _ = ∫⁻ w, (∫⁻ z, (∫⁻ x, K₁ (w, x) * K₂ (x, z) * f x) * K₃ z * g z) *
        ENNReal.ofReal (Real.exp (H ω w)) := by
      apply lintegral_congr_ae
      filter_upwards [hvol.ae_le hω'] with w hw
      have hprod : (∫⁻ X, G X ∂bridge s u w y) =
          ∫⁻ X, ENNReal.ofReal (weight η d v ξ I₁ X ω) *
            ENNReal.ofReal (weight η d v ξ I₂ X ω) *
            ENNReal.ofReal (weight η d v ξ I₃ X ω) * f (X a) * g (X r) ∂bridge s u w y := by
        apply lintegral_congr_ae
        filter_upwards [hw] with X hX
        dsimp only [G]
        rw [hX]
        ac_rfl
      rw [hprod, bridge_two_cut hd hv hl hξ.measurable_uncurry hsa har hru
        measurableSet_Icc measurableSet_Icc measurableSet_Icc h₁ h₂ h₃ ω w y hf hg]
      rfl
    _ = ∫⁻ z, K₃ z * (∫⁻ x, (∫⁻ w, K₁ (w, x) * ENNReal.ofReal (Real.exp (H ω w))) *
        K₂ (x, z) * f x) * g z :=
      lintegral_chain hK₁ hK₂ (H ω).continuous.measurable.exp.ennreal_ofReal hK₃ hf hg
    _ = _ := by
      apply lintegral_congr
      intro z
      apply congrArg (fun m => K₃ z * m * g z)
      apply lintegral_congr_ae
      filter_upwards [hprefixω] with x hx
      exact congrArg (fun F => F * K₂ (x, z) * f x) hx

end KPZ.Foundations.ConditionalSplitProof
