module

public import KPZ.Proofs.Sec05.Interval.Telescope
public import KPZ.Proofs.Sec05.Interval.Readout
public import KPZ.Proofs.Sec05.Interval.Moments
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Total variation controlled by a common drift envelope

The test-by-test estimate in Step 4 of the proof of Proposition 5.15 is uniform in the tests.
The countable readout also verifies the measurability required by eLpNorm.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Interval

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {μ : Measure Height}

private theorem terminal_integrable (h1 : ValueAlongFlow.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) (hT₁ : T ≤ 1) {D : ℕ → ℝ} (hD : ∀ j, 0 < D j)
    (n a : ℕ) {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hb : ∀ b τ, τ ∈ Icc (0 : ℝ) 1 → ∀ X,
      |trialTest η d v l s D (fun _ : Fin n → Plane => 1) 0 τ b X| ≤ B 0) :
    Integrable (fun ω => coefficient a (valueAlong η d v ξ (s+T) T h 0 ω)) P := by
  have hf : (fun _ : Fin n → Plane => (1 : ℝ)) ∈ unitTests l n :=
    ⟨measurable_const, (fun _ _ _ => rfl), fun _ => by rw [abs_one]⟩
  have hbounded j (hj : j ≤ 0) : ∀ b τ, τ ∈ Icc (0 : ℝ) 1 → ∀ X,
      |trialTest η d v l s D (fun _ : Fin n → Plane => 1) j τ b X| ≤ B j := by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact hb
  have hi := (trial_value h1 hd hv hdl hlt hξ hh hs hT hT₁ hD hf hB hbounded 0 a 0 le_rfl).1
  apply hi.congr
  have hflow := (Foundations.flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 T hT).2.2.1
  filter_upwards [hflow] with ω hω
  have hprob := (Foundations.smoothedHeightCalculus _
    (KPZ.Foundations.Tools.bounded_of_periodic ((ENNReal.ofReal_pos.mpr hd).trans_le hdl) hlt (h
      := _) (hω h hh).1) _ hs).1 0
  simp [trialTest_zero, measureReal_def]

public theorem control_readout (h1 : ValueAlongFlow.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 1 ≤ l) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hμ : IsStationaryLaw η d v l μ) [IsProbabilityMeasure P] (hξ : IsRegularWhiteNoise l ξ P)
    {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) (hT₁ : T ≤ 1)
    {D : ℕ → ℝ} (hD : ∀ j, 0 < D j) (n i k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j)
    (hb : ∀ f ∈ unitTests l n, ∀ j ≤ i, ∀ b τ, τ ∈ Icc (0 : ℝ) 1 →
      ∀ X, |trialTest η d v l s D f j τ b X| ≤ B j)
    {G : ℝ × (Height × Ω) → ℝ≥0∞} (hG : Measurable G)
    (hmajor : ∀ h : Height, IsPeriodic l h → ∀ f ∈ unitTests l n, ∀ c ≤ k,
      ∀ᵐ q ∂(volume.restrict (Ioo 0 T)).prod P,
        ‖∑ j ∈ Finset.range (i+1), ∑ a ∈ Finset.range (c+1),
          trialDrift η d v l ξ s T D h f j a (c-a) q.1 q.2‖ₑ ≤ G (q.1,h,q.2)) :
    eLpNorm (fun h : Height => ∑ c ∈ Finset.range (k+1), ⨆ f ∈ unitTests l n,
      ‖(∫ ω, coefficient c (valueAlong η d v ξ (s+T) T h 0 ω) *
          ∫ X, f X ∂Measure.pi (fun _ => maximiser s (flow η d v ξ 0 T h ω) 0) ∂P) -
        trialIntegral η d v l s D T i c h f‖ₑ) (ENNReal.ofReal p) μ ≤
      (k+1) * eLpNorm' (fun h => ∫⁻ t in Ioo 0 T, ∫⁻ ω, G (t,h,ω) ∂P) p μ := by
  let V (c : ℕ) (h : Height) := ⨆ f ∈ unitTests l n,
    ‖(∫ ω, coefficient c (valueAlong η d v ξ (s+T) T h 0 ω) *
        ∫ X, f X ∂Measure.pi (fun _ => maximiser s (flow η d v ξ 0 T h ω) 0) ∂P) -
      trialIntegral η d v l s D T i c h f‖ₑ
  let ν := volume.restrict (Ioo 0 T)
  let W (h : Height) := ∫⁻ t, ∫⁻ ω, G (t,h,ω) ∂P ∂ν
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hconst : (fun _ : Fin n → Plane => (1 : ℝ)) ∈ unitTests l n :=
    ⟨measurable_const, (fun _ _ _ => rfl), fun _ => abs_one.le⟩
  have hi (c : ℕ) : ∀ᵐ h ∂μ, Integrable (fun ω =>
      coefficient c (valueAlong η d v ξ (s+T) T h 0 ω)) P :=
    hμ.2.1.mono fun h hh => terminal_integrable h1 hd hv hdl hlt hξ hh.1
      hs hT hT₁ hD n c hB (hb _ hconst 0 (Nat.zero_le i))
  have hm (c : ℕ) : AEMeasurable (V c) μ :=
    measurable_readout hd hv hl hdl hlt hμ hξ hs hT hD n i c (hi c)
  change eLpNorm (fun h => ∑ c ∈ Finset.range (k+1), V c h) (ENNReal.ofReal p) μ ≤
    (k+1) * eLpNorm' W p μ
  have hvm : AEMeasurable (fun h => ∑ c ∈ Finset.range (k+1), V c h) μ :=
    (Finset.aemeasurable_sum (Finset.range (k+1)) fun c _ => hm c).congr
      (ae_of_all _ fun h => Finset.sum_apply h _ _)
  rw [eLpNorm_real_eq hp₀ hvm.aestronglyMeasurable]
  have hw0 : Measurable (fun q : (Height × ℝ) × Ω => G (q.1.2,q.1.1,q.2)) :=
    hG.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
  have hw : Measurable W := hw0.lintegral_prod_right'.lintegral_prod_right'
  have hpoint : ∀ᵐ h ∂μ, (∑ c ∈ Finset.range (k+1), V c h) ≤ (k+1) * W h := by
    filter_upwards [hμ.2.1] with h hh
    have hc (c : ℕ) (hc : c ∈ Finset.range (k+1)) : V c h ≤ W h := by
      apply iSup_le
      intro f
      apply iSup_le
      intro hf
      obtain ⟨_, he⟩ := trial_error h1 hd hv hdl hlt hξ hh.1 hs hT hT₁ hD hf hB (hb f hf) c
      rw [← restrict_Ioo_eq_restrict_Icc] at he
      rw [he]
      refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae
        (hmajor h hh.1 f hf c (Nat.le_of_lt_succ (Finset.mem_range.mp hc)))).trans_eq ?_)
      exact lintegral_prod _ (hG.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))).aemeasurable
    exact (Finset.sum_le_sum hc).trans_eq (by simp)
  exact (ennNorm_mono hp₀ hpoint).trans_eq (ennNorm_const_mul hp₀ hw (k+1))

end KPZ.Interval
