module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Split.Density
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.SHF.KernelLimit.TestsMean

/-!
# The smoothed kernels as integrals of the flow (SHF paper, Lemma 2.3(c), (d))

Source: `paper-shf/sections/02-setting.tex:17` ("By composition, the kernel `K^{[s+b,t-b]}_{s,t}`,
whose noise is switched off during the time `b` at both ends, is the kernel `K^b_{s,t}`"), and the
proof of Lemma 2.3(c), (d) at `02-setting.tex:164`: "The kernels `K^b_{s,t}(x,y)` and
`K^{θ_*,b}_{s,t}(x,y)` are the integrals of `f(x',y') = p_b(x'-x) p_b(y-y')` against
`𝒵_{s+b,t-b}` and against `Z^{θ_*}_{s+b,t-b}`, and `∬ f(x',y') p_{t-s-2b}(y'-x') dx' dy' =
p_{t-s}(y-x)`."

* `smoothedForms`: at every sample point, `p_{t-s}(y-x)` times the mass of `G^b_{s,t}(x,y)` is
  `∬ p_b(x'-x) Π^{[s+b,t-b]}_{s+b,t-b}(x',y') p_b(y-y') dx' dy'` (the argument of
  `Foundations.twoEndedForms`, with the free time `b` in place of `1`).
* `smoothedGain_eq_flowGain`: hence `G^b_{s,t}(x,y) = G^{𝒵,b}_{s,t}(x,y)`, the gain of the flow
  `kernelFlow` read as in (e.intro.K), at every sample point.
* `smoothingTest q x y`: the integrable test `f` at the times `(s+b, t-b)`, with
  `integrableTestValue Z (smoothingTest q x y) = K^{Z,b}_{s,t}(x,y)`.
* `lintegral_flowKernel_of_mean`: if `Z_{s+b,t-b}` has the mean `p`, then
  `E[K^{Z,b}_{s,t}(x,y)] = p_{t-s}(y-x)`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

noncomputable section

/-- **Chapman–Kolmogorov for the heat kernel** of the plane, in `[0, ∞]`. -/
public theorem lintegral_heatKernel_mul {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x y : Plane) :
    ∫⁻ u, ENNReal.ofReal (heatKernel a (u - x) * heatKernel c (y - u)) =
      ENNReal.ofReal (heatKernel (a + c) (y - x)) := by
  have hac := Foundations.HeightHeat.kernel_pos (add_pos ha hc) (y - x)
  have he : ∀ u, heatKernel a (u - x) * heatKernel c (y - u) =
      heatKernel (a + c) (y - x) *
        heatKernel (a * c / (a + c)) (u - (x + (a / (a + c)) • (y - x))) := by
    intro u
    rw [← Foundations.split_heat_ratio a c ha hc x y u, mul_div_cancel₀ _ hac.ne']
  simp_rw [he, ENNReal.ofReal_mul hac.le]
  have hm : Measurable fun u : Plane => ENNReal.ofReal
      (heatKernel (a * c / (a + c)) (u - (x + (a / (a + c)) • (y - x)))) :=
    (measurable_ofReal_heatKernel _).comp (measurable_id.sub_const _)
  rw [lintegral_const_mul _ hm, lintegral_heatKernel_sub_right (by positivity), mul_one]

/-- `∬ p_a(x'-x) p_T(y'-x') p_c(y-y') dx' dy' = p_{a+T+c}(y-x)`. -/
public theorem lintegral_heatKernel_three {a c T : ℝ} (ha : 0 < a) (hc : 0 < c) (hT : 0 < T)
    (x y : Plane) :
    ∫⁻ z : Plane × Plane, ENNReal.ofReal (heatKernel a (z.1 - x) * heatKernel c (y - z.2)) *
        ENNReal.ofReal (heatKernel T (z.2 - z.1)) =
      ENNReal.ofReal (heatKernel (a + T + c) (y - x)) := by
  have hm : Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (heatKernel a (z.1 - x) * heatKernel c (y - z.2)) *
        ENNReal.ofReal (heatKernel T (z.2 - z.1)) := by
    unfold heatKernel
    fun_prop
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have hin : ∀ u : Plane, ∫⁻ w : Plane, ENNReal.ofReal (heatKernel a (u - x) *
      heatKernel c (y - w)) * ENNReal.ofReal (heatKernel T (w - u)) =
      ENNReal.ofReal (heatKernel a (u - x) * heatKernel (T + c) (y - u)) := by
    intro u
    have h1 := Foundations.HeightHeat.kernel_pos ha (u - x)
    have he : ∀ w : Plane, ENNReal.ofReal (heatKernel a (u - x) * heatKernel c (y - w)) *
        ENNReal.ofReal (heatKernel T (w - u)) = ENNReal.ofReal (heatKernel a (u - x)) *
          ENNReal.ofReal (heatKernel T (w - u) * heatKernel c (y - w)) := by
      intro w
      rw [ENNReal.ofReal_mul h1.le, ENNReal.ofReal_mul
        (Foundations.HeightHeat.kernel_pos hT _).le]
      ring
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heatKernel_mul hT hc,
      ← ENNReal.ofReal_mul h1.le]
  simp_rw [hin]
  rw [lintegral_heatKernel_mul ha (add_pos hT hc), add_assoc]

private theorem weight_clamp (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ)
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ}
    (hI : MeasurableSet I) (hIf : volume I < ⊤) {a b : ℝ} (hsub : I ⊆ Icc a b)
    (X : Path) (ω : Ω) :
    weight η d v ξ I (Path.clamp a b X) ω = weight η d v ξ I X ω := by
  have he : pathProfile η d v l I (Path.clamp a b X) = pathProfile η d v l I X := by
    apply Lp.ext
    filter_upwards [Foundations.Profile.ae_profile_eq η hd hv hl hI hIf (Path.clamp a b X),
      Foundations.Profile.ae_profile_eq η hd hv hl hI hIf X] with p h₁ h₂
    rw [h₁, h₂]
    by_cases hp : p.1 ∈ I
    · have h := hsub hp
      simp only [pathProfileFun, Path.clamp]
      change _ * periodize l (rescale d η) (X (max a (min b p.1)) - p.2) = _
      rw [min_eq_right h.2, max_eq_right h.1]
    · simp [pathProfileFun, indicator_of_notMem hp]
  simp only [weight, he]

private theorem split_cleared {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : Plane)
    {G H : Path → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) :
    ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        (∫⁻ X, G (Path.clamp s r X) * H (Path.clamp r t X) ∂bridge s t x y) =
      ∫⁻ z, (ENNReal.ofReal (heatKernel (r - s) (z - x)) *
        ENNReal.ofReal (heatKernel (t - r) (y - z))) *
        ((∫⁻ X, G X ∂bridge s r x z) * ∫⁻ X, H X ∂bridge r t z y) := by
  rw [Foundations.bridgeSplit s r t hsr hrt x y G H hG hH, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  have h := Foundations.HeightHeat.kernel_pos (sub_pos.mpr (hsr.trans hrt)) (y - x)
  rw [← mul_assoc, ← ENNReal.ofReal_mul h.le, mul_comm (heatKernel (t - s) (y - x)),
    div_mul_cancel₀ _ h.ne', ENNReal.ofReal_mul (Foundations.HeightHeat.kernel_pos
      (sub_pos.mpr hsr) (z - x)).le]

/-- **The smoothed kernel of the mollified equation**, at every sample point: `p_{t-s}(y-x)`
times the mass with the noise off during `b` at both ends is `P_b Π^{[s+b,t-b]}_{s+b,t-b} P_b`.
(The proof of `Foundations.twoEndedForms`, with the free time `b`.) -/
public theorem smoothedForms (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {b s t : ℝ} (hb : 0 < b) (hst : s + 2 * b < t) (x y : Plane) (ω : Ω) :
    ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        mass η d v ξ (Icc (s + b) (t - b)) s t (Kernel.const Ω (Measure.dirac (x, y))) ω =
      ∫⁻ u, ∫⁻ z, ENNReal.ofReal (heatKernel b (u - x)) *
        transitionKernel η d v ξ (Icc (s + b) (t - b)) (s + b) (t - b) u z ω *
        ENNReal.ofReal (heatKernel b (y - z)) := by
  let a := s + b
  let a' := t - b
  have hsa : s < a := by dsimp [a]; linarith
  have hab : a < a' := by dsimp [a, a']; linarith
  have hbt : a' < t := by dsimp [a']; linarith
  have ha : a - s = b := by dsimp [a]; ring
  have hb' : t - a' = b := by dsimp [a']; ring
  let J := Icc a a'
  let W : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ J X ω)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight_path η hd hv
      ((ENNReal.ofReal_pos.2 hd).trans_le hdl) hξ.measurable_uncurry measurableSet_Icc
      (Metric.isBounded_Icc a a') ω)
  have hclamp {u w : ℝ} (hJ : J ⊆ Icc u w) (X : Path) :
      W (Path.clamp u w X) = W X := congrArg ENNReal.ofReal
    (weight_clamp η ξ hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
      measurableSet_Icc (Metric.isBounded_Icc a a').measure_lt_top hJ X ω)
  have h₁ := split_cleared (hsa.trans hab) hbt x y hW (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [hclamp (Icc_subset_Icc_left hsa.le), mul_one, lintegral_one,
    measure_univ, hb'] at h₁
  have h₂ (z : Plane) := split_cleared hsa hab x z
    (measurable_const (a := (1 : ℝ≥0∞))) hW
  simp only [hclamp (Subset.rfl : J ⊆ Icc a a'), one_mul, lintegral_one,
    measure_univ, ha] at h₂
  have hJ : J ∩ Icc s t = J :=
    inter_eq_left.mpr (Icc_subset_Icc hsa.le hbt.le)
  unfold mass transitionKernel
  rw [Kernel.const_apply, lintegral_dirac]
  change ENNReal.ofReal (heatKernel (t - s) (y - x)) *
      (∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ Icc s t) X ω) ∂bridge s t x y) =
    ∫⁻ u, ∫⁻ z, ENNReal.ofReal (heatKernel b (u - x)) *
      (ENNReal.ofReal (heatKernel (a' - a) (z - u)) *
        (∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ J) X ω) ∂bridge a a' u z)) *
      ENNReal.ofReal (heatKernel b (y - z))
  rw [hJ, inter_self]
  change _ * (∫⁻ X, W X ∂bridge s t x y) = _
  rw [h₁]
  let F (u z : Plane) := ENNReal.ofReal (heatKernel b (u - x)) *
    (ENNReal.ofReal (heatKernel (a' - a) (z - u)) * (∫⁻ X, W X ∂bridge a a' u z)) *
    ENNReal.ofReal (heatKernel b (y - z))
  change _ = ∫⁻ u, ∫⁻ z, F u z
  have hm : Measurable (Function.uncurry F) := by
    have hi := Foundations.Measurability.measurable_lintegral_bridge a a'
      (Ω := Ω) (f := fun p => W p.2) (hW.comp measurable_snd)
    exact (((KPZ.measurable_ofReal_heatKernel b).comp (measurable_fst.sub_const x)).mul
      (((KPZ.measurable_ofReal_heatKernel (a' - a)).comp
        (measurable_snd.sub measurable_fst)).mul
        (hi.comp (measurable_id.prodMk (measurable_const (a := ω)))))).mul
      ((KPZ.measurable_ofReal_heatKernel b).comp (measurable_snd.const_sub y))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro z
  change _ = ∫⁻ u, (_ * _) * ENNReal.ofReal (heatKernel b (y - z))
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_right_comm, h₂ z]
  congr 1
  exact lintegral_congr fun u => mul_assoc _ _ _

/-- The integral of `p_b ⊗ p_b` against `K(z) dz`, as an iterated integral. -/
private theorem flowKernel_aux (K : Plane × Plane → ℝ≥0∞) (hK : Measurable K) {b : ℝ}
    (hb : 0 < b) (x y : Plane) :
    ∫⁻ z, ENNReal.ofReal (heatKernel b (z.1 - x) * heatKernel b (y - z.2))
        ∂(volume.withDensity K) =
      ∫⁻ u, ∫⁻ z, ENNReal.ofReal (heatKernel b (u - x)) * K (u, z) *
        ENNReal.ofReal (heatKernel b (y - z)) := by
  have hf : Measurable fun z : Plane × Plane =>
      ENNReal.ofReal (heatKernel b (z.1 - x) * heatKernel b (y - z.2)) := by
    unfold heatKernel
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hK hf, Measure.volume_eq_prod,
    lintegral_prod _ (hK.mul hf).aemeasurable]
  refine lintegral_congr fun u => lintegral_congr fun z => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (Foundations.HeightHeat.kernel_pos hb _).le]
  ring

/-- At every sample point, the smoothed kernel of the flow `𝒵` of the mollified equation is
`p_{t-s}(y-x)` times the mass of `G^b_{s,t}(x,y)`. -/
public theorem flowKernel_kernelFlow (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {b s t : ℝ} (hb : 0 < b) (hst : s + 2 * b < t) (x y : Plane) (ω : Ω) :
    flowKernel (kernelFlow η d v ξ) b s t x y ω =
      ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        mass η d v ξ (Icc (s + b) (t - b)) s t (Kernel.const Ω (Measure.dirac (x, y))) ω := by
  rw [smoothedForms η hd hv hdl hξ hb hst x y ω, flowKernel, ite_eq_left hst]
  have hst' : s + b < t - b := by linarith
  have hTK := ((Foundations.measurability η d v l hd hv hdl Ω P ξ hξ (s + b) (t - b) hst').2
    (Icc (s + b) (t - b)) measurableSet_Icc).2.1
  exact flowKernel_aux _ (hTK.comp (measurable_id.prodMk (measurable_const (a := ω)))) hb x y

/-- **The gains of the mollified equation are the gains of its flow**: at every sample point,
`G^b_{s,t}(x,y) = log(K^{𝒵,b}_{s,t}(x,y)/p_{t-s}(y-x))` (`02-setting.tex:17`). -/
public theorem smoothedGain_eq_flowGain (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d)
    (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {b s t : ℝ} (hb : 0 < b) (hst : s + 2 * b < t) (x y : Plane) (ω : Ω) :
    smoothedGain η d v ξ b s t x y ω = flowGain (kernelFlow η d v ξ) b s t x y ω := by
  have hp := Foundations.HeightHeat.kernel_pos (show 0 < t - s by linarith) (y - x)
  rw [flowGain, flowKernel_kernelFlow η hd hv hdl hξ hb hst x y ω, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.le, mul_div_cancel_left₀ _ hp.ne', smoothedGain]

/-- The integrable test `(x', y') ↦ p_b(x'-x) p_b(y-y')` at the times `(s+b, t-b)`. -/
@[expose] public def smoothingTest (q : SmoothingTriple) (x y : Plane) : IntegrableTest :=
  ⟨(q.1.2.1 + q.1.1, q.1.2.2 - q.1.1,
      fun z => ENNReal.ofReal (heatKernel q.1.1 (z.1 - x) * heatKernel q.1.1 (y - z.2))), by
    refine ⟨by linarith [q.2.2], by unfold heatKernel; fun_prop, ?_⟩
    dsimp only
    rw [lintegral_heatKernel_three q.2.1 q.2.1 (by linarith [q.2.2])]
    exact ENNReal.ofReal_lt_top⟩

/-- The value of a flow at `smoothingTest q x y` is `K^{Z,b}_{s,t}(x,y)`. -/
public theorem integrableTestValue_smoothingTest {Ω : Type*} (Z : Flow Ω) (q : SmoothingTriple)
    (x y : Plane) (ω : Ω) :
    integrableTestValue Z (smoothingTest q x y) ω =
      (flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω).toReal := by
  rw [flowKernel, ite_eq_left q.2.2]
  rfl

/-- If `Z_{s+b,t-b}` has the mean `p`, then `E[K^{Z,b}_{s,t}(x,y)] = p_{t-s}(y-x)`. -/
public theorem lintegral_flowKernel_of_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Flow Ω} (q : SmoothingTriple)
    (hmean : ∀ f : Plane × Plane → ℝ≥0∞, Measurable f →
      ∫⁻ ω, ∫⁻ z, f z ∂(Z (q.1.2.1 + q.1.1) (q.1.2.2 - q.1.1) ω) ∂P =
        ∫⁻ z, f z * ENNReal.ofReal (heatKernel (q.1.2.2 - q.1.1 - (q.1.2.1 + q.1.1))
          (z.2 - z.1)))
    (x y : Plane) :
    ∫⁻ ω, flowKernel Z q.1.1 q.1.2.1 q.1.2.2 x y ω ∂P =
      ENNReal.ofReal (heatKernel (q.1.2.2 - q.1.2.1) (y - x)) := by
  simp only [flowKernel, ite_eq_left q.2.2]
  rw [hmean _ (by unfold heatKernel; fun_prop),
    lintegral_heatKernel_three q.2.1 q.2.1 (by linarith [q.2.2])]
  congr 2
  ring

end

end KPZ.SHF
