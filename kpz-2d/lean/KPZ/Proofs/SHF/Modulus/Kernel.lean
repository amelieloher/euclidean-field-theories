module

public import KPZ.Defs.SHF.Kernels
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Sec08.Rough.Null
import KPZ.Proofs.Common.GaussianKernels

/-!
# Tested kernels of the mollified equation (SHF paper, time modulus)

For a test `G ≥ 0` on `ℝ² × ℝ²`, an active set `I` and times `S < T`,
`testedKernel η d v ξ I S T G ω = ∫∫ G(x,y) K^I_{S,T}(x,y) dx dy`, with
`K^I_{S,T} = transitionKernel η d v ξ I S T`. The kernels of the flow are `I = [S, T]`.

* `lintegral_testedKernel`: `E ∫∫ G K^I_{S,T} = ∫∫ G(x,y) p_{T-S}(y-x) dx dy`
  (`Foundations.MassMeanOne` and Tonelli).
* `ae_testedKernel_end`, `ae_testedKernel_start` (in `Modulus/Split.lean`): Chapman–Kolmogorov
  with a free segment at the end (resp. the start) of the path.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.ModulusProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]

/-- `∫∫ G(x,y) K^I_{S,T}(x,y) dx dy`, in `[0, ∞]`. -/
@[expose] public noncomputable def testedKernel (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (I : Set ℝ) (S T : ℝ) (G : Plane × Plane → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ z, G z * transitionKernel η d v ξ I S T z.1 z.2 ω

/-- The heat smoothing of a test in its second variable:
`smoothEnd r G (x, z) = ∫ G(x,y) p_r(y - z) dy`. -/
@[expose] public noncomputable def smoothEnd (r : ℝ) (G : Plane × Plane → ℝ≥0∞)
    (z : Plane × Plane) : ℝ≥0∞ :=
  ∫⁻ y, G (z.1, y) * ENNReal.ofReal (heatKernel r (y - z.2))

/-- The heat smoothing of a test in its first variable:
`smoothStart r G (z, y) = ∫ G(x,y) p_r(z - x) dx`. -/
@[expose] public noncomputable def smoothStart (r : ℝ) (G : Plane × Plane → ℝ≥0∞)
    (z : Plane × Plane) : ℝ≥0∞ :=
  ∫⁻ x, G (x, z.2) * ENNReal.ofReal (heatKernel r (z.1 - x))

/-- Measurability of a heat kernel at a difference of measurable points. -/
public theorem measurable_heat {α : Type*} [MeasurableSpace α] (r : ℝ) {f g : α → Plane}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => ENNReal.ofReal (heatKernel r (f a - g a)) := by
  unfold heatKernel
  fun_prop

/-- Swapping the two factors of a measurable function of three variables. -/
public theorem measurable_swap_three {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {F : α → β → γ → ℝ≥0∞}
    (h : Measurable fun p : (α × β) × γ => F p.1.1 p.1.2 p.2) :
    Measurable fun p : γ × (α × β) => F p.2.1 p.2.2 p.1 :=
  h.comp measurable_swap

/-- A section of a measurable function of three variables. -/
public theorem measurable_section_three {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {F : α → β → γ → ℝ≥0∞}
    (h : Measurable fun p : (α × β) × γ => F p.1.1 p.1.2 p.2) (z : α × β) :
    Measurable fun c : γ => F z.1 z.2 c :=
  h.comp (measurable_const.prodMk measurable_id)

/-- A slice of a measurable function of three variables at a fixed last variable. -/
public theorem measurable_slice_three {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {F : α → β → γ → ℝ≥0∞}
    (h : Measurable fun p : (α × β) × γ => F p.1.1 p.1.2 p.2) (c : γ) :
    Measurable fun z : α × β => F z.1 z.2 c :=
  h.comp (measurable_id.prodMk measurable_const)

public theorem measurable_smoothEnd (r : ℝ) {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) :
    Measurable (smoothEnd r G) := by
  have h1 : Measurable fun p : (Plane × Plane) × Plane => G (p.1.1, p.2) :=
    hG.comp (measurable_fst.fst.prodMk measurable_snd)
  have hf : Measurable fun p : (Plane × Plane) × Plane =>
      G (p.1.1, p.2) * ENNReal.ofReal (heatKernel r (p.2 - p.1.2)) :=
    h1.mul (measurable_heat r measurable_snd measurable_fst.snd)
  unfold smoothEnd
  exact hf.lintegral_prod_right'

public theorem measurable_smoothStart (r : ℝ) {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) :
    Measurable (smoothStart r G) := by
  have h1 : Measurable fun p : (Plane × Plane) × Plane => G (p.2, p.1.2) :=
    hG.comp (measurable_snd.prodMk measurable_fst.snd)
  have hf : Measurable fun p : (Plane × Plane) × Plane =>
      G (p.2, p.1.2) * ENNReal.ofReal (heatKernel r (p.1.1 - p.2)) :=
    h1.mul (measurable_heat r measurable_fst.fst measurable_snd)
  unfold smoothStart
  exact hf.lintegral_prod_right'

section Noise

variable {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

/-- The kernel is jointly measurable in the ends and the sample point. -/
public theorem measurable_transitionKernel (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) {I : Set ℝ} (hI : MeasurableSet I)
    {S T : ℝ} (hST : S < T) :
    Measurable (fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ I S T p.1.1 p.1.2 p.2) :=
  ((Foundations.measurability η d v l hd hv hdl Ω P ξ hξ S T hST).2 I hI).2.1

/-- The tested kernel is measurable in the sample point. -/
public theorem measurable_testedKernel (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) {I : Set ℝ} (hI : MeasurableSet I)
    {S T : ℝ} (hST : S < T) {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) :
    Measurable (testedKernel η d v ξ I S T G) := by
  have hK := measurable_swap_three
    (measurable_transitionKernel (η := η) (P := P) hd hv hdl hξ hI hST)
  have hf : Measurable fun p : Ω × (Plane × Plane) =>
      G p.2 * transitionKernel η d v ξ I S T p.2.1 p.2.2 p.1 :=
    (hG.comp measurable_snd).mul hK
  unfold testedKernel
  exact hf.lintegral_prod_right'

/-- `E K^I_{S,T}(x,y) = p_{T-S}(y - x)`. -/
public theorem lintegral_transitionKernel (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) {I : Set ℝ} (hI : MeasurableSet I)
    {S T : ℝ} (hST : S < T) (x y : Plane) :
    ∫⁻ ω, transitionKernel η d v ξ I S T x y ω ∂P =
      ENNReal.ofReal (heatKernel (T - S) (y - x)) := by
  have h := (Foundations.massMeanOne η d v l hd hv hdl Ω P ξ hξ I hI S T hST
    (Measure.dirac (x, y)) inferInstance).2
  have he : ∀ ω, transitionKernel η d v ξ I S T x y ω =
      ENNReal.ofReal (heatKernel (T - S) (y - x)) *
        mass η d v ξ I S T (Kernel.const Ω (Measure.dirac (x, y))) ω := by
    intro ω
    simp only [transitionKernel, mass, Kernel.const_apply, lintegral_dirac]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, mul_one]

/-- `E ∫∫ G K^I_{S,T} = ∫∫ G(x,y) p_{T-S}(y-x) dx dy`. -/
public theorem lintegral_testedKernel (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P) {I : Set ℝ} (hI : MeasurableSet I)
    {S T : ℝ} (hST : S < T) {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, testedKernel η d v ξ I S T G ω ∂P =
      ∫⁻ z, G z * ENNReal.ofReal (heatKernel (T - S) (z.2 - z.1)) := by
  have hK := measurable_transitionKernel (η := η) (P := P) hd hv hdl hξ hI hST
  have hf : Measurable fun p : Ω × (Plane × Plane) =>
      G p.2 * transitionKernel η d v ξ I S T p.2.1 p.2.2 p.1 :=
    (hG.comp measurable_snd).mul (measurable_swap_three hK)
  unfold testedKernel
  rw [lintegral_lintegral_swap hf.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [lintegral_const_mul _ (measurable_section_three hK z),
    lintegral_transitionKernel hd hv hdl hξ hI hST]

end Noise

end KPZ.SHF.ModulusProof
