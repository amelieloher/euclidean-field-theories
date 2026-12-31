module

public import KPZ.Proofs.SHF.Modulus.Kernel
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Gaussian

/-!
# A free segment at an end of the path (SHF paper, time modulus)

When the noise is switched off during `[U, T]` at the end of a path on `[S, T]`, the kernel is
the heat smoothing of the kernel on `[S, U]` (Chapman–Kolmogorov at the time `U`, the second
factor being the free heat kernel); tested against `G`, this is the kernel on `[S, U]` tested
against the heat smoothing of `G` in its second variable (`ae_testedKernel_end`). The same holds
at the start (`ae_testedKernel_start`). Chapman–Kolmogorov (`Foundations.ChapmanKolmogorov`)
holds almost surely for fixed ends; Fubini gives it for almost every pair of ends, almost surely.

Also: the kernel does not see a null set of times of the active set (`testedKernel_congr`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.ModulusProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}

/-- A null set of times times the plane is null for space-time (copied from
`KPZ.Rough.spaceTimeMeasure_prod_univ`, which is private to its module). -/
theorem spaceTime_null {I : Set ℝ} (hI : volume I = 0) :
    spaceTimeMeasure l (I ×ˢ (Set.univ : Set Plane)) = 0 := by
  have h1 : volume (I ×ˢ (Set.univ : Set Plane)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hI, zero_mul]
  exact le_antisymm ((Measure.restrict_le_self _).trans_eq h1) bot_le

/-- The test function of a path on a null set of times is zero (copied from
`KPZ.Rough.pathProfile_eq_zero`, which is private to its module). -/
theorem pathProfile_null {I : Set ℝ} (hI : volume I = 0) (X : Path) :
    pathProfile η d v l I X = 0 := by
  have hae : pathProfileFun η d v l I X =ᵐ[spaceTimeMeasure l] 0 := by
    have h3 : ∀ᵐ p ∂spaceTimeMeasure l, p ∉ I ×ˢ (Set.univ : Set Plane) :=
      measure_eq_zero_iff_ae_notMem.1 (spaceTime_null hI)
    filter_upwards [h3] with p hp
    have : p.1 ∉ I := fun h => hp ⟨h, Set.mem_univ _⟩
    simp [pathProfileFun, this]
  unfold pathProfile
  split_ifs with h
  · refine Lp.ext ?_
    filter_upwards [h.coeFn_toLp, hae, Lp.coeFn_zero ℝ 2 (spaceTimeMeasure l)] with p h1 h2 h3
    rw [h1, h2, h3]
  · rfl

omit [MeasurableSpace Ω] in
/-- With no noise during `[S, T]`, the kernel is the heat kernel (at a sample point where
`ξ(0) = 0`). -/
theorem transitionKernel_of_null {I : Set ℝ} {S T : ℝ} (hI : volume (I ∩ Icc S T) = 0) {ω : Ω}
    (hω : ξ 0 ω = 0) (x y : Plane) :
    transitionKernel η d v ξ I S T x y ω = ENNReal.ofReal (heatKernel (T - S) (y - x)) := by
  have hw : ∀ X : Path, weight η d v ξ (I ∩ Icc S T) X ω = 1 := by
    intro X
    simp [weight, pathProfile_null (η := η) (d := d) (v := v) (l := l) hI X, hI, hω]
  simp only [transitionKernel, hw, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one]

omit [IsProbabilityMeasure P] in
/-- `ξ(0) = 0` almost surely. -/
theorem ae_noise_zero (hξ : IsWhiteNoise l ξ P) : ∀ᵐ ω ∂P, ξ 0 ω = 0 := by
  filter_upwards [hξ.ae_eval_smul_add 1 0 0] with ω hω
  simp only [one_smul, add_zero, one_mul] at hω
  linarith

theorem volume_Icc_inter_Icc {S U T : ℝ} : volume (Icc S U ∩ Icc U T) = 0 := by
  refine measure_mono_null (fun z hz => ?_) (measure_singleton U)
  exact le_antisymm hz.1.2 hz.2.1

/-- Chapman–Kolmogorov with a free end segment, for fixed ends. -/
theorem ae_transitionKernel_end (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {S U T : ℝ} (hSU : S < U) (hUT : U < T) (x y : Plane) :
    ∀ᵐ ω ∂P, transitionKernel η d v ξ (Icc S U) S T x y ω =
      ∫⁻ z, transitionKernel η d v ξ (Icc S U) S U x z ω *
        ENNReal.ofReal (heatKernel (T - U) (y - z)) := by
  have hc := Foundations.chapmanKolmogorov η d v l hd hv hdl Ω P ξ hξ (Icc S U) measurableSet_Icc
    S U T hSU hUT x y
  filter_upwards [hc, ae_noise_zero hξ] with ω hω hz
  rw [hω]
  refine lintegral_congr fun z => ?_
  rw [transitionKernel_of_null volume_Icc_inter_Icc hz]

/-- Chapman–Kolmogorov with a free start segment, for fixed ends. -/
theorem ae_transitionKernel_start (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {S U T : ℝ} (hSU : S < U) (hUT : U < T) (x y : Plane) :
    ∀ᵐ ω ∂P, transitionKernel η d v ξ (Icc U T) S T x y ω =
      ∫⁻ z, ENNReal.ofReal (heatKernel (U - S) (z - x)) *
        transitionKernel η d v ξ (Icc U T) U T z y ω := by
  have hc := Foundations.chapmanKolmogorov η d v l hd hv hdl Ω P ξ hξ (Icc U T) measurableSet_Icc
    S U T hSU hUT x y
  have hn : volume (Icc U T ∩ Icc S U) = 0 := by
    rw [inter_comm]
    exact volume_Icc_inter_Icc
  filter_upwards [hc, ae_noise_zero hξ] with ω hω hz
  rw [hω]
  refine lintegral_congr fun z => ?_
  rw [transitionKernel_of_null hn hz]

/-- From "for every pair of ends, almost surely" to "almost surely, for almost every pair". -/
theorem ae_ae_of_forall {A B : (Plane × Plane) × Ω → ℝ≥0∞} (hA : Measurable A)
    (hB : Measurable B) (h : ∀ z, ∀ᵐ ω ∂P, A (z, ω) = B (z, ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(volume : Measure (Plane × Plane)), A (z, ω) = B (z, ω) := by
  have hm : MeasurableSet {x : (Plane × Plane) × Ω | A x = B x} := measurableSet_eq_fun hA hB
  have hm' : MeasurableSet {x : (Plane × Plane) × Ω | A (x.1, x.2) = B (x.1, x.2)} := hm
  exact (Measure.ae_ae_comm (μ := (volume : Measure (Plane × Plane))) (ν := P)
    (p := fun z ω => A (z, ω) = B (z, ω)) hm').1 (ae_of_all _ h)

/-- Measurability of the right side of Chapman–Kolmogorov with a free end segment. -/
theorem measurable_ck_end {F : Plane → Plane → Ω → ℝ≥0∞}
    (hF : Measurable fun p : (Plane × Plane) × Ω => F p.1.1 p.1.2 p.2) (r : ℝ) :
    Measurable fun p : (Plane × Plane) × Ω =>
      ∫⁻ w, F p.1.1 w p.2 * ENNReal.ofReal (heatKernel r (p.1.2 - w)) := by
  have hq : Measurable fun q : ((Plane × Plane) × Ω) × Plane =>
      F q.1.1.1 q.2 q.1.2 * ENNReal.ofReal (heatKernel r (q.1.1.2 - q.2)) :=
    (hF.comp ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)).mul
      (measurable_heat _ measurable_fst.fst.snd measurable_snd)
  exact hq.lintegral_prod_right'

/-- Measurability of the right side of Chapman–Kolmogorov with a free start segment. -/
theorem measurable_ck_start {F : Plane → Plane → Ω → ℝ≥0∞}
    (hF : Measurable fun p : (Plane × Plane) × Ω => F p.1.1 p.1.2 p.2) (r : ℝ) :
    Measurable fun p : (Plane × Plane) × Ω =>
      ∫⁻ w, ENNReal.ofReal (heatKernel r (w - p.1.1)) * F w p.1.2 p.2 := by
  have hq : Measurable fun q : ((Plane × Plane) × Ω) × Plane =>
      ENNReal.ofReal (heatKernel r (q.2 - q.1.1.1)) * F q.2 q.1.1.2 q.1.2 :=
    (measurable_heat _ measurable_snd measurable_fst.fst.fst).mul
      (hF.comp ((measurable_snd.prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd))
  exact hq.lintegral_prod_right'

/-- Tonelli for the free end segment. -/
theorem lintegral_end_swap {K : Plane × Plane → ℝ≥0∞} (hK : Measurable K)
    {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) (r : ℝ) :
    ∫⁻ z, G z * ∫⁻ w, K (z.1, w) * ENNReal.ofReal (heatKernel r (z.2 - w)) =
      ∫⁻ z, smoothEnd r G z * K z := by
  have h3 : Measurable fun p : Plane × (Plane × Plane) =>
      G (p.1, p.2.2) * (K (p.1, p.2.1) * ENNReal.ofReal (heatKernel r (p.2.2 - p.2.1))) :=
    (hG.comp (measurable_fst.prodMk measurable_snd.snd)).mul
      ((hK.comp (measurable_fst.prodMk measurable_snd.fst)).mul
        (measurable_heat _ measurable_snd.snd measurable_snd.fst))
  have hin : Measurable fun z : Plane × Plane =>
      ∫⁻ w, K (z.1, w) * ENNReal.ofReal (heatKernel r (z.2 - w)) := by
    have hq : Measurable fun q : (Plane × Plane) × Plane =>
        K (q.1.1, q.2) * ENNReal.ofReal (heatKernel r (q.1.2 - q.2)) :=
      (hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (measurable_heat _ measurable_fst.snd measurable_snd)
    exact hq.lintegral_prod_right'
  rw [Measure.volume_eq_prod, lintegral_prod _ ?_, lintegral_prod _ ?_]
  rotate_left
  · exact ((measurable_smoothEnd r hG).mul hK).aemeasurable
  · exact (hG.mul hin).aemeasurable
  refine lintegral_congr fun x => ?_
  have h3x : Measurable fun p : Plane × Plane =>
      G (x, p.2) * (K (x, p.1) * ENNReal.ofReal (heatKernel r (p.2 - p.1))) :=
    h3.comp (measurable_const.prodMk measurable_id)
  calc ∫⁻ y, G (x, y) * ∫⁻ w, K (x, w) * ENNReal.ofReal (heatKernel r (y - w))
      = ∫⁻ y, ∫⁻ w, G (x, y) * (K (x, w) * ENNReal.ofReal (heatKernel r (y - w))) := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul]
        exact (hK.comp (measurable_const.prodMk measurable_id)).mul
          (measurable_heat _ measurable_const measurable_id)
    _ = ∫⁻ w, ∫⁻ y, G (x, y) * (K (x, w) * ENNReal.ofReal (heatKernel r (y - w))) :=
        lintegral_lintegral_swap (h3x.comp measurable_swap).aemeasurable
    _ = ∫⁻ w, smoothEnd r G (x, w) * K (x, w) := by
        refine lintegral_congr fun w => ?_
        unfold smoothEnd
        rw [← lintegral_mul_const]
        · refine lintegral_congr fun y => ?_
          simp only
          ring
        · exact (hG.comp (measurable_const.prodMk measurable_id)).mul
            (measurable_heat _ measurable_id measurable_const)

/-- Tonelli for the free start segment. -/
theorem lintegral_start_swap {K : Plane × Plane → ℝ≥0∞} (hK : Measurable K)
    {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) (r : ℝ) :
    ∫⁻ z, G z * ∫⁻ w, ENNReal.ofReal (heatKernel r (w - z.1)) * K (w, z.2) =
      ∫⁻ z, smoothStart r G z * K z := by
  have h3 : Measurable fun p : Plane × (Plane × Plane) =>
      G (p.2.2, p.1) * (ENNReal.ofReal (heatKernel r (p.2.1 - p.2.2)) * K (p.2.1, p.1)) :=
    (hG.comp (measurable_snd.snd.prodMk measurable_fst)).mul
      ((measurable_heat _ measurable_snd.fst measurable_snd.snd).mul
        (hK.comp (measurable_snd.fst.prodMk measurable_fst)))
  have hin : Measurable fun z : Plane × Plane =>
      ∫⁻ w, ENNReal.ofReal (heatKernel r (w - z.1)) * K (w, z.2) := by
    have hq : Measurable fun q : (Plane × Plane) × Plane =>
        ENNReal.ofReal (heatKernel r (q.2 - q.1.1)) * K (q.2, q.1.2) :=
      (measurable_heat _ measurable_snd measurable_fst.fst).mul
        (hK.comp (measurable_snd.prodMk measurable_fst.snd))
    exact hq.lintegral_prod_right'
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ ?_, lintegral_prod_symm _ ?_]
  rotate_left
  · exact ((measurable_smoothStart r hG).mul hK).aemeasurable
  · exact (hG.mul hin).aemeasurable
  refine lintegral_congr fun y => ?_
  have h3y : Measurable fun p : Plane × Plane =>
      G (p.2, y) * (ENNReal.ofReal (heatKernel r (p.1 - p.2)) * K (p.1, y)) :=
    h3.comp (measurable_const.prodMk measurable_id)
  calc ∫⁻ x, G (x, y) * ∫⁻ w, ENNReal.ofReal (heatKernel r (w - x)) * K (w, y)
      = ∫⁻ x, ∫⁻ w, G (x, y) * (ENNReal.ofReal (heatKernel r (w - x)) * K (w, y)) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_const_mul]
        exact (measurable_heat _ measurable_id measurable_const).mul
          (hK.comp (measurable_id.prodMk measurable_const))
    _ = ∫⁻ w, ∫⁻ x, G (x, y) * (ENNReal.ofReal (heatKernel r (w - x)) * K (w, y)) :=
        lintegral_lintegral_swap (h3y.comp measurable_swap).aemeasurable
    _ = ∫⁻ w, smoothStart r G (w, y) * K (w, y) := by
        refine lintegral_congr fun w => ?_
        unfold smoothStart
        rw [← lintegral_mul_const]
        · refine lintegral_congr fun x => ?_
          simp only
          ring
        · exact (hG.comp (measurable_id.prodMk measurable_const)).mul
            (measurable_heat _ measurable_const measurable_id)

/-- **A free end segment.** With the noise off during `[U, T]`, the kernel on `[S, T]` tested
against `G` is the kernel on `[S, U]` tested against the heat smoothing of `G` at the end. -/
public theorem ae_testedKernel_end (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {S U T : ℝ} (hSU : S < U) (hUT : U < T)
    {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) :
    ∀ᵐ ω ∂P, testedKernel η d v ξ (Icc S U) S T G ω =
      testedKernel η d v ξ (Icc S U) S U (smoothEnd (T - U) G) ω := by
  have hKT := measurable_transitionKernel (η := η) (P := P) hd hv hdl hξ measurableSet_Icc
    (hSU.trans hUT) (I := Icc S U)
  have hK := measurable_transitionKernel (η := η) (P := P) hd hv hdl hξ measurableSet_Icc hSU
    (I := Icc S U)
  have hae := ae_ae_of_forall hKT
    (measurable_ck_end (F := transitionKernel η d v ξ (Icc S U) S U) hK (T - U))
    (fun z => ae_transitionKernel_end hd hv hdl hξ hSU hUT z.1 z.2)
  filter_upwards [hae] with ω hω
  have hKω : Measurable fun p : Plane × Plane =>
      transitionKernel η d v ξ (Icc S U) S U p.1 p.2 ω :=
    measurable_slice_three (F := transitionKernel η d v ξ (Icc S U) S U) hK ω
  unfold testedKernel
  rw [← lintegral_end_swap (K := fun p => transitionKernel η d v ξ (Icc S U) S U p.1 p.2 ω)
    hKω hG (T - U)]
  refine lintegral_congr_ae (hω.mono fun z hz => ?_)
  simp only [hz]

/-- **A free start segment.** With the noise off during `[S, U]`, the kernel on `[S, T]` tested
against `G` is the kernel on `[U, T]` tested against the heat smoothing of `G` at the start. -/
public theorem ae_testedKernel_start (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) {S U T : ℝ} (hSU : S < U) (hUT : U < T)
    {G : Plane × Plane → ℝ≥0∞} (hG : Measurable G) :
    ∀ᵐ ω ∂P, testedKernel η d v ξ (Icc U T) S T G ω =
      testedKernel η d v ξ (Icc U T) U T (smoothStart (U - S) G) ω := by
  have hKT := measurable_transitionKernel (η := η) (P := P) hd hv hdl hξ measurableSet_Icc
    (hSU.trans hUT) (I := Icc U T)
  have hK := measurable_transitionKernel (η := η) (P := P) hd hv hdl hξ measurableSet_Icc hUT
    (I := Icc U T)
  have hae := ae_ae_of_forall hKT
    (measurable_ck_start (F := transitionKernel η d v ξ (Icc U T) U T) hK (U - S))
    (fun z => ae_transitionKernel_start hd hv hdl hξ hSU hUT z.1 z.2)
  filter_upwards [hae] with ω hω
  have hKω : Measurable fun p : Plane × Plane =>
      transitionKernel η d v ξ (Icc U T) U T p.1 p.2 ω :=
    measurable_slice_three (F := transitionKernel η d v ξ (Icc U T) U T) hK ω
  unfold testedKernel
  rw [← lintegral_start_swap (K := fun p => transitionKernel η d v ξ (Icc U T) U T p.1 p.2 ω)
    hKω hG (U - S)]
  refine lintegral_congr_ae (hω.mono fun z hz => ?_)
  simp only [hz]

end KPZ.SHF.ModulusProof
