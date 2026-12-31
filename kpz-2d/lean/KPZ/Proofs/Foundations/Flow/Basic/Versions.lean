module

public import KPZ.Proofs.Foundations.Flow.Basic.Kernels
import KPZ.Proofs.Foundations.Flow.Basic.Cell
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous positive kernel versions

Use the short-interval kernel bound and compose the versions over the cell
using the kernel law of Section 8.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal

namespace KPZ.Foundations.FlowProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {s u t : ℝ}

/-- A jointly measurable, almost surely continuous and positive representative of the kernel. -/
structure KernelVersion (P : Measure Ω) (T : Plane × Plane → Ω → ℝ≥0∞) where
  kernel : Ω → Plane × Plane → ℝ
  measurable : Measurable (Function.uncurry kernel)
  pointwise : ∀ z, ∀ᵐ ω ∂P, T z ω = ENNReal.ofReal (kernel ω z)
  regular : ∀ᵐ ω ∂P, Continuous (kernel ω) ∧ ∀ z, 0 < kernel ω z

theorem ae_section {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    [SFinite P] {F G : X × Ω → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (he : ∀ x, ∀ᵐ ω ∂P, F (x, ω) = G (x, ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂μ, F (x, ω) = G (x, ω) :=
  (Measure.ae_ae_comm (μ := μ) (ν := P) (p := fun x ω => F (x, ω) = G (x, ω))
    (measurableSet_eq_fun hF hG)).1 (Eventually.of_forall he)

theorem ae_same_version {T : Plane × Plane → Ω → ℝ≥0∞} (K L : KernelVersion P T) :
    ∀ᵐ ω ∂P, K.kernel ω = L.kernel ω := by
  have he (n : ℕ) : ∀ᵐ ω ∂P, ENNReal.ofReal (K.kernel ω (denseSeq _ n)) =
      ENNReal.ofReal (L.kernel ω (denseSeq _ n)) := by
    filter_upwards [K.pointwise (denseSeq _ n), L.pointwise (denseSeq _ n)] with ω hK hL
    exact hK.symm.trans hL
  filter_upwards [K.regular, L.regular, ae_all_iff.2 he] with ω hK hL h
  apply hK.1.ext_on (denseRange_denseSeq _) hL.1
  rintro _ ⟨n, rfl⟩
  exact (ENNReal.ofReal_eq_ofReal_iff (hK.2 _).le (hL.2 _).le).1 (h n)

@[expose] noncomputable def composeKernel (l : ℝ≥0∞)
    (K L : Ω → Plane × Plane → ℝ) (ω : Ω) (xy : Plane × Plane) : ℝ :=
  ∫ z in cell l, K ω (xy.1, z) * L ω (z, xy.2)

private theorem measurable_compose {K L : Ω → Plane × Plane → ℝ}
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L)) :
    Measurable (Function.uncurry (composeKernel l K L)) := by
  have hm : Measurable (fun q : (Ω × (Plane × Plane)) × Plane =>
      K q.1.1 (q.1.2.1, q.2) * L q.1.1 (q.2, q.1.2.2)) :=
    (hK.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).mul
      (hL.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cell l))).measurable

omit [MeasurableSpace Ω] in
private theorem compose_continuous (hl : 0 < l) (hlt : l < ⊤)
    {K L : Ω → Plane × Plane → ℝ} {ω : Ω}
    (hK : Continuous (K ω)) (hL : Continuous (L ω)) :
    Continuous (composeKernel l K L ω) :=
  continuous_cell_integral hl hlt
    ((hK.comp (continuous_fst.fst.prodMk continuous_snd)).mul
      (hL.comp (continuous_snd.prodMk continuous_fst.snd)))

omit [MeasurableSpace Ω] in
private theorem compose_positive (hl : 0 < l) (hlt : l < ⊤)
    {K L : Ω → Plane × Plane → ℝ} {ω : Ω}
    (hK : Continuous (K ω)) (hL : Continuous (L ω))
    (hKp : ∀ z, 0 < K ω z) (hLp : ∀ z, 0 < L ω z) (xy : Plane × Plane) :
    0 < composeKernel l K L ω xy :=
  integral_cell_pos hl hlt
    ((hK.comp (continuous_const.prodMk continuous_id)).mul
      (hL.comp (continuous_id.prodMk continuous_const)))
    (fun z => mul_pos (hKp (xy.1, z)) (hLp (z, xy.2)))

omit [MeasurableSpace Ω] in
theorem compose_integral (hl : 0 < l) (hlt : l < ⊤)
    {K L : Ω → Plane × Plane → ℝ} {ω : Ω}
    (hK : Continuous (K ω)) (hL : Continuous (L ω))
    (hKp : ∀ z, 0 < K ω z) (hLp : ∀ z, 0 < L ω z) (xy : Plane × Plane) :
    ENNReal.ofReal (composeKernel l K L ω xy) =
      ∫⁻ z in cell l, ENNReal.ofReal (K ω (xy.1, z)) * ENNReal.ofReal (L ω (z, xy.2)) := by
  have hc : Continuous (fun z => K ω (xy.1, z) * L ω (z, xy.2)) :=
    (hK.comp (continuous_const.prodMk continuous_id)).mul
      (hL.comp (continuous_id.prodMk continuous_const))
  rw [composeKernel, ofReal_integral_eq_lintegral_ofReal (integrable_cell hl hlt hc)
    (Eventually.of_forall fun z => (mul_pos (hKp (xy.1, z)) (hLp (z, xy.2))).le)]
  exact lintegral_congr fun z => ENNReal.ofReal_mul (hKp (xy.1, z)).le

variable [IsProbabilityMeasure P]

noncomputable def composeVersion (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hsu : s < u) (hut : u < t)
    (K : KernelVersion P (torusKernel η d v ξ s u))
    (L : KernelVersion P (torusKernel η d v ξ u t)) :
    KernelVersion P (torusKernel η d v ξ s t) where
  kernel := composeKernel l K.kernel L.kernel
  measurable := measurable_compose K.measurable L.measurable
  regular := by
    have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
    filter_upwards [K.regular, L.regular] with ω hK hL
    exact ⟨compose_continuous hl hlt hK.1 hL.1, compose_positive hl hlt hK.1 hL.1 hK.2 hL.2⟩
  pointwise := by
    rintro ⟨x, y⟩
    have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
    have hm (a b : ℝ) := measurable_torus (measurable_planar (η := η) hd hv hl
      hξ.measurable_uncurry a b)
    have hK := ae_section (μ := volume.restrict (cell l))
      ((hm s u).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      ((K.measurable.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).ennreal_ofReal)
      (fun z => K.pointwise (x, z))
    have hL := ae_section (μ := volume.restrict (cell l))
      ((hm u t).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
      ((L.measurable.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))).ennreal_ofReal)
      (fun z => L.pointwise (z, y))
    filter_upwards [torus_comp (η := η) hd hv hdl hξ.toIsWhiteNoise hξ.measurable_uncurry hsu hut x y,
      K.regular, L.regular, hK, hL] with ω h hKr hLr hKe hLe
    rw [h, compose_integral hl hlt hKr.1 hLr.1 hKr.2 hLr.2]
    apply lintegral_congr_ae
    filter_upwards [hKe, hLe] with z hz hz'
    exact congrArg₂ (· * ·) hz hz'

theorem composeVersion_kernel (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hsu : s < u) (hut : u < t)
    (K : KernelVersion P (torusKernel η d v ξ s u))
    (L : KernelVersion P (torusKernel η d v ξ u t)) :
    (composeVersion hd hv hdl hlt hξ hsu hut K L).kernel = composeKernel l K.kernel L.kernel := by
  unfold composeVersion
  rfl

private theorem short_version (h : KernelBound.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hst : s < t) (hshort : t - s ≤ 1) :
    Nonempty (KernelVersion P (torusKernel η d v ξ s t)) := by
  obtain ⟨_, hC⟩ := h η d l hd hdl hlt 0 (t - s) v (sub_pos.2 hst)
  obtain ⟨K, A, hm, _, hA, _, he, hr⟩ :=
    hC v hv le_rfl Ω P ξ hξ s t le_rfl hshort
  refine ⟨⟨K, hm, he, ?_⟩⟩
  filter_upwards [hr] with ω hω
  exact ⟨hω.1.continuous, fun z => (inv_pos.mpr (zero_lt_one.trans_le (hA ω))).trans_le (hω.2 z).1⟩

theorem kernel_version (h : KernelBound.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hst : s < t) : Nonempty (KernelVersion P (torusKernel η d v ξ s t)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (t - s)
  revert t
  induction n with
  | zero =>
    intro t hst hn
    simp only [Nat.cast_zero] at hn
    exact (not_le_of_gt (sub_pos.2 hst) hn).elim
  | succ n ih =>
    intro t hst hn
    by_cases hshort : t - s ≤ 1
    · exact short_version h hd hv hdl hlt hξ hst hshort
    · have hsu : s < t - 1 := by linarith
      have hut : t - 1 < t := by linarith
      have hlen : t - 1 - s ≤ (n : ℝ) := by
        rw [Nat.cast_succ] at hn
        linarith
      obtain ⟨K⟩ := ih hsu hlen
      obtain ⟨L⟩ := short_version (η := η) h hd hv hdl hlt hξ hut (by linarith)
      exact ⟨composeVersion hd hv hdl hlt hξ hsu hut K L⟩

end KPZ.Foundations.FlowProof
