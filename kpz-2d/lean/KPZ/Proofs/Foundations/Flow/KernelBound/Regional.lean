module

public import KPZ.Defs.Flow
public import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Common.Lattice

/-!
# Interval-local representatives of the periodised kernel

All profiles in the lattice sum are supported in the active time interval.
Their regional series gives a version measurable for the interval noise.
-/

public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations.KernelProof

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}

private theorem interval_volume_lt_top (s t : ℝ) : volume (Icc s t) < ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- Each profile is supported in the active time interval. -/
theorem profile_support (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (s t : ℝ) (X : Path) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Icc s t ×ˢ (univ : Set Plane) →
      pathProfile η d v l (Icc s t) X p = 0 := by
  filter_upwards [Profile.ae_profile_eq η hd hv hl measurableSet_Icc
    (interval_volume_lt_top s t) X] with p hp hout
  have ht : p.1 ∉ Icc s t := fun hs => hout ⟨hs, mem_univ _⟩
  rw [hp, pathProfileFun, indicator_of_notMem ht, mul_zero, zero_mul]

/-- Express the kernel using the fixed standard bridge law. -/
theorem kernel_stdBridge (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ (Icc s t) s t x y ω =
      ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        ∫⁻ b, ENNReal.ofReal
          (weight η d v ξ (Icc s t) (bridgePath s t x y b) ω) ∂stdBridge := by
  have hp := Profile.continuous_profile η hd hv hl measurableSet_Icc (interval_volume_lt_top s t)
  have hw : Measurable (fun X => ENNReal.ofReal (weight η d v ξ (Icc s t) X ω)) :=
    ((hξ.comp (hp.measurable.prodMk measurable_const)).sub_const _).exp.ennreal_ofReal
  have hb : Measurable (bridgePath s t x y) :=
    (Measurability.measurable_bridgePath s t).comp
      (f := fun b : C(unitInterval, Plane) => ((x, y), b)) measurable_prodMk_left
  rw [transitionKernel, inter_self, bridge, lintegral_map hw hb]

/-- Kernel evaluations are jointly measurable for a jointly measurable noise process. -/
theorem measurable_torusKernel (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (s t : ℝ) :
    Measurable (fun q : Ω × (Plane × Plane) => torusKernel η d v ξ s t q.2 q.1) := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  apply Measurable.tsum
  intro β
  simp_rw [kernel_stdBridge hd hv hl hξ]
  have hk : Measurable (fun q : Ω × (Plane × Plane) =>
      ENNReal.ofReal (heatKernel (t - s) (q.2.2 - (q.2.1 + (β : Plane))))) := by
    unfold heatKernel
    fun_prop
  have hb : Measurable (fun q : (Ω × (Plane × Plane)) × C(unitInterval, Plane) =>
      bridgePath s t (q.1.2.1 + (β : Plane)) q.1.2.2 q.2) :=
    (Measurability.measurable_bridgePath s t).comp
      (f := fun q : (Ω × (Plane × Plane)) × C(unitInterval, Plane) =>
        ((q.1.2.1 + (β : Plane), q.1.2.2), q.2))
      (((measurable_fst.snd.fst.add_const (β : Plane)).prodMk measurable_fst.snd.snd).prodMk
        measurable_snd)
  have hp := Profile.continuous_profile η hd hv hl measurableSet_Icc (interval_volume_lt_top s t)
  refine hk.mul ?_
  apply Measurable.lintegral_prod_right
  exact ((hξ.comp ((hp.measurable.comp hb).prodMk measurable_fst.fst)).sub_const _).exp.ennreal_ofReal

private theorem ae_transition_series {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) (s t : ℝ)
    (E : Regional.Basis l (Icc s t ×ˢ (univ : Set Plane))) (x y : Plane) :
    (fun ω => transitionKernel η d v (E.series ξ) (Icc s t) s t x y ω) =ᵐ[P]
      fun ω => transitionKernel η d v ξ (Icc s t) s t x y ω := by
  have hE : Measurable (Function.uncurry (E.series ξ)) :=
    E.measurable_series.mono
      (sup_le_sup le_rfl (MeasurableSpace.comap_mono (Regional.noiseSigma_le hξ))) le_rfl
  let X := bridgePath s t x y
  have hmX : Measurable X :=
    (Measurability.measurable_bridgePath s t).comp
      (f := fun b : C(unitInterval, Plane) => ((x, y), b)) measurable_prodMk_left
  let f (b : C(unitInterval, Plane)) := pathProfile η d v l (Icc s t) (X b)
  have hf : Measurable f :=
    (Profile.continuous_profile η hd hv hl measurableSet_Icc
      (interval_volume_lt_top s t)).measurable.comp hmX
  have hm : Measurable (fun q : C(unitInterval, Plane) × Ω => (f q.1, q.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  have he : ∀ᵐ ω ∂P, ∀ᵐ b ∂stdBridge, E.series ξ (f b) ω = ξ (f b) ω :=
    (Measure.ae_ae_comm (p := fun b ω => E.series ξ (f b) ω = ξ (f b) ω)
      (measurableSet_eq_fun (hE.comp hm) (hξ.measurable_uncurry.comp hm))).mp <|
      ae_of_all _ fun b =>
        E.series_ae_eq hξ (profile_support (η := η) hd hv hl s t (X b))
  filter_upwards [he] with ω hω
  rw [kernel_stdBridge hd hv hl hE, kernel_stdBridge hd hv hl hξ.measurable_uncurry]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hω] with b hb
  simp only [f, X] at hb
  simp only [weight, hb]

/-- The interval-restricted series yields a version at each fixed pair of endpoints. -/
theorem ae_torusKernel_series {P : Measure Ω} [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) (s t : ℝ)
    (E : Regional.Basis l (Icc s t ×ˢ (univ : Set Plane))) (z : Plane × Plane) :
    (fun ω => torusKernel η d v (E.series ξ) s t z ω) =ᵐ[P]
      fun ω => torusKernel η d v ξ s t z ω := by
  let : Countable (lattice l) := KPZ.countable_lattice l
  filter_upwards [ae_all_iff.2 fun β : lattice l =>
    ae_transition_series (η := η) hd hv hl hξ s t E (z.1 + β) z.2] with ω hω
  exact tsum_congr hω

end KPZ.Foundations.KernelProof
