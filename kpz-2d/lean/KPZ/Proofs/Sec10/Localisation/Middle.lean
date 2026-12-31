module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Additivity
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Sampled
import KPZ.Proofs.Sec09a.LocalTest.TwoCuts

/-! A uniform test bound on free bridges also holds on a middle piece with
the noise removed, as used in Step 3 of the proof of Proposition 10.5. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalisationProof

open Foundations

private theorem middle_bridge_test {s a b u : ℝ} (hsa : s < a) (hab : a < b) (hbu : b < u)
    (x y : Plane) {F G H : Path → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H) {c : ℝ≥0∞}
    (hGbound : ∀ v w, (∫⁻ X, G X ∂bridge a b v w) ≤ c) :
    (∫⁻ X, F (Path.clamp s a X) * (G (Path.clamp a b X) * H (Path.clamp b u X))
      ∂bridge s u x y) ≤
      c * ∫⁻ X, F (Path.clamp s a X) * H (Path.clamp b u X) ∂bridge s u x y := by
  have h₁ := LocalTest.twoCut_integral s a b u hsa hab hbu x y F G H hF hG hH 1 measurable_one
  have h₂ := LocalTest.twoCut_integral s a b u hsa hab hbu x y F 1 H hF measurable_one hH
    1 measurable_one
  have hd : (∫⁻ X, F (Path.clamp s a X) * (G (Path.clamp a b X) * H (Path.clamp b u X))
      ∂bridge s u x y) =
      ∫⁻ X, F (Path.clamp s a X) * G (Path.clamp a b X) * H (Path.clamp b u X)
        ∂bridge s u x y :=
    lintegral_congr fun _ => (mul_assoc _ _ _).symm
  rw [hd]
  simp only [Pi.one_apply, mul_one] at h₁
  simp only [Pi.one_apply, mul_one, lintegral_const, measure_univ] at h₂
  rw [h₁, h₂]
  let Q (z : Fin 2 → Plane) := ENNReal.ofReal
    (heatKernel (a - s) (z 0 - x) * heatKernel (b - a) (z 1 - z 0) *
      heatKernel (u - b) (y - z 1) / heatKernel (u - s) (y - x)) *
        ((∫⁻ X, F X ∂bridge s a x (z 0)) * (∫⁻ X, H X ∂bridge b u (z 1) y))
  have hk (r t : ℝ) (W : Path → ℝ≥0∞) (hW : Measurable W) :
      Measurable (fun z : Plane × Plane => ∫⁻ X, W X ∂bridge r t z.1 z.2) := by
    simpa only [Measurability.bridgeKernel_apply] using
      hW.lintegral_kernel (κ := bridgeKernel r t)
  have h₀ : Measurable (fun z : Fin 2 → Plane => z 0) := measurable_pi_apply 0
  have h₁' : Measurable (fun z : Fin 2 → Plane => z 1) := measurable_pi_apply 1
  have hF' := (hk s a F hF).comp ((measurable_const (a := x)).prodMk h₀)
  have hH' := (hk b u H hH).comp (h₁'.prodMk (measurable_const (a := y)))
  have hQ : Measurable Q := by
    refine Measurable.mul ?_ (hF'.mul hH')
    unfold heatKernel
    fun_prop
  change _ ≤ c * ∫⁻ z, Q z
  rw [← lintegral_const_mul c hQ]
  refine lintegral_mono fun z => ?_
  have h := hGbound (z 0) (z 1)
  unfold Q
  calc
    _ ≤ ENNReal.ofReal (heatKernel (a - s) (z 0 - x) * heatKernel (b - a) (z 1 - z 0) *
      heatKernel (u - b) (y - z 1) / heatKernel (u - s) (y - x)) *
      ((∫⁻ X, F X ∂bridge s a x (z 0)) * c * (∫⁻ X, H X ∂bridge b u (z 1) y)) := by gcongr
    _ = _ := by ac_rfl

private theorem middle_bridge_mixture {s a b u : ℝ} (hsa : s < a) (hab : a < b) (hbu : b < u)
    {ν : Measure (Plane × Plane)} [SFinite ν] {W F G H : Path → ℝ≥0∞}
    (hW : Measurable W) (hF : Measurable F) (hH : Measurable H) (hG : Measurable G)
    (hFc : ∀ X, F (Path.clamp s a X) = F X) (hHc : ∀ X, H (Path.clamp b u X) = H X)
    (hWH : ∀ᵐ z ∂ν, W =ᵐ[bridge s u z.1 z.2] fun X => F X * H X) {c : ℝ≥0∞}
    (hGbound : ∀ v w, (∫⁻ X, G X ∂bridge a b v w) ≤ c) :
    (∫⁻ X, W X * G (Path.clamp a b X) ∂ν.bind (bridgeKernel s u)) ≤
      c * ∫⁻ X, W X ∂ν.bind (bridgeKernel s u) := by
  have hmclamp : Measurable (Path.clamp a b) :=
    ContinuousMap.measurable_iff_eval.2 fun r =>
      ContinuousMap.measurable_eval (max a (min b r))
  have hg := hG.comp hmclamp
  have htest (F : Path → ℝ≥0∞) (hf : Measurable F) :
      (∫⁻ X, F X ∂ν.bind (bridgeKernel s u)) =
        ∫⁻ z, ∫⁻ X, F X ∂bridge s u z.1 z.2 ∂ν := by
    simp only [Measure.lintegral_bind (bridgeKernel s u).measurable.aemeasurable hf.aemeasurable,
      Measurability.bridgeKernel_apply]
  have hM : Measurable (fun z : Plane × Plane => ∫⁻ X, W X ∂bridge s u z.1 z.2) := by
    simpa only [Measurability.bridgeKernel_apply] using hW.lintegral_kernel (κ := bridgeKernel s u)
  have hWG : Measurable (fun X => W X * G (Path.clamp a b X)) := hW.mul hg
  rw [htest _ hWG, htest _ hW, ← lintegral_const_mul c hM]
  refine lintegral_mono_ae ?_
  filter_upwards [hWH] with z hz
  rw [lintegral_congr_ae (hz.mono fun X hX => congrArg (· * G (Path.clamp a b X)) hX),
    lintegral_congr_ae hz]
  have hc := middle_bridge_test hsa hab hbu z.1 z.2 hF hG hH hGbound
  simp_rw [hFc, hHc] at hc
  rw [lintegral_congr (fun X => show F X * H X * G (Path.clamp a b X) =
    F X * (G (Path.clamp a b X) * H X) by ac_rfl)]
  exact hc

/-- A nonnegative test of a noise-free middle segment can be bounded under
the normalized sampled law by the same uniform bound as under free bridges. -/
public theorem sampled_middle_test {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {l : ℝ≥0∞} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {s a b u : ℝ} (hsa : s < a) (hab : a < b) (hbu : b < u)
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (hIs : I ⊆ Icc s a) (hJs : J ⊆ Icc b u)
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hMass : ∀ᵐ ω ∂P, mass η d v ξ (I ∪ J) s u ν ω ≠ 0 ∧
      mass η d v ξ (I ∪ J) s u ν ω ≠ ⊤)
    {G : Path → ℝ≥0∞} (hG : Measurable G) {c : ℝ≥0∞}
    (hGbound : ∀ x y, (∫⁻ X, G X ∂bridge a b x y) ≤ c) :
    (∫⁻ z, G (Path.clamp a b z.2) ∂sampledLaw η d v P ξ (I ∪ J) s u ν) ≤ c := by
  let W (K : Set ℝ) (ω : Ω) (X : Path) := ENNReal.ofReal (weight η d v ξ K X ω)
  let m := mass η d v ξ (I ∪ J) s u ν
  let κ := bridgeKernel s u ∘ₖ ν
  have hsub : I ∪ J ⊆ Icc s u :=
    union_subset (hIs.trans (Icc_subset_Icc_right (hab.trans hbu).le))
      (hJs.trans (Icc_subset_Icc_left (hsa.trans hab).le))
  have hIb := (Metric.isBounded_Icc s a).subset hIs
  have hJb := (Metric.isBounded_Icc b u).subset hJs
  have hdj : Disjoint I J := disjoint_left.2 fun r hrI hrJ =>
    hab.not_ge ((hJs hrJ).1.trans (hIs hrI).2)
  have hadd := additivityAlongBridges η d v l hd hv hl Ω P ξ hξ I J hI hJ
    hIb.measure_lt_top hJb.measure_lt_top hdj s u (hsa.trans (hab.trans hbu)) ν inferInstance
  have hW {K : Set ℝ} (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) :
      Measurable (fun p : Ω × Path => W K p.1 p.2) :=
    ((Measurability.measurable_weight η hd hv hl hξ.measurable_uncurry hK hKb).comp
      measurable_swap).ennreal_ofReal
  have hclamp : Measurable (Path.clamp a b) :=
    ContinuousMap.measurable_iff_eval.2 fun r => ContinuousMap.measurable_eval (max a (min b r))
  have hg : Measurable (fun X => G (Path.clamp a b X)) := hG.comp hclamp
  have hh : Measurable (fun p : Ω × Path => G (Path.clamp a b p.2)) :=
    hg.comp measurable_snd
  have hm : Measurable m := by
    unfold m
    rw [mass_eq_pathMass]
    exact Measurability.measurable_pathMass η hd hv hl hξ.measurable_uncurry
      (hI.union hJ) s u ν (G := 1) measurable_one
  have hρ : Measurable (fun p : Ω × Path => (m p.1)⁻¹ * W (I ∪ J) p.1 p.2) :=
    (hm.inv.comp measurable_fst).mul (hW (hI.union hJ) (hIb.union hJb))
  unfold sampledLaw
  rw [inter_eq_left.mpr hsub, lintegral_withDensity_eq_lintegral_mul _ hρ hh,
    Measure.lintegral_compProd (hρ.mul hh)]
  calc
    _ ≤ ∫⁻ ω, c ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hadd, hMass] with ω hω hfin
      have hWω (w : Ω) {K : Set ℝ} (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) :
          Measurable (W K w) := by
        change Measurable ((fun p : Ω × Path => W K p.1 p.2) ∘ fun X : Path => (w, X))
        exact (hW hK hKb).comp measurable_prodMk_left
      have hw₁ := hWω ω hI hIb
      have hw₂ := hWω ω hJ hJb
      have hw := hWω ω (hI.union hJ) (hIb.union hJb)
      have hsplit (z : Plane × Plane) (hz : ∀ᵐ X ∂bridge s u z.1 z.2,
          ξ (pathProfile η d v l (I ∪ J) X) ω =
            ξ (pathProfile η d v l I X) ω + ξ (pathProfile η d v l J X) ω) :
          W (I ∪ J) ω =ᵐ[bridge s u z.1 z.2] fun X => W I ω X * W J ω X := by
        filter_upwards [hz] with X hX
        simp only [W, weight, hX, measure_union hdj hJ,
          ENNReal.toReal_add hIb.measure_lt_top.ne hJb.measure_lt_top.ne]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply congrArg ENNReal.ofReal
        apply congrArg Real.exp
        ring
      have hcI (X : Path) : W I ω (Path.clamp s a X) = W I ω X :=
        congrArg ENNReal.ofReal (Additivity.weight_clamp η hIs X ω)
      have hcJ (X : Path) : W J ω (Path.clamp b u X) = W J ω X :=
        congrArg ENNReal.ofReal (Additivity.weight_clamp η hJs X ω)
      have hi := middle_bridge_mixture hsa hab hbu (ν := ν ω) hw hw₁ hw₂ hG hcI hcJ
        (hω.mono hsplit) hGbound
      change (∫⁻ X, (m ω)⁻¹ * W (I ∪ J) ω X * G (Path.clamp a b X) ∂κ ω) ≤ c
      simp_rw [mul_assoc]
      have htest : Measurable (fun X => W (I ∪ J) ω X * G (Path.clamp a b X)) := hw.mul hg
      rw [lintegral_const_mul _ htest]
      have hi' : (∫⁻ X, W (I ∪ J) ω X * G (Path.clamp a b X) ∂κ ω) ≤
          c * ∫⁻ X, W (I ∪ J) ω X ∂κ ω := by simpa only [κ, Kernel.comp_apply] using hi
      refine (mul_le_mul_of_nonneg_left hi' zero_le).trans_eq ?_
      have hW' (w : Ω) : Measurable (fun X : Path => (1 : Path → ℝ≥0∞) X *
          ENNReal.ofReal (weight η d v ξ ((I ∪ J) ∩ Icc s u) X w)) := by
        simpa only [Pi.one_apply, one_mul, inter_eq_left.mpr hsub, W] using
          hWω w (hI.union hJ) (hIb.union hJb)
      have hem : (∫⁻ X, W (I ∪ J) ω X ∂κ ω) = m ω := by
        have hp := (Measurability.pathMass_eq_lintegral_comp η ξ (I ∪ J) s u ν hW' ω).symm
        simpa only [m, κ, W, mass_eq_pathMass, Pi.one_apply, one_mul, inter_eq_left.mpr hsub] using hp
      rw [hem, mul_left_comm, ENNReal.inv_mul_cancel hfin.1 hfin.2, mul_one]
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

end KPZ.LocalisationProof
