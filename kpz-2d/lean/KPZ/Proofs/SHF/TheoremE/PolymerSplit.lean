module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Proofs.SHF.TheoremE.Mean
public import KPZ.Proofs.SHF.Junction.MultiBochner
import KPZ.Proofs.SHF.Junction.MultiSplit
import KPZ.Proofs.SHF.KernelLimit.FunctionsForms
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Theorem E(a), Step 1: splitting the polymer of the mollified equation at its times, (e.N)

Source: `paper-shf/sections/07-polymer.tex:21-28`: "The polymer `𝐏^v_T` is the law
`𝐏^{[1,T-1]}_{0,T}[δ_0 ⊗ δ_0]` …, restricted to the times `[1,T-1]`. … Splitting the bridge at the
times `t_i` in (e.FK) shows that `N^0(1) = K^1_{0,T}(0,0)`,
`∫ ψ(X_{t_0},…,X_{t_m}) 𝐏^v_T(dX) = N^0(ψ)/N^0(1)`."

Main result, `lintegral_polymer_eq` (almost surely, for measurable `G ≥ 0` and times
`1 = t_0 < … < t_{m+1} = T - 1`):
`p_T(0) e^{𝔉_{0,T}(0,0)} ∫ G(X_{t_0}, …) d𝐏^v_T = ∫ p_1(x_0) p_1(x_{m+1}) ∏_j K^{I}_{t_j,t_{j+1}}(x_j,x_{j+1}) G(x) dx`
with the active set `I = [1, T-1]`. Proof: the bridge from `(0,0)` to `(T,0)` is split at the
times `1` and `T - 1` (`split_ends`, with `Foundations.bridgeSplit`; the weight of `I` only sees
the path on `I`), and the middle part is Corollary 3.5's path measure with the law of ends
`p_1(x) p_{T-2}(y-x) p_1(y) dx dy` (`multi_lintegral_eq`), whose total mass is `p_T(0)`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace KPZ.SHF.TheoremEProof

/-- Clamping twice: if `[u, w] ⊇ [a, b]` then clamping to `[a, b]` forgets the first clamp. -/
theorem clamp_clamp {a b u w : ℝ} (hua : u ≤ a) (hab : a ≤ b) (hbw : b ≤ w) (X : Path) :
    Path.clamp a b (Path.clamp u w X) = Path.clamp a b X := by
  refine ContinuousMap.ext fun s => ?_
  show X (max u (min w (max a (min b s)))) = X (max a (min b s))
  have h1 : a ≤ max a (min b s) := le_max_left _ _
  have h2 : max a (min b s) ≤ b := max_le hab (min_le_left _ _)
  rw [min_eq_right (h2.trans hbw), max_eq_right (hua.trans h1)]

/-- A copy of the private `split_cleared` of `KernelLimit/FunctionsForms.lean`. -/
theorem split_cleared' {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : Plane)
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

/-- **Splitting off the two free ends**: for a functional `F` of the path on `[1, T-1]`,
`p_T(y-x) E^{x,y}_{0,T}[F] = ∫∫ p_1(u-x) p_{T-2}(z-u) E^{u,z}_{1,T-1}[F] p_1(y-z) du dz`. -/
public theorem split_ends {T : ℝ} (hT : 2 < T) (x y : Plane) {F : Path → ℝ≥0∞}
    (hF : Measurable F) (hFc : ∀ X, F (Path.clamp 1 (T - 1) X) = F X) :
    ENNReal.ofReal (heatKernel T (y - x)) * ∫⁻ X, F X ∂bridge 0 T x y =
      ∫⁻ u, ∫⁻ z, ENNReal.ofReal (heatKernel 1 (u - x)) *
        (ENNReal.ofReal (heatKernel (T - 2) (z - u)) * ∫⁻ X, F X ∂bridge 1 (T - 1) u z) *
          ENNReal.ofReal (heatKernel 1 (y - z)) := by
  have hc1 : ∀ X, F (Path.clamp 1 T X) = F X := fun X => by
    rw [← hFc, clamp_clamp le_rfl (by linarith) (by linarith), hFc]
  have hc2 : ∀ X, F (Path.clamp 1 (T - 1) X) = F X := hFc
  have h₁ := split_cleared' (s := 0) (r := 1) (t := T) one_pos (by linarith) x y
    (measurable_const (a := (1 : ℝ≥0∞))) hF
  simp only [hc1, one_mul, lintegral_one, measure_univ, sub_zero] at h₁
  rw [h₁]
  refine lintegral_congr fun u => ?_
  have h₂ := split_cleared' (s := 1) (r := T - 1) (t := T) (by linarith) (by linarith) u y hF
    (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [hc2, mul_one, lintegral_one, measure_univ] at h₂
  have e1 : T - 1 - 1 = T - 2 := by ring
  have e2 : T - (T - 1) = 1 := by ring
  rw [e1, e2] at h₂
  calc ENNReal.ofReal (heatKernel 1 (u - x)) * ENNReal.ofReal (heatKernel (T - 1) (y - u)) *
        ∫⁻ X, F X ∂bridge 1 T u y
      = ENNReal.ofReal (heatKernel 1 (u - x)) * (ENNReal.ofReal (heatKernel (T - 1) (y - u)) *
        ∫⁻ X, F X ∂bridge 1 T u y) := by ring
    _ = _ := by
      rw [h₂, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z => ?_
      ring

/-- The density `p_1`, in `[0, ∞]`. -/
@[expose] public noncomputable def heatOne (x : Plane) : ℝ≥0∞ := ENNReal.ofReal (heatKernel 1 x)

public theorem measurable_heatOne : Measurable heatOne := by
  unfold heatOne heatKernel
  fun_prop

theorem heat_neg (b : ℝ) (x : Plane) : heatKernel b (-x) = heatKernel b x := by
  simp only [heatKernel, norm_neg]

/-- The law of ends `p_1(x) p_{T-2}(y-x) p_1(y)` has the total mass `p_T(0)`. -/
public theorem multiEnds_heatOne_univ {T : ℝ} (hT : 2 < T) :
    multiEnds heatOne heatOne (T - 2) univ = ENNReal.ofReal (heatKernel T 0) := by
  rw [multiEnds, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := lintegral_heatKernel_three (a := 1) (c := 1) (T := T - 2) one_pos one_pos
    (by linarith) 0 0
  have e : 1 + (T - 2) + 1 = T := by ring
  rw [e, sub_self] at h
  rw [← h]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (Foundations.HeightHeat.kernel_pos one_pos _).le]
  simp only [heatOne, sub_zero, zero_sub, heat_neg]

public theorem mem_Icc_of_times {T : ℝ} {m : ℕ} {t : Fin (m + 2) → ℝ} (hmono : StrictMono t)
    (ht0 : t 0 = 1) (htl : t (Fin.last (m + 1)) = T - 1) (i : Fin (m + 2)) :
    t i ∈ Icc 1 (T - 1) :=
  ⟨ht0 ▸ hmono.monotone (Fin.zero_le i), htl ▸ hmono.monotone (Fin.le_last i)⟩

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- **The path measure of the polymer, split at `1` and `T - 1`** (at every sample point): for
a measurable `G ≥ 0` of the positions at times in `[1, T-1]`,
`p_T(0) 𝐌^I_{0,T}[δ_0 ⊗ δ_0](G) = β 𝐌^I_{1,T-1}[β⁻¹ p_1 ⊗ p_{T-2} ⊗ p_1](G)` with `β = p_T(0)`. -/
public theorem lintegral_pathMeasure_split (hd : 0 < d) (hv : 0 ≤ v)
    (hm : Measurable (Function.uncurry ξ)) {T : ℝ} (hT : 2 < T) {m : ℕ}
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) (ht0 : t 0 = 1)
    (htl : t (Fin.last (m + 1)) = T - 1) {G : (Fin (m + 2) → Plane) → ℝ≥0∞}
    (hG : Measurable G) (ω : Ω) :
    ENNReal.ofReal (heatKernel T 0) * ∫⁻ X, G (fun i => X (t i))
        ∂pathMeasure η d v ξ (Icc 1 (T - 1)) 0 T (Kernel.const Ω (Measure.dirac (0, 0))) ω =
      multiEnds heatOne heatOne (T - 2) univ *
        ∫⁻ X, G (fun i => X (t i)) ∂pathMeasure η d v ξ (Icc 1 (T - 1)) 1 (T - 1)
          (Kernel.const Ω ((multiEnds heatOne heatOne (T - 2) univ)⁻¹ •
            multiEnds heatOne heatOne (T - 2))) ω := by
  set I : Set ℝ := Icc 1 (T - 1) with hIdef
  have hI : MeasurableSet I := measurableSet_Icc
  have hl : (0 : ℝ≥0∞) < ⊤ := ENNReal.zero_lt_top
  set β := multiEnds heatOne heatOne (T - 2) univ with hβdef
  have hβ : β = ENNReal.ofReal (heatKernel T 0) := multiEnds_heatOne_univ hT
  have hβ0 : β ≠ 0 := by
    rw [hβ]
    exact (ENNReal.ofReal_pos.2 (Foundations.HeightHeat.kernel_pos (by linarith) _)).ne'
  have hβt : β ≠ ⊤ := by rw [hβ]; exact ENNReal.ofReal_ne_top
  have hGτ : Measurable fun X : Path => G (fun i => X (t i)) :=
    hG.comp (multi_measurable_eval t)
  have hW : Measurable fun X : Path => ENNReal.ofReal (weight η d v ξ I X ω) :=
    ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight_path η hd hv hl
      hm hI (Metric.isBounded_Icc 1 (T - 1)) ω)
  set F : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ I X ω) * G (fun i => X (t i))
    with hFdef
  have hF : Measurable F := hW.mul hGτ
  have hFc : ∀ X, F (Path.clamp 1 (T - 1) X) = F X := by
    intro X
    simp only [hFdef]
    rw [Foundations.Additivity.weight_clamp η (subset_refl I) X ω]
    congr 2
    funext i
    have hi := mem_Icc_of_times hmono ht0 htl i
    show X (max 1 (min (T - 1) (t i))) = X (t i)
    rw [min_eq_right hi.2, max_eq_right hi.1]
  have hI0 : I ∩ Icc 0 T = I := inter_eq_left.mpr (Icc_subset_Icc (by linarith) (by linarith))
  have hI1 : I ∩ Icc 1 (T - 1) = I := inter_self I
  -- The left side.
  rw [multi_lintegral_pathMeasure η hd hv hl hm hI 0 T _ hGτ ω, lintegral_dirac, hI0]
  have hsplit := split_ends hT (0 : Plane) (0 : Plane) hF hFc
  simp only [sub_zero, zero_sub, heat_neg] at hsplit
  rw [hsplit]
  -- The right side.
  have hdens : Measurable fun z : Plane × Plane =>
      heatOne z.1 * heatOne z.2 * ENNReal.ofReal (heatKernel (T - 2) (z.2 - z.1)) := by
    refine (measurable_heatOne.comp measurable_fst).mul (measurable_heatOne.comp measurable_snd)
      |>.mul ?_
    refine ENNReal.measurable_ofReal.comp ?_
    unfold heatKernel
    fun_prop
  have hinner : Measurable fun z : Plane × Plane => ∫⁻ X, F X ∂bridge 1 (T - 1) z.1 z.2 := by
    have hw := Foundations.Measurability.measurable_weight η hd hv hl hm hI
      (Metric.isBounded_Icc 1 (T - 1))
    have h := Foundations.Measurability.measurable_lintegral_bridge (Ω := Ω) 1 (T - 1)
      (f := fun p => ENNReal.ofReal (weight η d v ξ I p.2 p.1.2) * G (fun i => p.2 (t i)))
      ((ENNReal.measurable_ofReal.comp (hw.comp (measurable_snd.prodMk
        (measurable_snd.comp measurable_fst)))).mul (hGτ.comp measurable_snd))
    exact (h.comp (measurable_id.prodMk measurable_const) : _)
  rw [multi_lintegral_pathMeasure η hd hv hl hm hI 1 (T - 1) _ hGτ ω, lintegral_smul_measure,
    hI1, multiEnds, lintegral_withDensity_eq_lintegral_mul _ hdens hinner, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel hβ0 hβt, one_mul, Measure.volume_eq_prod,
    lintegral_prod _ (hdens.mul hinner).aemeasurable]
  refine lintegral_congr fun u => lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, heatOne]
  ring

/-- `toProb` of a probability measure is itself (a copy of the private lemma of `Mean.lean`). -/
theorem toProb_coe' {X : Type*} [MeasurableSpace X] {x₀ : X} {μ : Measure X}
    (h : IsProbabilityMeasure μ) : (toProb x₀ μ : Measure X) = μ := by
  simp only [toProb, h, ↓reduceDIte]
  rfl

omit [IsProbabilityMeasure P] in
/-- Almost surely the mass of the polymer is positive and finite, and the polymer is the restricted
path law (the argument of `mollifiedPolymer_apply_ae`). -/
public theorem mollifiedPolymer_coe_ae [IsProbabilityMeasure P] (hv : 0 < v)
    (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) :
    ∀ᵐ ω ∂P, twoEndedMass η (refCutoff v) v ξ 0 T 0 0 ω ≠ ⊤ ∧
      twoEndedMass η (refCutoff v) v ξ 0 T 0 0 ω ≠ 0 ∧
      (mollifiedPolymer η v ξ T ω : Measure _) =
        (pathLaw η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
          (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map (restrictPath T) := by
  have hd : 0 < refCutoff v := Real.exp_pos _
  have hconv := (Foundations.twoEndedConvex η (refCutoff v) v ⊤ hd hv.le le_top Ω P ξ hξ 0 T
    (by linarith)).1
  filter_upwards [hconv] with ω hω
  have hfin : mass η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω ≠ ⊤ := by
    have := hω 0 0
    simp only [twoEndedMass, zero_add] at this
    rw [this]
    exact ENNReal.ofReal_ne_top
  have hpos : mass η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω ≠ 0 :=
    ((Foundations.massMeanOne η (refCutoff v) v ⊤ hd hv.le le_top Ω P ξ hξ (Icc 1 (T - 1))
      measurableSet_Icc 0 T (by linarith) (Measure.dirac (0, 0)) inferInstance).1 ω).ne'
  have hprob : IsProbabilityMeasure (pathLaw η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω) := by
    constructor
    rw [pathLaw, Measure.smul_apply, multi_pathMeasure_univ η hd hv.le ENNReal.zero_lt_top
      hξ.measurable_uncurry measurableSet_Icc, smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]
  have hmap : IsProbabilityMeasure ((pathLaw η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map
        (fun X : Path => X.restrict (Icc 1 (T - 1)))) :=
    inferInstance
  refine ⟨by simpa only [twoEndedMass, zero_add] using hfin,
    by simpa only [twoEndedMass, zero_add] using hpos, ?_⟩
  rw [mollifiedPolymer, toProb_coe' hmap]
  rfl

omit [IsProbabilityMeasure P] in
/-- **(e.N), almost surely**: for a measurable `G ≥ 0` and times `1 = t_0 < … < t_{m+1} = T-1`,
`p_T(0) e^{𝔉_{0,T}(0,0)} ∫ G(X_{t_0}, …) d𝐏^v_T = ∫ p_1(x_0) p_1(x_{m+1}) ∏_j K^I_{t_j,t_{j+1}} G dx`. -/
public theorem lintegral_polymer_eq [IsProbabilityMeasure P] (hv : 0 < v)
    (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 < T) (h : (1 : ℝ) ≤ T - 1) {m : ℕ}
    {t : Fin (m + 2) → ℝ} (hmono : StrictMono t) (ht0 : t 0 = 1)
    (htl : t (Fin.last (m + 1)) = T - 1) {G : (Fin (m + 2) → Plane) → ℝ≥0∞}
    (hG : Measurable G) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (heatKernel T 0) * twoEndedMass η (refCutoff v) v ξ 0 T 0 0 ω *
        ∫⁻ X, G (fun i => evalPath h X (t i)) ∂(mollifiedPolymer η v ξ T ω : Measure _) =
      ∫⁻ x : Fin (m + 2) → Plane, heatOne (x 0) * heatOne (x (Fin.last (m + 1))) *
        ((∏ j : Fin (m + 1), transitionKernel η (refCutoff v) v ξ (Icc 1 (T - 1))
          (t j.castSucc) (t j.succ) (x j.castSucc) (x j.succ) ω) * G x) := by
  have hd : 0 < refCutoff v := Real.exp_pos _
  have he : t (Fin.last (m + 1)) - t 0 = T - 2 := by rw [ht0, htl]; ring
  have hβ := multiEnds_heatOne_univ hT
  have hβ0 : multiEnds heatOne heatOne (t (Fin.last (m + 1)) - t 0) univ ≠ 0 := by
    rw [he, hβ]
    exact (ENNReal.ofReal_pos.2 (Foundations.HeightHeat.kernel_pos (by linarith) _)).ne'
  have hβt : multiEnds heatOne heatOne (t (Fin.last (m + 1)) - t 0) univ ≠ ⊤ := by
    rw [he, hβ]; exact ENNReal.ofReal_ne_top
  filter_upwards [multi_lintegral_eq η hξ hd hv.le ENNReal.zero_lt_top measurableSet_Icc t hmono
    measurable_heatOne measurable_heatOne hβ0 hβt hG,
    mollifiedPolymer_coe_ae η hv hξ (T := T) (by linarith)] with ω h1 ⟨hfin, hpos, hcoe⟩
  rw [he, ht0, htl] at h1
  rw [h1]
  simp only [hcoe]
  have hGm : Measurable fun X : PathOn 1 (T - 1) => G (fun i => evalPath h X (t i)) :=
    hG.comp (continuous_pi fun i => continuous_eval_const _).measurable
  rw [lintegral_map hGm (continuous_restrictPath T).measurable]
  have hev : ∀ X : Path, (fun i => evalPath h (restrictPath T X) (t i)) = fun i => X (t i) := by
    intro X
    funext i
    simp only [evalPath, restrictPath_apply, Set.projIcc_of_mem h
      (mem_Icc_of_times hmono ht0 htl i)]
  simp_rw [hev]
  rw [pathLaw, lintegral_smul_measure, smul_eq_mul, ← lintegral_pathMeasure_split η hd hv.le
    hξ.measurable_uncurry hT hmono ht0 htl hG ω]
  have hm : twoEndedMass η (refCutoff v) v ξ 0 T 0 0 ω = mass η (refCutoff v) v ξ (Icc 1 (T - 1))
      0 T (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω := by
    simp only [twoEndedMass, zero_add]
  rw [← hm, mul_assoc, ← mul_assoc (twoEndedMass _ _ _ _ _ _ _ _ ω), ENNReal.mul_inv_cancel hpos
    hfin, one_mul]

end KPZ.SHF.TheoremEProof
