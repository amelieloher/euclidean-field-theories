module

public import KPZ.Statements.SHF.StrongLimits
public import KPZ.Statements.Sec11.Kernels
public import KPZ.Proofs.SHF.StrongLimits.Torus
import KPZ.Proofs.SHF.StrongLimits.Flow
import KPZ.Proofs.SHF.StrongLimits.Coupling
public import KPZ.Proofs.SHF.StrongLimits.ModulusTools
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.SHF.KernelLimit.FunctionsSlice
import KPZ.Proofs.Closed.ScaledKernelEstimatesHolds
import KPZ.Proofs.Closed.SizeGrows
import KPZ.Proofs.Closed.GrowthUpperBound
import KPZ.Proofs.Common.Growth
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Lemma 7.4 of the SHF paper: the modulus of continuity of `𝓛^{*,T}`

Source: `paper-shf/sections/07-polymer.tex:149-158` (Lemma 7.4 `l.modulus` and its proof): "The
supremum is a continuous function of the pair of functions, and the norm in `L^p` of a continuous
function is lower semicontinuous for the convergence in law. If the claim fails, there are
`λ > 0` and `T_k → ∞` with `‖Ω^{*,T_k}‖_p ≥ C q² τ^{δ/4} + λ`. For each `k`, Lemma 7.3(ii) gives
`v_k ≤ 1` for which the same supremum for `𝓛^{v_k,T_k}` has a norm of at least
`C q² τ^{δ/4} + 2λ/3`, and then Lemma 7.3(i) gives `L_k ≥ k 𝔯_{v_k}(T_k)` for which the supremum
for `𝓛^{v_k,T_k,L_k}` has a norm of at least `C q² τ^{δ/4} + λ/3`. The sequence `(v_k,T_k,L_k)`
is one of those of [ALstrong, Section 8.1], and this supremum is the modulus of [ALstrong, Lemma
8.2(iii)], whose constant does not depend on the sequence. This is a contradiction."

Lean form. The constant is `C(p, n) = 4 C'(p, 1/n)` with `C'` that of Lemma 11.2(iii) of the original paper
(`scaled_kernel_estimates_holds`, the modulus at radius `M = q + 1 ≤ 2q`), for the uniform growth
bounds with exponent `δ = min(δ₀, 1/8)` (`δ₀` from `uniformGrowthBounds_of_statements`). The torus
noises of side `L` are read from the plane noise (`torusNoiseOf`), so Lemma 7.3(i) applies on the
space of the plane noise. The bound `M` of the statement is the supremum itself (`modR`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.StrongLimitsProof

/-- Uniform growth bounds persist for a smaller exponent. -/
public theorem hasUniformGrowthBounds_mono {η : Mollifier} {Cw δ δ' cs G : ℝ}
    (h : HasUniformGrowthBounds η Cw δ cs G) (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    HasUniformGrowthBounds η Cw δ' cs G := by
  obtain ⟨_, hδc, hc, hG1, hb⟩ := h
  refine ⟨hδ', hle.trans hδc, hc, hG1, fun Ω _ P _ ξ hξ d v hw S T hS hST => ?_⟩
  obtain ⟨h1, h2⟩ := hb Ω P ξ hξ d v hw S T hS hST
  refine ⟨le_trans ?_ h1, h2⟩
  have hS0 : 0 < S := by linarith
  have hTS : 1 ≤ T / S := (one_le_div hS0).2 hST
  have hG0 : 0 ≤ G⁻¹ := inv_nonneg.2 (by linarith)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hTS hle) hG0

/-- The version of the rescaled kernel is the prelimit `𝓛^T` of the original paper (Section 3.2). -/
public theorem heightFun_eq_landscape (η : Mollifier) (d v : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) {l : ℝ≥0∞} (ζ : NoiseSpace l → Ω → ℝ) (T : ℝ)
    (st : OrderedTimes) (ω : Ω) (x y : Plane) :
    heightFun η d v P ξ ζ T st ω (x, y) =
      (freeHeight η d v ζ (T * st.1.1) (T * st.1.2) (growthRadius η d v P ξ T • x)
          (growthRadius η d v P ξ T • y) ω -
        velocity η d v P ξ * (T * (st.1.2 - st.1.1))) / twoEndedGrowthSize η d v P ξ T := by
  unfold heightFun freeHeight growthRadius
  rw [show T * st.1.2 - T * st.1.1 = T * (st.1.2 - st.1.1) by ring]
  ring_nf

/-- The modulus of the torus rescaled kernels is at most the modulus `kernelModulus` of
Lemma 11.2 (radius `q + 1`), almost surely. -/
public theorem ofReal_modR_le_kernelModulus (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} {l : ℝ≥0∞} (hdl : ENNReal.ofReal d ≤ l)
    {ζ : NoiseSpace l → Ω → ℝ} (hζ : IsWhiteNoise l ζ P) {T q τ : ℝ} {st st' : OrderedTimes}
    (h1 : 2 < T * (st.1.2 - st.1.1)) (h2 : 2 < T * (st'.1.2 - st'.1.1)) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (modR q τ (mollifiedLandscape η d v P ξ ζ T st ω,
        mollifiedLandscape η d v P ξ ζ T st' ω)) ≤
      kernelModulus (q + 1) τ
        (fun x y => (freeHeight η d v ζ (T * st.1.1) (T * st.1.2) (growthRadius η d v P ξ T • x)
          (growthRadius η d v P ξ T • y) ω -
            velocity η d v P ξ * (T * (st.1.2 - st.1.1))) / twoEndedGrowthSize η d v P ξ T)
        (fun x y => (freeHeight η d v ζ (T * st'.1.1) (T * st'.1.2)
          (growthRadius η d v P ξ T • x) (growthRadius η d v P ξ T • y) ω -
            velocity η d v P ξ * (T * (st'.1.2 - st'.1.1))) / twoEndedGrowthSize η d v P ξ T) := by
  filter_upwards [mollifiedLandscape_ae_eq (η := η) (P := P) (ξ := ξ) hd hv hdl hζ T st,
    mollifiedLandscape_ae_eq (η := η) (P := P) (ξ := ξ) hd hv hdl hζ T st'] with ω hω hω'
  set K := kernelModulus (q + 1) τ _ _
  by_cases hK : K = ⊤
  · rw [hK]
    exact le_top
  rw [← ENNReal.ofReal_toReal hK]
  refine ENNReal.ofReal_le_ofReal (modR_le ENNReal.toReal_nonneg _ _ ?_)
  intro x y x' y' hx hy hx' hy' hτ
  rw [hω, hω']
  simp only [heightLandscape, ite_eq_left h1, ite_eq_left h2]
  rw [sliceOf_apply (continuous_heightFun hd hv hdl hζ h1 ω),
    sliceOf_apply (continuous_heightFun hd hv hdl hζ h2 ω), heightFun_eq_landscape,
    heightFun_eq_landscape]
  rw [← ENNReal.ofReal_le_iff_le_toReal hK]
  have hlt : ‖x‖ < q + 1 ∧ ‖y‖ < q + 1 ∧ ‖x'‖ < q + 1 ∧ ‖y'‖ < q + 1 ∧
      ‖x - x'‖ + ‖y - y'‖ ≤ τ := ⟨by linarith, by linarith, by linarith, by linarith, hτ⟩
  exact le_iSup_of_le x (le_iSup_of_le y (le_iSup_of_le x' (le_iSup_of_le y'
    (le_iSup_of_le hlt le_rfl))))

end KPZ.SHF.StrongLimitsProof

namespace KPZ.SHF

open StrongLimitsProof

/-- **Lemma 7.4 (Modulus of continuity)** (`l.modulus`, `paper-shf/sections/07-polymer.tex:149`). -/
public theorem modulus : Modulus.Stmt := by
  intro η
  obtain ⟨δ₀, cs, G, hG⟩ := uniformGrowthBounds_of_statements sizeGrows growthUpperBound η 1 le_rfl
  set δ := min δ₀ (1 / 8) with hδdef
  have hδ : 0 < δ := lt_min hG.1 (by norm_num)
  have hδ4 : δ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hG' : HasUniformGrowthBounds η 1 δ cs G :=
    hasUniformGrowthBounds_mono hG hδ (min_le_left _ _)
  have hske : ∀ (p : ℝ) (n : ℕ), 1 ≤ p → 1 ≤ n → _ := fun p n hp hn =>
    scaled_kernel_estimates_holds η 1 δ cs G le_rfl hG' p (1 / (n : ℝ)) hp
      (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          positivity)
      (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          rw [div_le_one (by linarith)]
          exact this)
  let Cs : ℝ → ℕ → ℝ := fun p n =>
    open Classical in if h : 1 ≤ p ∧ 1 ≤ n then Classical.choose (hske p n h.1 h.2) else 1
  refine ⟨δ, hδ, hδ4, fun p n => 4 * Cs p n, fun p n => ?_, ?_⟩
  · simp only [Cs]
    split_ifs with h
    · exact mul_pos four_pos (Classical.choose_spec (hske p n h.1 h.2)).1
    · norm_num
  intro Ω _ P _ Z₀ hZ n q p τ hn hq hp hτ hτn st st' hst1 hst2 hss' ε hε
  have hCsdef : Cs p n = Classical.choose (hske p n hp hn) := by
    simp [Cs, hp, hn]
  obtain ⟨hCpos, hest⟩ := Classical.choose_spec (hske p n hp hn)
  rw [← hCsdef] at hCpos hest
  set C := Cs p n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set B := 4 * C * q ^ 2 * τ ^ (δ / 4) with hBdef
  have hB : 0 ≤ B := by positivity
  -- the modulus of `𝓛^{*,T}`
  let modStar : ℝ → Ω → ℝ := fun T ω =>
    modR q τ (flowLandscape P Z₀ T st ω, flowLandscape P Z₀ T st' ω)
  suffices hsuff : ∀ᶠ T in atTop,
      eLpNorm (modStar T) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (4 * C * q ^ 2 * τ ^ (δ / 4) + ε) by
    filter_upwards [hsuff] with T hT
    refine ⟨modStar T, Filter.Eventually.of_forall fun ω x y x' y' hx hy hx' hy' hxy => ?_, hT⟩
    exact abs_sub_le_modR _ _ hx hy hx' hy' hxy
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨Tk, hTk, hfail⟩ := exists_seq_forall_of_frequently
    (hcon.and_eventually (eventually_gt_atTop 0))
  have hfail' : ∀ k, ENNReal.ofReal (B + ε) < eLpNorm (modStar (Tk k)) (ENNReal.ofReal p) P :=
    fun k => not_le.1 (hfail k).1
  have hTpos : ∀ k, 0 < Tk k := fun k => (hfail k).2
  obtain ⟨v, N, hv, hv0, hZr, hconv⟩ := Transfer.exists_refSeqLimit hZ
  -- the list of the two pairs of times
  let lst : Fin 2 → OrderedTimes := ![st, st']
  let g : (Fin 2 → KernelSlice) → ℝ := fun f => modR q τ (f 0, f 1)
  have hg : Continuous g :=
    (continuous_modR q τ).comp ((continuous_apply 0).prodMk (continuous_apply 1))
  -- Step 1: Lemma 7.3(ii)
  have step1 : ∀ k, ∃ j, v j ≤ 1 ∧ ENNReal.ofReal (B + 2 * ε / 3) <
      eLpNorm (fun ω => modR q τ
        (mollifiedLandscape η (refCutoff (v j)) (v j) (N.P j) (N.ξ j) (N.ξ j) (Tk k) st ω,
         mollifiedLandscape η (refCutoff (v j)) (v j) (N.P j) (N.ξ j) (N.ξ j) (Tk k) st' ω))
        (ENNReal.ofReal p) (N.P j) := by
    intro k
    have h := (twoApprox_partFlow η v hv hv0 N Ω P Z₀ hZ hconv (Tk k) (hTpos k) 2
      lst).continuous_comp hg
    have hb : ENNReal.ofReal (B + 2 * ε / 3) < eLpNorm (modStar (Tk k)) (ENNReal.ofReal p) P :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) (hfail' k)
    have hev := eventually_lt_eLpNorm h hp hb
    obtain ⟨j, hj1, hj2⟩ := (hev.and (hv0.eventually (ge_mem_nhds one_pos))).exists
    exact ⟨j, hj2, hj1⟩
  choose j hj1 hj using step1
  -- Step 2: Lemma 7.3(i)
  have step2 : ∀ k : ℕ, ∃ L : ℝ, 8 ≤ L ∧
      (k : ℝ) * growthRadius η (refCutoff (v (j k))) (v (j k)) (N.P (j k)) (N.ξ (j k)) (Tk k) ≤ L ∧
      AEStronglyMeasurable (fun ω => modR q τ
        (mollifiedLandscape η (refCutoff (v (j k))) (v (j k)) (N.P (j k)) (N.ξ (j k))
          (torusNoiseOf (ENNReal.ofReal L) (N.ξ (j k))) (Tk k) st ω,
         mollifiedLandscape η (refCutoff (v (j k))) (v (j k)) (N.P (j k)) (N.ξ (j k))
          (torusNoiseOf (ENNReal.ofReal L) (N.ξ (j k))) (Tk k) st' ω)) (N.P (j k)) ∧
      ENNReal.ofReal (B + ε / 3) <
      eLpNorm (fun ω => modR q τ
        (mollifiedLandscape η (refCutoff (v (j k))) (v (j k)) (N.P (j k)) (N.ξ (j k))
          (torusNoiseOf (ENNReal.ofReal L) (N.ξ (j k))) (Tk k) st ω,
         mollifiedLandscape η (refCutoff (v (j k))) (v (j k)) (N.P (j k)) (N.ξ (j k))
          (torusNoiseOf (ENNReal.ofReal L) (N.ξ (j k))) (Tk k) st' ω))
        (ENNReal.ofReal p) (N.P (j k)) := by
    intro k
    set w := v (j k)
    have hd : 0 < refCutoff w := Strong.starCutoff_pos w
    have hd1 : refCutoff w ≤ 1 := Strong.starCutoff_le_one (hv (j k))
    let Ls : ℕ → ℝ := fun m => (m : ℝ) + 8
    have hLs : Tendsto Ls atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hL8 : ∀ m, 8 ≤ Ls m := fun m => by simp only [Ls]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hcpl : ∀ m (s t : ℝ), s < t → ∀ I : Set ℝ, IsActiveSet I → ∀ x y : Plane,
        restrictedMass η (refCutoff w) w (torusNoiseOf (ENNReal.ofReal (Ls m)) (N.ξ (j k))) I s t
            (Kernel.const (N.Ω (j k)) (Measure.dirac (x, y))) (Metric.closedBall 0 (Ls m / 4))
          =ᵐ[N.P (j k)] restrictedMass η (refCutoff w) w (N.ξ (j k)) I s t
            (Kernel.const (N.Ω (j k)) (Measure.dirac (x, y))) (Metric.closedBall 0 (Ls m / 4)) := by
      intro m s t _ I hI x y
      refine Filter.Eventually.of_forall fun ω => ?_
      have h := restrictedMass_torusNoiseOf (l := ENNReal.ofReal (Ls m)) (N.ξ (j k))
        (ENNReal.ofReal_pos.2 (by linarith [hL8 m]))
        ENNReal.ofReal_lt_top η hd (hv (j k)).le
        (ENNReal.ofReal_le_ofReal (by linarith [hL8 m, hd1])) s t hI x y ω
      rwa [ENNReal.toReal_ofReal (by linarith [hL8 m])] at h
    have h := twoApprox_partTorus η w (Tk k) (hv (j k)) (hj1 k) (hTpos k) (N.Ω (j k)) (N.P (j k))
      (N.ξ (j k)) (N.white (j k)) Ls hLs hL8
      (fun m => torusNoiseOf (ENNReal.ofReal (Ls m)) (N.ξ (j k)))
      (fun m => isRegularWhiteNoise_torusNoiseOf (N.white (j k)) _) hcpl 2 lst
    have h' := h.continuous_comp (hg.comp continuous_fst)
    have hb : ENNReal.ofReal (B + ε / 3) < eLpNorm (fun ω => modR q τ
        (mollifiedLandscape η (refCutoff w) w (N.P (j k)) (N.ξ (j k)) (N.ξ (j k)) (Tk k) st ω,
         mollifiedLandscape η (refCutoff w) w (N.P (j k)) (N.ξ (j k)) (N.ξ (j k)) (Tk k) st' ω))
        (ENNReal.ofReal p) (N.P (j k)) :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) (hj k)
    have hev := eventually_lt_eLpNorm h' hp hb
    obtain ⟨m, hm1, hm2⟩ := (hev.and (hLs.eventually_ge_atTop
      ((k : ℝ) * growthRadius η (refCutoff w) w (N.P (j k)) (N.ξ (j k)) (Tk k)))).exists
    refine ⟨Ls m, hL8 m, hm2, ?_, hm1⟩
    exact (h'.forall_aemeasurable m).aestronglyMeasurable
  choose L hL8 hLr hLm hL using step2
  -- the sequence of the original paper, Section 3.2
  let S : ℕ → KernelScale 1 := fun k =>
    { Ωp := N.Ω (j k), mp := N.m (j k), Pp := N.P (j k), probPp := N.prob (j k), ξp := N.ξ (j k),
      whiteP := N.white (j k), side := ENNReal.ofReal (L k),
      side_ge := by
        rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
        exact ENNReal.ofReal_le_ofReal (hL8 k)
      side_lt := ENNReal.ofReal_lt_top, Ω := N.Ω (j k), m := N.m (j k), P := N.P (j k),
      probP := N.prob (j k), ξ := torusNoiseOf (ENNReal.ofReal (L k)) (N.ξ (j k)),
      white := isRegularWhiteNoise_torusNoiseOf (N.white (j k)) _,
      d := refCutoff (v (j k)), v := v (j k),
      window := Strong.starCutoff_twoSidedWindow (hv (j k)) (hj1 k), T := Tk k }
  have hA (k : ℕ) : 1 ≤ twoEndedGrowthSize η (refCutoff (v (j k))) (v (j k)) (N.P (j k))
      (N.ξ (j k)) (Tk k) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hrad (k : ℕ) : 0 < (S k).radius η := by
    change 0 < Real.sqrt (Tk k * twoEndedGrowthSize η (refCutoff (v (j k))) (v (j k))
      (N.P (j k)) (N.ξ (j k)) (Tk k))
    exact Real.sqrt_pos.2 (mul_pos (hTpos k) (lt_of_lt_of_le one_pos (hA k)))
  have hS : IsJointScaling η S := by
    refine ⟨hTk, tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))⟩
    change (k : ℝ) ≤ (ENNReal.ofReal (L k)).toReal / (S k).radius η
    rw [ENNReal.toReal_ofReal (by linarith [hL8 k]), le_div_iff₀ (hrad k)]
    exact hLr k
  -- Lemma 11.2(iii) of the original paper
  have hts1 : (1 : ℝ) / n ≤ st.1.2 - st.1.1 := hst1
  have hts2 : st.1.2 - st.1.1 ≤ 1 / (1 / (n : ℝ)) := by rw [one_div_one_div]; exact hst2
  have hτ2 : τ ≤ 1 / (n : ℝ) / 2 := by
    have h12 : 1 / (n : ℝ) / 2 = 1 / (2 * n) := by ring
    rw [h12]
    exact hτn
  obtain ⟨-, hlim⟩ := (hest S hS).2.2 (q + 1) st.1.1 st.1.2 st'.1.1 st'.1.2 τ (by linarith)
    hts1 hts2 hss' hτ2
  -- the lower bound along the sequence
  have hgap : 0 < st'.1.2 - st'.1.1 := by
    have h1 := neg_abs_le (st.1.1 - st'.1.1)
    have h2 := le_abs_self (st.1.2 - st'.1.2)
    have h3 : 1 / (n : ℝ) / 2 + 1 / (n : ℝ) / 2 = 1 / n := by ring
    have h4 : 0 < 1 / (n : ℝ) / 2 := by positivity
    linarith
  have hevT : ∀ᶠ k in atTop, 2 < Tk k * (st.1.2 - st.1.1) ∧ 2 < Tk k * (st'.1.2 - st'.1.1) := by
    have hgap1 : 0 < st.1.2 - st.1.1 := lt_of_lt_of_le (by positivity) hst1
    filter_upwards [hTk.eventually_gt_atTop (3 / (st.1.2 - st.1.1)),
      hTk.eventually_gt_atTop (3 / (st'.1.2 - st'.1.1))] with k hk1 hk2
    constructor
    · rw [div_lt_iff₀ hgap1] at hk1; linarith
    · rw [div_lt_iff₀ hgap] at hk2; linarith
  have hlow : ∀ᶠ k in atTop, ENNReal.ofReal (B + ε / 3) ≤ eLpNorm (fun ω => kernelModulus
      (q + 1) τ (fun x y => (S k).landscape η st.1.1 st.1.2 x y ω)
      (fun x y => (S k).landscape η st'.1.1 st'.1.2 x y ω)) (ENNReal.ofReal p) (S k).P := by
    filter_upwards [hevT] with k hk
    refine (hL k).le.trans (eLpNorm_mono_enorm_ae (hLm k) ?_)
    have hd : 0 < refCutoff (v (j k)) := Strong.starCutoff_pos _
    have hd1 : refCutoff (v (j k)) ≤ 1 := Strong.starCutoff_le_one (hv (j k))
    filter_upwards [ofReal_modR_le_kernelModulus (q := q) (τ := τ) η hd (hv (j k)).le
      (P := N.P (j k)) (ξ := N.ξ (j k)) (l := ENNReal.ofReal (L k))
      (ENNReal.ofReal_le_ofReal (by linarith [hL8 k]))
      (isRegularWhiteNoise_torusNoiseOf (N.white (j k)) _).toIsWhiteNoise hk.1 hk.2] with ω hω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (modR_nonneg _ _ _), enorm_eq_self]
    exact hω
  have hge := le_limsup_of_frequently_le hlow.frequently
  have hfin := hge.trans hlim
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  have hq2 : (q + 1) ^ 2 ≤ 4 * q ^ 2 := by nlinarith
  have hτp : 0 ≤ τ ^ (δ / 4) := Real.rpow_nonneg hτ.le _
  have : C * (q + 1) ^ 2 * τ ^ (δ / 4) ≤ B := by
    rw [hBdef]
    have := mul_le_mul_of_nonneg_left hq2 hCpos.le
    nlinarith
  linarith

end KPZ.SHF
