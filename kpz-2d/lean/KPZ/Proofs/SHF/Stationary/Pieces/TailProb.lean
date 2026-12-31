module

public import KPZ.Proofs.SHF.Stationary.Pieces.TailDet
public import KPZ.Proofs.SHF.Stationary.Pieces.Tight
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Lemma 4.5(iii): the tails of `Γ_k` are small in probability, uniformly in `k`

`paper-shf/sections/04-stationary.tex:124`. With the mean identity (`mean_one_fn`,
`mean_two_fn`) and the Gaussian bounds of `TailDet`, the mean of the tail of `Γ_k` beyond `N`,
on an event of the past, is at most `C_1 ∫_{|x| ≥ R} p_{2t}(x) ν^{(k)}_{s₀}(dx) +
e_N C_2 F_{4t}(ν^{(k)}_{s₀}, 0)` with `e_N → 0`; both are controlled by Lemma 4.3 (`tail_prob`,
`heatMass_upper`).

* `lintegral_tail_split`: the deterministic bound after integration against `ν`;
* `event_fn`: events `{∫ f dν_s ≤ M}` belong to the past up to null sets;
* `prob_of_mean`: the Markov inequality on such an event;
* `tail_choose`: the choice of the constants.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.PiecesProof

open Foundations

theorem measurable_conv (T : ℝ) {G : Plane → ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun x : Plane => ∫⁻ y, ENNReal.ofReal (heatKernel T (y - x)) * G y) := by
  have h : Measurable (fun p : Plane × Plane =>
      ENNReal.ofReal (heatKernel T (p.2 - p.1)) * G p.2) :=
    ((measurable_ofReal_heatKernel T).comp (measurable_snd.sub measurable_fst)).mul
      (hG.comp measurable_snd)
  exact h.lintegral_prod_right'

/-- The two terms of the tail bound, after integration against `ν`. -/
theorem lintegral_tail_split {T q R : ℝ} (hT : 0 < T) (g : C_c(Plane, ℝ))
    (hq : ∀ y, g y ≠ 0 → ‖y‖ ≤ q) (ν : Measure Plane) {e : ℝ≥0∞} {ψN : Plane → ℝ≥0∞}
    (hψ : ∀ x, ψN x ≤ {x : Plane | R ≤ ‖x‖}.indicator
        (fun x => ∫⁻ y, ENNReal.ofReal (heatKernel T (y - x)) * ENNReal.ofReal (g y)) x +
      e * ∫⁻ y, ENNReal.ofReal (heatKernel (2 * T) (y - x)) * ENNReal.ofReal (g y)) :
    ∫⁻ x, ψN x ∂ν ≤
      ENNReal.ofReal (2 * T / T * Real.exp (q ^ 2 / (2 * T))) * (∫⁻ y, ENNReal.ofReal (g y)) *
          ∫⁻ x in {x : Plane | R ≤ ‖x‖}, ENNReal.ofReal (heatKernel (2 * T) (0 - x)) ∂ν +
        e * (ENNReal.ofReal (2 * (2 * T) / (2 * T) * Real.exp (q ^ 2 / (2 * (2 * T)))) *
          (∫⁻ y, ENNReal.ofReal (g y)) * heatMass (2 * (2 * T)) ν 0) := by
  have hG : Measurable (fun y => ENNReal.ofReal (g y)) :=
    ENNReal.measurable_ofReal.comp g.continuous.measurable
  have hS : MeasurableSet {x : Plane | R ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have hm1 := measurable_conv T hG
  have hm2 := measurable_conv (2 * T) hG
  have hp : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel (2 * T) (0 - x))) :=
    (measurable_ofReal_heatKernel _).comp (measurable_const.sub measurable_id)
  calc ∫⁻ x, ψN x ∂ν ≤ ∫⁻ x, ({x : Plane | R ≤ ‖x‖}.indicator
        (fun x => ∫⁻ y, ENNReal.ofReal (heatKernel T (y - x)) * ENNReal.ofReal (g y)) x +
      e * ∫⁻ y, ENNReal.ofReal (heatKernel (2 * T) (y - x)) * ENNReal.ofReal (g y)) ∂ν :=
        lintegral_mono hψ
    _ = ∫⁻ x in {x : Plane | R ≤ ‖x‖},
          (∫⁻ y, ENNReal.ofReal (heatKernel T (y - x)) * ENNReal.ofReal (g y)) ∂ν +
        e * ∫⁻ x, (∫⁻ y, ENNReal.ofReal (heatKernel (2 * T) (y - x)) * ENNReal.ofReal (g y)) ∂ν := by
        rw [lintegral_add_left (hm1.indicator hS), lintegral_const_mul _ hm2,
          lintegral_indicator hS]
    _ ≤ _ := by
        gcongr
        · rw [← lintegral_const_mul _ hp]
          refine lintegral_mono fun x => ?_
          calc _ ≤ _ := conv_le hT le_rfl le_rfl hq x
            _ = _ := by ring
        · exact lintegral_conv_le (by positivity) le_rfl le_rfl hq ν

section Generic

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {H : ℝ → Ω → Height}

/-- `∫ f dν_s` as a function of the heights `(H_s, H_0)`. -/
@[expose] def fnG (f : Plane → ℝ≥0∞) (h : Height × Height) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (h.1 x - smoothedHeight (1 ^ 2) h.2 0)) * f x

theorem measurable_fnG {f : Plane → ℝ≥0∞} (hf : Measurable f) : Measurable (fnG f) := by
  have hev : Measurable (fun p : Height × Plane => p.1 p.2) := continuous_eval.measurable
  have hsm : Measurable fun g : Height => smoothedHeight (1 ^ 2) g 0 :=
    maximiserMeasurable.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  have h1 : Measurable (fun q : (Height × Height) × Plane => q.1.1 q.2) :=
    hev.comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable (fun q : (Height × Height) × Plane => smoothedHeight (1 ^ 2) q.1.2 0) :=
    hsm.comp measurable_fst.snd
  exact ((ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (h1.sub h2))).mul
    (hf.comp measurable_snd)).lintegral_prod_right'

omit [MeasurableSpace Ω] in
theorem lintegral_eq_fnG {f : Plane → ℝ≥0∞} (hf : Measurable f) (s : ℝ) (ω : Ω) :
    ∫⁻ x, f x ∂(heightMeasure H 1 s ω) = fnG f (H s ω, H 0 ω) := by
  have h1 : Measurable (fun x => dens H s x ω) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((H s ω).continuous.measurable.sub_const _))
  rw [heightMeasure_eq, lintegral_withDensity_eq_lintegral_mul _ h1 hf]
  rfl

/-- The event `{∫ f dν_s ≤ M}` is measurable and agrees almost surely with an event of the noise
before `s`. -/
theorem event_fn (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hl : 0 < l) (hlt : l < ⊤)
    (hH : IsStationarySolution η d v ξ P H) {s : ℝ} (hs : 0 ≤ s) {f : Plane → ℝ≥0∞}
    (hf : Measurable f) (M : ℝ≥0∞) :
    MeasurableSet {ω | ∫⁻ x, f x ∂(heightMeasure H 1 s ω) ≤ M} ∧
      ∃ A' : Set Ω, MeasurableSet[noiseSigma ξ (Iic s ×ˢ univ)] A' ∧
        {ω | ∫⁻ x, f x ∂(heightMeasure H 1 s ω) ≤ M} =ᵐ[P] A' := by
  simp_rw [lintegral_eq_fnG hf]
  have hm : Measurable (fun ω => fnG f (H s ω, H 0 ω)) :=
    (measurable_fnG hf).comp ((hH.measurable s).prodMk (hH.measurable 0))
  refine ⟨measurableSet_le hm measurable_const, ?_⟩
  obtain ⟨Gm, hGm, he⟩ := heights_aemeas η hξ hd hv hdl hl hlt hH hs (measurable_fnG hf)
  refine ⟨{ω | Gm ω ≤ M}, measurableSet_le hGm measurable_const, ?_⟩
  filter_upwards [he] with ω hω
  rw [hω]

end Generic

section Seq

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))}

/-- The event `{∫ f dν^{(k)}_s ≤ M}`, for the `k`-th equation. -/
theorem event_S (hS : IsSeq S) (k : ℕ) (s₀ : ℝ≥0) {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (M : ℝ≥0∞) :
    MeasurableSet {ω | ∫⁻ x, f x ∂(S.measure k s₀ ω) ≤ M} ∧
      ∃ A' : Set (S.Ω k), MeasurableSet[noiseSigma (S.ξ k) (Iic (s₀ : ℝ) ×ˢ univ)] A' ∧
        {ω | ∫⁻ x, f x ∂(S.measure k s₀ ω) ≤ M} =ᵐ[S.P k] A' := by
  simp only [measure_eq]
  exact event_fn η (S.white k) (S.eps_pos k) (S.v_pos k).le (eps_le_side hS k)
    (side_pos hS k).1 (side_pos hS k).2 (S.stationary k) s₀.coe_nonneg hf M

/-- **Markov on an event of the past.** If the mean of `X` on every event of the past is
bounded by that of `c_1 ∫_{|x| ≥ R} p_b(x) ν(dx) + c_2 F_{2b}(ν, 0)`, then
`P[X > δ] ≤ P[tail > λ] + P[F_{2b} > M] + (c_1 λ + c_2 M)/δ`. -/
theorem prob_of_mean (hS : IsSeq S) (k : ℕ) (s₀ : ℝ≥0) {X : S.Ω k → ℝ≥0∞}
    (hX : AEMeasurable X (S.P k)) {b R c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hmean : ∀ A : Set (S.Ω k), MeasurableSet A →
      (∃ A' : Set (S.Ω k), MeasurableSet[noiseSigma (S.ξ k) (Iic (s₀ : ℝ) ×ˢ univ)] A' ∧
        A =ᵐ[S.P k] A') →
      ∫⁻ ω in A, X ω ∂S.P k ≤ ∫⁻ ω in A, (ENNReal.ofReal c1 *
        ∫⁻ x in {x : Plane | R ≤ ‖x‖}, ENNReal.ofReal (heatKernel b (0 - x)) ∂(S.measure k s₀ ω) +
          ENNReal.ofReal c2 * heatMass (2 * b) (S.measure k s₀ ω) 0) ∂S.P k)
    {δ lam M : ℝ} (hδ : 0 < δ) (hlam : 0 ≤ lam) (hM : 0 ≤ M) :
    S.P k {ω | ENNReal.ofReal δ < X ω} ≤
      S.P k {ω | ENNReal.ofReal lam < ∫⁻ x in {x : Plane | R ≤ ‖x‖},
        ENNReal.ofReal (heatKernel b (0 - x)) ∂(S.measure k s₀ ω)} +
      S.P k {ω | ENNReal.ofReal M < heatMass (2 * b) (S.measure k s₀ ω) 0} +
      ENNReal.ofReal ((c1 * lam + c2 * M) / δ) := by
  set tl : S.Ω k → ℝ≥0∞ := fun ω => ∫⁻ x in {x : Plane | R ≤ ‖x‖},
    ENNReal.ofReal (heatKernel b (0 - x)) ∂(S.measure k s₀ ω) with htl
  set hm : S.Ω k → ℝ≥0∞ := fun ω => heatMass (2 * b) (S.measure k s₀ ω) 0 with hhm
  have hSR : MeasurableSet {x : Plane | R ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  have hf1 : Measurable ({x : Plane | R ≤ ‖x‖}.indicator
      fun x => ENNReal.ofReal (heatKernel b (0 - x))) :=
    ((measurable_ofReal_heatKernel _).comp (measurable_const.sub measurable_id)).indicator hSR
  have hf2 : Measurable (fun x : Plane => ENNReal.ofReal (heatKernel (2 * b) (0 - x))) :=
    (measurable_ofReal_heatKernel _).comp (measurable_const.sub measurable_id)
  obtain ⟨hA1, A1, hA1', he1⟩ := event_S hS k s₀ hf1 (ENNReal.ofReal lam)
  obtain ⟨hA2, A2, hA2', he2⟩ := event_S hS k s₀ hf2 (ENNReal.ofReal M)
  have htl_eq (ω : S.Ω k) : tl ω = ∫⁻ x, {x : Plane | R ≤ ‖x‖}.indicator
      (fun x => ENNReal.ofReal (heatKernel b (0 - x))) x ∂(S.measure k s₀ ω) :=
    (lintegral_indicator hSR _).symm
  set A := {ω | tl ω ≤ ENNReal.ofReal lam} ∩ {ω | hm ω ≤ ENNReal.ofReal M} with hAdef
  have hAm : MeasurableSet A := by
    have e1 : {ω | tl ω ≤ ENNReal.ofReal lam} = {ω | ∫⁻ x, {x : Plane | R ≤ ‖x‖}.indicator
        (fun x => ENNReal.ofReal (heatKernel b (0 - x))) x ∂(S.measure k s₀ ω) ≤
          ENNReal.ofReal lam} := by
      ext ω
      simp only [mem_ofPred_eq, htl_eq]
    rw [hAdef, e1]
    exact hA1.inter hA2
  have hA' : ∃ A' : Set (S.Ω k), MeasurableSet[noiseSigma (S.ξ k) (Iic (s₀ : ℝ) ×ˢ univ)] A' ∧
      A =ᵐ[S.P k] A' := by
    refine ⟨A1 ∩ A2, hA1'.inter hA2', ?_⟩
    have e1 : {ω | tl ω ≤ ENNReal.ofReal lam} = {ω | ∫⁻ x, {x : Plane | R ≤ ‖x‖}.indicator
        (fun x => ENNReal.ofReal (heatKernel b (0 - x))) x ∂(S.measure k s₀ ω) ≤
          ENNReal.ofReal lam} := by
      ext ω
      simp only [mem_ofPred_eq, htl_eq]
    rw [hAdef, e1]
    exact he1.inter he2
  have hsub : {ω | ENNReal.ofReal δ < X ω} ⊆ {ω | ENNReal.ofReal lam < tl ω} ∪
      {ω | ENNReal.ofReal M < hm ω} ∪ ({ω | ENNReal.ofReal δ ≤ X ω} ∩ A) := by
    intro ω hω
    by_cases h1 : tl ω ≤ ENNReal.ofReal lam
    · by_cases h2 : hm ω ≤ ENNReal.ofReal M
      · exact Or.inr ⟨le_of_lt (show ENNReal.ofReal δ < X ω from hω), h1, h2⟩
      · exact Or.inl (Or.inr (not_le.1 h2))
    · exact Or.inl (Or.inl (not_le.1 h1))
  have hint : ∫⁻ ω in A, X ω ∂S.P k ≤ ENNReal.ofReal (c1 * lam + c2 * M) := by
    refine (hmean A hAm hA').trans ?_
    calc _ ≤ ∫⁻ _ in A, ENNReal.ofReal (c1 * lam + c2 * M) ∂S.P k := by
          refine setLIntegral_mono measurable_const fun ω hω => ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul hc2]
          exact add_le_add (mul_le_mul_right hω.1 _) (mul_le_mul_right hω.2 _)
      _ = ENNReal.ofReal (c1 * lam + c2 * M) * S.P k A := setLIntegral_const _ _
      _ ≤ _ := mul_le_of_le_one_right' prob_le_one
  have hmark : S.P k ({ω | ENNReal.ofReal δ ≤ X ω} ∩ A) ≤
      ENNReal.ofReal ((c1 * lam + c2 * M) / δ) := by
    rw [← Measure.restrict_apply' hAm]
    refine (meas_ge_le_lintegral_div hX.restrict (by simpa using hδ)
      ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.ofReal_div_of_pos hδ]
    exact ENNReal.div_le_div_right hint _
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (measure_union_le _ _) hmark

/-- **The choice of the constants.** If `P[X_N > δ]` is bounded as in `prob_of_mean` with
`c_2 = c e^{-((N - R)/2)²/(4U)}` for all `R ≥ q` and `N ≥ R`, then it is at most `ε` for large
`N`, uniformly in `k`. -/
theorem tail_choose (hS : IsSeq S) (s₀ : ℝ≥0) {b U q c1 c : ℝ} (hb : 0 < b) (hU : 0 < U)
    (hc1 : 0 ≤ c1) {X : ℝ → ∀ k, S.Ω k → ℝ≥0∞} {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε)
    (hX : ∀ N R : ℝ, q < R → R ≤ N → ∀ k (lam M : ℝ), 0 ≤ lam → 0 ≤ M →
      S.P k {ω | ENNReal.ofReal δ < X N k ω} ≤
        S.P k {ω | ENNReal.ofReal lam < ∫⁻ x in {x : Plane | R ≤ ‖x‖},
          ENNReal.ofReal (heatKernel b (0 - x)) ∂(S.measure k s₀ ω)} +
        S.P k {ω | ENNReal.ofReal M < heatMass (2 * b) (S.measure k s₀ ω) 0} +
        ENNReal.ofReal ((c1 * lam + c * Real.exp (-((N - R) / 2) ^ 2 / (4 * U)) * M) / δ)) :
    ∃ N₀ : ℝ, ∀ N, N₀ ≤ N → ∀ k, S.P k {ω | ENNReal.ofReal δ < X N k ω} ≤ ENNReal.ofReal ε := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨M, hM, hMk⟩ := heatMass_upper hS (by positivity : 0 < 2 * b) s₀.coe_nonneg 0 hε4
  set lam := δ * ε / (4 * (c1 + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  obtain ⟨R₀, hR₀⟩ := tail_prob hS hb s₀.coe_nonneg 0 hlam0 hε4
  set R := max R₀ (q + 1) with hR
  have hqR : q < R := lt_of_lt_of_le (lt_add_one q) (le_max_right _ _)
  have hlim : Tendsto (fun N : ℝ => c * Real.exp (-((N - R) / 2) ^ 2 / (4 * U)) * M) atTop
      (𝓝 0) := by
    have h00 : Tendsto (fun N : ℝ => N + -R) atTop atTop :=
      tendsto_atTop_add_const_right _ (-R) tendsto_id
    have h0' : Tendsto (fun N : ℝ => (N + -R) / 2) atTop atTop :=
      h00.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    have h0 : Tendsto (fun N : ℝ => (N - R) / 2) atTop atTop := by
      simpa only [sub_eq_add_neg] using h0'
    have h1 : Tendsto (fun N : ℝ => -((N - R) / 2) ^ 2 / (4 * U)) atTop atBot :=
      Tendsto.atBot_div_const (by positivity)
        (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp h0))
    simpa using ((Real.tendsto_exp_atBot.comp h1).const_mul c).mul_const M
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds
    (by positivity : (0 : ℝ) < δ * ε / 4)))
  refine ⟨max N₁ R, fun N hN k => ?_⟩
  have hRN : R ≤ N := le_trans (le_max_right _ _) hN
  refine (hX N R hqR hRN k lam M hlam0.le hM.le).trans ?_
  have h1 := hR₀ R (le_max_left _ _) k
  have h2 := hMk k
  have h3 : (c1 * lam + c * Real.exp (-((N - R) / 2) ^ 2 / (4 * U)) * M) / δ ≤ ε / 2 := by
    have hc1lam : c1 * lam ≤ δ * ε / 4 := by
      rw [hlam]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hδ hε]
    have hN' := hN₁ N (le_trans (le_max_left _ _) hN)
    rw [div_le_iff₀ hδ]
    linarith
  calc _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 2) :=
        add_le_add (add_le_add h1 h2) (ENNReal.ofReal_le_ofReal h3)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Seq

end KPZ.SHF.PiecesProof
