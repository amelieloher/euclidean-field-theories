module

public import KPZ.Proofs.SHF.TheoremE.Moment
public import KPZ.Proofs.SHF.TheoremE.Mean
public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.SHF.TheoremE.Prelimit
import KPZ.Proofs.Closed.SampledPathTails

/-!
# Theorem E(a), Step 2: the inputs of the criterion of Kolmogorov and Chentsov for the means

Source: `paper-shf/sections/07-polymer.tex:52-56` (Step 2 of the proof of Theorem E(a)): "the laws
of the position at the time `1` converge. By the criterion of Kolmogorov and Chentsov the laws
`𝐏̄^v_T`, `v ≤ 1`, are tight on `𝒞`", with `E|Y_{u'} - Y_u|⁴ ≤ C A_v(T)² (u' - u)²` from
`[ALstrong, Lemma 4.2]` (`SampledPathTails`).

* `meanPolymer η v P ξ T`: the mean `𝐏̄^v_T` of the polymer of the mollified equation, the image of
  the sampled law under the restriction to `[1, T-1]`; `meanPolymer_apply`:
  `𝐏̄^v_T(E) = E[𝐏^v_T(E)]`;
* `meanPolymer_moment`: `∫ |X_t - X_s|⁴ d𝐏̄^v_T ≤ K A_v(T)² (t - s)²`, `1 ≤ s ≤ t ≤ T - 1`;
* `meanPolymer_tail_one`: `𝐏̄^v_T[|X_1| > R] ≤ C e^{-c (R / (T A_v(T))^{1/2})²}`;
* `meanPolymer_criterion`: along a sequence with `A_{v_k}(T) ≤ A`, the two hypotheses (in the
  form of a tightness criterion of Kolmogorov and Chentsov on `C([1, T-1], ℝ²)`) hold uniformly;
* `exists_isCompact_lintegral_compl_le`: tight means give the hypothesis of Step 3,
  `∀ ε > 0, ∃ K compact, ∀ k, E[𝐏^{v_k}_T(Kᶜ)] ≤ ε`.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace KPZ.SHF.TheoremEProof

/-- The mean `𝐏̄^v_T` of the polymer of the mollified equation. -/
@[expose] public noncomputable def meanPolymer (η : Mollifier) (v : ℝ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) :
    Measure (PathOn 1 (T - 1)) :=
  (sampledLaw η (refCutoff v) v P ξ (Icc 1 (T - 1)) 0 T
    (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane))))).map
    (fun p => restrictPath T p.2)

variable {η : Mollifier} {v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

theorem measurable_restrictPath_snd (T : ℝ) :
    Measurable (fun p : Ω × Path => restrictPath T p.2) :=
  (continuous_restrictPath T).measurable.comp measurable_snd

/-- `𝐏̄^v_T(E) = E[𝐏^v_T(E)]`. -/
public theorem meanPolymer_apply (hv : 0 < v) (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T)
    {E : Set (PathOn 1 (T - 1))} (hE : MeasurableSet E) :
    meanPolymer η v P ξ T E =
      ∫⁻ ω, (mollifiedPolymer η v ξ T ω : Measure (PathOn 1 (T - 1))) E ∂P := by
  rw [meanPolymer, Measure.map_apply (measurable_restrictPath_snd T) hE,
    lintegral_mollifiedPolymer hv hξ hT hE]
  rfl

/-- `𝐏̄^v_T` is a probability measure. -/
public theorem isProbabilityMeasure_meanPolymer (hv : 0 < v) (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT : 2 ≤ T) : IsProbabilityMeasure (meanPolymer η v P ξ T) := by
  constructor
  rw [meanPolymer_apply hv hξ hT MeasurableSet.univ]
  simp only [measure_univ, lintegral_const, mul_one]

theorem evalPath_restrictPath {T : ℝ} (h : (1 : ℝ) ≤ T - 1) (X : Path) {s : ℝ}
    (hs : s ∈ Icc 1 (T - 1)) : evalPath h (restrictPath T X) s = X s := by
  simp only [evalPath, projIcc_of_mem h hs, restrictPath_apply]

/-- The affine part of `SampledPathTails` for the bridge from `(0, 0)` to `(T, 0)`. -/
theorem affineTails_of {C c : ℝ} (H : ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v →
      ENNReal.ofReal d ≤ l →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      ∀ s t : ℝ, s + 2 ≤ t → ∀ x y : Plane,
        let A : ℝ := twoEndedGrowthSize η d v P ξ (t - s)
        let Pstar : Measure (Ω × Path) := sampledLaw η d v P ξ (Set.Icc (s + 1) (t - 1)) s t
          (Kernel.const Ω (Measure.dirac (x, y)))
        (∀ (n : ℕ) (r : Fin n → ℝ) (a : Fin n → Plane) (c₀ : ℝ),
          (∫ X, (c₀ + ∑ k, inner ℝ (a k) (X (r k))) ∂bridge s t x y) = 0 →
          (∫ X, (c₀ + ∑ k, inner ℝ (a k) (X (r k))) ^ 2 ∂bridge s t x y) = 1 →
          ∀ z : ℝ, 0 ≤ z →
            Pstar {p | z * Real.sqrt A < |c₀ + ∑ k, inner ℝ (a k) (p.2 (r k))|} ≤
              ENNReal.ofReal (C * Real.exp (-c * z ^ 2))) ∧
        ∀ z : ℝ, 0 ≤ z →
          Pstar {p | ∃ r ∈ Set.Icc s t, z * Real.sqrt ((t - s) * A) <
              ‖p.2 r - x - ((r - s) / (t - s)) • (y - x)‖} ≤
            ENNReal.ofReal (C * Real.exp (-c * z ^ 2)))
    (hv : 0 < v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) :
    AffineTails (sampledLaw η (refCutoff v) v P ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))))
      T (twoEndedGrowthSize η (refCutoff v) v P ξ T) C c := by
  intro n r a c₀ h1 h2 z hz
  have := (H η (refCutoff v) v ⊤ (Real.exp_pos _) hv le_top Ω P ξ hξ 0 T (by linarith) 0 0).1
    n r a c₀ h1 h2 z hz
  simpa only [zero_add, sub_zero] using this

/-- **The moment bound for the means.** -/
public theorem meanPolymer_moment : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (η : Mollifier) (v : ℝ), 0 < v → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ (T : ℝ) (h : (1 : ℝ) ≤ T - 1) (s t : ℝ), 1 ≤ s → s ≤ t → t ≤ T - 1 →
        ∫⁻ X, edist (evalPath h X s) (evalPath h X t) ^ 4 ∂meanPolymer η v P ξ T ≤
          ENNReal.ofReal (K * twoEndedGrowthSize η (refCutoff v) v P ξ T ^ 2 * (t - s) ^ 2) := by
  obtain ⟨C, c, hC, hc, H⟩ := KPZ.sampledPathTails
  refine ⟨8 * C / c ^ 2, by positivity, ?_⟩
  intro η v hv Ω _ P _ ξ hξ T h s t hs hst ht
  have hT : 2 ≤ T := by linarith
  have hcont : Continuous fun X : PathOn 1 (T - 1) =>
      edist (evalPath h X s) (evalPath h X t) ^ 4 := by
    simp only [evalPath]
    exact (ENNReal.continuous_pow 4).comp
      ((continuous_eval_const _).edist (continuous_eval_const _))
  rw [meanPolymer, lintegral_map hcont.measurable (measurable_restrictPath_snd T)]
  have hs' : s ∈ Icc 1 (T - 1) := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 1 (T - 1) := ⟨hs.trans hst, ht⟩
  simp only [evalPath_restrictPath h _ hs', evalPath_restrictPath h _ ht']
  have hA : 0 < twoEndedGrowthSize η (refCutoff v) v P ξ T := by
    unfold twoEndedGrowthSize
    positivity
  exact increment_moment (affineTails_of H hv hξ hT) (by linarith) hA hC.le hc
    (by linarith) hst (by linarith) (by linarith)

/-- **The tail of the position at the time `1` for the means.** -/
public theorem meanPolymer_tail_one : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (η : Mollifier) (v : ℝ), 0 < v → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
      ∀ (T : ℝ) (h : (1 : ℝ) ≤ T - 1) (R : ℝ), 0 ≤ R →
        meanPolymer η v P ξ T {X | R < ‖evalPath h X 1‖} ≤
          ENNReal.ofReal (C * Real.exp (-c *
            (R / Real.sqrt (T * twoEndedGrowthSize η (refCutoff v) v P ξ T)) ^ 2)) := by
  obtain ⟨C, c, hC, hc, H⟩ := KPZ.sampledPathTails
  refine ⟨C, c, hC, hc, ?_⟩
  intro η v hv Ω _ P _ ξ hξ T h R hR
  have hT : 2 ≤ T := by linarith
  have hA : 0 < twoEndedGrowthSize η (refCutoff v) v P ξ T := by
    unfold twoEndedGrowthSize
    positivity
  have hsub : {X : PathOn 1 (T - 1) | R < ‖evalPath h X 1‖} ⊆ strictExitEvent R := by
    intro X hX
    exact ⟨_, hX⟩
  refine (measure_mono hsub).trans ?_
  rw [meanPolymer_apply hv hξ.toIsWhiteNoise hT (isOpen_strictExitEvent R).measurableSet]
  exact mean_strictExit_le (fun η d v l hd hv hl Ω _ P _ ξ hξ s t hst x y =>
    (H η d v l hd hv hl Ω P ξ hξ s t hst x y).2) hv hξ hT hR
    (Real.sqrt_pos.2 (mul_pos (by linarith) hA))

/-- `C e^{-y} ≤ e` once `y ≥ C/e`. -/
theorem mul_exp_neg_le {C e y : ℝ} (hC : 0 < C) (he : 0 < e) (hy : C / e ≤ y) :
    C * Real.exp (-y) ≤ e := by
  have hy0 : 0 < C / e := div_pos hC he
  have h1 : C / e ≤ Real.exp y := hy.trans (by linarith [Real.add_one_le_exp y])
  rw [Real.exp_neg, ← div_eq_mul_inv]
  calc C / Real.exp y ≤ C / (C / e) := div_le_div_of_nonneg_left hC.le hy0 h1
    _ = e := div_div_cancel₀ hC.ne'

/-- **The criterion of Kolmogorov and Chentsov for the means along a sequence**: if
`A_{v_k}(T) ≤ A`, the positions at the time `1` are uniformly tight and the fourth moments of the
increments are at most `K (t - s)²`. -/
public theorem meanPolymer_criterion (η : Mollifier) {T : ℝ} (h : (1 : ℝ) ≤ T - 1)
    (N : NoiseSequence) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k) {A : ℝ}
    (hA : ∀ k, twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T ≤ A) :
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ,
      ∀ μ ∈ range (fun k => meanPolymer η (v k) (N.P k) (N.ξ k) T),
        μ {X | R < ‖evalPath h X 1‖} ≤ ε) ∧
    ∃ K : ℝ, ∀ μ ∈ range (fun k => meanPolymer η (v k) (N.P k) (N.ξ k) T),
      ∀ s t : ℝ, 1 ≤ s → s ≤ t → t ≤ T - 1 →
        ∫⁻ X, edist (evalPath h X s) (evalPath h X t) ^ 4 ∂μ ≤
          ENNReal.ofReal (K * (t - s) ^ 2) := by
  have hAk : ∀ k, 0 < twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T := by
    intro k
    unfold twoEndedGrowthSize
    positivity
  have hA0 : 0 < A := (hAk 0).trans_le (hA 0)
  have hT : 0 < T := by linarith
  constructor
  · obtain ⟨C, c, hC, hc, H⟩ := meanPolymer_tail_one
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨0, fun μ _ => le_top⟩
    set e := ε.toReal with hedef
    have he : 0 < e := ENNReal.toReal_pos hε.ne' hεtop
    set r := Real.sqrt (T * A) with hrdef
    have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hT hA0)
    set R := r * Real.sqrt (C / (c * e)) with hRdef
    have hR : 0 ≤ R := by positivity
    refine ⟨R, ?_⟩
    rintro _ ⟨k, rfl⟩
    refine (H η (v k) (hv k) (N.Ω k) (N.P k) (N.ξ k) (N.white k) T h R hR).trans ?_
    rw [← ENNReal.ofReal_toReal hεtop]
    refine ENNReal.ofReal_le_ofReal ?_
    set rk := Real.sqrt (T * twoEndedGrowthSize η (refCutoff (v k)) (v k) (N.P k) (N.ξ k) T)
    have hrk : 0 < rk := Real.sqrt_pos.2 (mul_pos hT (hAk k))
    have hrkr : rk ≤ r := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hA k) hT.le)
    rw [neg_mul]
    refine mul_exp_neg_le hC he ?_
    have hRr : R / r ≤ R / rk := div_le_div_of_nonneg_left hR hrk hrkr
    have hsq : (R / r) ^ 2 = C / (c * e) := by
      rw [hRdef, mul_div_cancel_left₀ _ hr.ne', Real.sq_sqrt (by positivity)]
    calc C / e = c * (R / r) ^ 2 := by
          rw [hsq]
          field_simp
      _ ≤ c * (R / rk) ^ 2 := by
          gcongr
  · obtain ⟨K, hK, H⟩ := meanPolymer_moment
    refine ⟨K * A ^ 2, ?_⟩
    rintro _ ⟨k, rfl⟩ s t hs hst ht
    refine (H η (v k) (hv k) (N.Ω k) (N.P k) (N.ξ k) (N.white k) T h s t hs hst ht).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    · exact (hAk k).le
    · exact hA k

/-- **Tight means, in the form of the hypothesis of Step 3** (`07:58`): if the means `𝐏̄^{v_k}_T`
are tight, then for every `ε > 0` a compact `K` has `E[𝐏^{v_k}_T(Kᶜ)] ≤ ε` for all `k`. -/
public theorem exists_isCompact_lintegral_compl_le (η : Mollifier) {T : ℝ} (hT : 2 ≤ T)
    (N : NoiseSequence) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (htight : IsTightMeasureSet (range fun k => meanPolymer η (v k) (N.P k) (N.ξ k) T)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (PathOn 1 (T - 1)), IsCompact K ∧
      ∀ k, ∫⁻ ω, (mollifiedPolymer η (v k) (N.ξ k) T ω : Measure (PathOn 1 (T - 1))) Kᶜ
        ∂N.P k ≤ ε := by
  intro ε hε
  obtain ⟨K, hK, hle⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight) ε hε
  refine ⟨K, hK, fun k => ?_⟩
  rw [← meanPolymer_apply (hv k) (N.white k).toIsWhiteNoise hT hK.isClosed.measurableSet.compl]
  exact hle _ ⟨k, rfl⟩

end KPZ.SHF.TheoremEProof
