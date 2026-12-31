module

public import KPZ.Proofs.SHF.Polymer.Approx.Prelimit
public import KPZ.Proofs.SHF.TheoremE.Moment
public import KPZ.Proofs.SHF.TheoremE.Mean
public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.SHF.Polymer.Construct.TightPaths
import KPZ.Proofs.SHF.Polymer.Construct.TightLaw
import KPZ.Proofs.Closed.SampledPathTails
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Steps 2 and 3 of Theorem E(a) for a general cutoff: tightness of the polymers

Source: `paper-shf/sections/07-polymer.tex:52-58` (Steps 2-3 of the proof of Theorem E(a)): "the
laws of the position at the time `1` converge. By the criterion of Kolmogorov and Chentsov the
laws `𝐏̄^v_T` are tight on `𝒞`", with `E|Y_{u'} - Y_u|⁴ ≤ C A_v(T)² (u' - u)²` from
`[ALstrong, Lemma 4.2]` (`KPZ.sampledPathTails`), and Step 3: tight means give tight laws.

The arguments of `TheoremE/Mean.lean` and `TheoremE/MeanTight.lean` (cutoff `refCutoff v`) are
copied for a general cutoff `d > 0`:
* `molMean`: the mean of `molPolymer`, the image of the sampled law under the restriction;
* `lintegral_molPolymer`: `E[𝐏(E)] = molMean(E)`;
* `molMean_moment`, `molMean_tail_one`: the inputs of the criterion of Kolmogorov and Chentsov;
* `tight_molPolymer`: along a sequence with `A(T) ≤ A`, the laws of the polymers are tight.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace KPZ.SHF.PolymerApprox

open TheoremEProof

/-- The mean of the polymer of the mollified equation with cutoff `d`. -/
@[expose] public noncomputable def molMean (η : Mollifier) (d v : ℝ) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (T : ℝ) :
    Measure (PathOn 1 (T - 1)) :=
  (sampledLaw η d v P ξ (Icc 1 (T - 1)) 0 T
    (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane))))).map
    (fun p => restrictPath T p.2)

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- **The mean of the polymer** is the law of the restricted path under `P_*`. -/
public theorem lintegral_molPolymer (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT : 2 ≤ T) {E : Set (PathOn 1 (T - 1))} (hE : MeasurableSet E) :
    ∫⁻ ω, (molPolymer η d v ξ T ω : Measure _) E ∂P = molMean η d v P ξ T E := by
  have hm : Measurable (fun p : Ω × Path => restrictPath T p.2) :=
    (continuous_restrictPath T).measurable.comp measurable_snd
  rw [molMean, Measure.map_apply hm hE]
  have h := sampledLaw_snd_eq (η := η) (I := Icc 1 (T - 1)) hd hv hξ
    (by linarith : (0 : ℝ) < T) measurableSet_Icc ((0 : Plane), (0 : Plane))
    ((continuous_restrictPath T).measurable hE)
  have hpre : (fun p : Ω × Path => restrictPath T p.2) ⁻¹' E =
      Prod.snd ⁻¹' (restrictPath T ⁻¹' E) := rfl
  rw [hpre, h]
  refine lintegral_congr_ae ?_
  filter_upwards [molPolymer_coe_ae (η := η) hd hv hξ hT] with ω hω
  rw [hω.2.2, Measure.map_apply (continuous_restrictPath T).measurable hE]

/-- The mean is a probability measure. -/
public theorem isProbabilityMeasure_molMean (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {T : ℝ} (hT : 2 ≤ T) : IsProbabilityMeasure (molMean η d v P ξ T) := by
  constructor
  rw [← lintegral_molPolymer hd hv hξ hT MeasurableSet.univ]
  simp only [measure_univ, lintegral_const, one_mul]

theorem evalPath_restrictPathD {T : ℝ} (h : (1 : ℝ) ≤ T - 1) (X : Path) {s : ℝ}
    (hs : s ∈ Icc 1 (T - 1)) : evalPath h (restrictPath T X) s = X s := by
  simp only [evalPath, projIcc_of_mem h hs, restrictPath_apply]

/-- The affine part of `SampledPathTails` for the bridge from `(0, 0)` to `(T, 0)`. -/
theorem affineTails_ofD {C c : ℝ} (H : ∀ (η : Mollifier) (d v : ℝ) (l : ℝ≥0∞), 0 < d → 0 < v →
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
    (hd : 0 < d) (hv : 0 < v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {T : ℝ} (hT : 2 ≤ T) :
    AffineTails (sampledLaw η d v P ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))))
      T (twoEndedGrowthSize η d v P ξ T) C c := by
  intro n r a c₀ h1 h2 z hz
  have := (H η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith) 0 0).1 n r a c₀ h1 h2 z hz
  simpa only [zero_add, sub_zero] using this

omit [IsProbabilityMeasure P] in
theorem growthSize_posD {T : ℝ} : 0 < twoEndedGrowthSize η d v P ξ T := by
  unfold twoEndedGrowthSize
  positivity

/-- **The moment bound for the means.** -/
public theorem molMean_moment : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 < v → ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ξ : NoiseSpace ⊤ → Ω → ℝ),
      IsRegularWhiteNoise ⊤ ξ P →
      ∀ (T : ℝ) (h : (1 : ℝ) ≤ T - 1) (s t : ℝ), 1 ≤ s → s ≤ t → t ≤ T - 1 →
        ∫⁻ X, edist (evalPath h X s) (evalPath h X t) ^ 4 ∂molMean η d v P ξ T ≤
          ENNReal.ofReal (K * twoEndedGrowthSize η d v P ξ T ^ 2 * (t - s) ^ 2) := by
  obtain ⟨C, c, hC, hc, H⟩ := KPZ.sampledPathTails
  refine ⟨8 * C / c ^ 2, by positivity, ?_⟩
  intro η d v hd hv Ω _ P _ ξ hξ T h s t hs hst ht
  have hT : 2 ≤ T := by linarith
  have hcont : Continuous fun X : PathOn 1 (T - 1) =>
      edist (evalPath h X s) (evalPath h X t) ^ 4 := by
    simp only [evalPath]
    exact (ENNReal.continuous_pow 4).comp
      ((continuous_eval_const _).edist (continuous_eval_const _))
  have hm : Measurable (fun p : Ω × Path => restrictPath T p.2) :=
    (continuous_restrictPath T).measurable.comp measurable_snd
  rw [molMean, lintegral_map hcont.measurable hm]
  have hs' : s ∈ Icc 1 (T - 1) := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 1 (T - 1) := ⟨hs.trans hst, ht⟩
  simp only [evalPath_restrictPathD h _ hs', evalPath_restrictPathD h _ ht']
  exact increment_moment (affineTails_ofD H hd hv hξ hT) (by linarith) growthSize_posD hC.le hc
    (by linarith) hst (by linarith) (by linarith)

/-- **The tail of the position at the time `1` for the means.** -/
public theorem molMean_tail_one : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (η : Mollifier) (d v : ℝ), 0 < d → 0 < v → ∀ (Ω : Type) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ξ : NoiseSpace ⊤ → Ω → ℝ),
      IsRegularWhiteNoise ⊤ ξ P →
      ∀ (T : ℝ) (h : (1 : ℝ) ≤ T - 1) (R : ℝ), 0 ≤ R →
        molMean η d v P ξ T {X | R < ‖evalPath h X 1‖} ≤
          ENNReal.ofReal (C * Real.exp (-c *
            (R / Real.sqrt (T * twoEndedGrowthSize η d v P ξ T)) ^ 2)) := by
  obtain ⟨C, c, hC, hc, H⟩ := KPZ.sampledPathTails
  refine ⟨C, c, hC, hc, ?_⟩
  intro η d v hd hv Ω _ P _ ξ hξ T h R hR
  have hT : 2 ≤ T := by linarith
  have hr : 0 < Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) :=
    Real.sqrt_pos.2 (mul_pos (by linarith) growthSize_posD)
  set r := Real.sqrt (T * twoEndedGrowthSize η d v P ξ T) with hrdef
  have hm : Measurable (fun p : Ω × Path => restrictPath T p.2) :=
    (continuous_restrictPath T).measurable.comp measurable_snd
  have hE : MeasurableSet {X : PathOn 1 (T - 1) | R < ‖evalPath h X 1‖} :=
    measurableSet_lt measurable_const
      (continuous_norm.comp (continuous_eval_const _)).measurable
  rw [molMean, Measure.map_apply hm hE]
  have h2 := (H η d v ⊤ hd hv le_top Ω P ξ hξ 0 T (by linarith) 0 0).2 (R / r)
    (div_nonneg hR hr.le)
  simp only [zero_add, sub_zero, smul_zero] at h2
  refine le_trans (measure_mono ?_) h2
  intro p hp
  simp only [mem_preimage, mem_ofPred_eq] at hp
  have h1 : (1 : ℝ) ∈ Icc 1 (T - 1) := ⟨le_rfl, h⟩
  rw [evalPath_restrictPathD h _ h1] at hp
  refine ⟨1, ⟨zero_le_one, by linarith⟩, ?_⟩
  rw [← hrdef, div_mul_cancel₀ _ hr.ne']
  exact hp

/-- `C e^{-y} ≤ e` once `y ≥ C/e`. -/
theorem mul_exp_neg_leD {C e y : ℝ} (hC : 0 < C) (he : 0 < e) (hy : C / e ≤ y) :
    C * Real.exp (-y) ≤ e := by
  have hy0 : 0 < C / e := div_pos hC he
  have h1 : C / e ≤ Real.exp y := hy.trans (by linarith [Real.add_one_le_exp y])
  rw [Real.exp_neg, ← div_eq_mul_inv]
  calc C / Real.exp y ≤ C / (C / e) := div_le_div_of_nonneg_left hC.le hy0 h1
    _ = e := div_div_cancel₀ hC.ne'

/-- **Steps 2 and 3 of Theorem E(a)** for a general cutoff: along a sequence of parameters with
`A_k(T) ≤ A`, the laws of the polymers are tight. -/
public theorem tight_molPolymer (η : Mollifier) (N : NoiseSequence) (d v : ℕ → ℝ)
    (hd : ∀ k, 0 < d k) (hv : ∀ k, 0 < v k) {T : ℝ} (h : (1 : ℝ) ≤ T - 1) (hT : 2 < T) {A : ℝ}
    (hA : ∀ k, twoEndedGrowthSize η (d k) (v k) (N.P k) (N.ξ k) T ≤ A) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set (ProbabilityMeasure (PathOn 1 (T - 1))), IsCompact K ∧
      ∀ k, N.P k {ω | molPolymer η (d k) (v k) (N.ξ k) T ω ∉ K} ≤ ε := by
  have hA0 : 0 < A := (growthSize_posD (η := η) (d := d 0) (v := v 0) (P := N.P 0) (ξ := N.ξ 0)).trans_le (hA 0)
  have hT0 : 0 < T := by linarith
  set S := range fun k => molMean η (d k) (v k) (N.P k) (N.ξ k) T with hS
  have h0 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ μ ∈ S, μ {X | R < ‖evalPath h X 1‖} ≤ ε := by
    obtain ⟨C, c, hC, hc, H⟩ := molMean_tail_one
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεtop
    · exact ⟨0, fun μ _ => le_top⟩
    set e := ε.toReal with hedef
    have he : 0 < e := ENNReal.toReal_pos hε.ne' hεtop
    set r := Real.sqrt (T * A) with hrdef
    have hr : 0 < r := Real.sqrt_pos.2 (mul_pos hT0 hA0)
    set R := r * Real.sqrt (C / (c * e)) with hRdef
    have hR : 0 ≤ R := by positivity
    refine ⟨R, ?_⟩
    rintro _ ⟨k, rfl⟩
    refine (H η (d k) (v k) (hd k) (hv k) (N.Ω k) (N.P k) (N.ξ k) (N.white k) T h R hR).trans ?_
    rw [← ENNReal.ofReal_toReal hεtop]
    refine ENNReal.ofReal_le_ofReal ?_
    set rk := Real.sqrt (T * twoEndedGrowthSize η (d k) (v k) (N.P k) (N.ξ k) T)
    have hrk : 0 < rk := Real.sqrt_pos.2 (mul_pos hT0 growthSize_posD)
    have hrkr : rk ≤ r := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hA k) hT0.le)
    rw [neg_mul]
    refine mul_exp_neg_leD hC he ?_
    have hRr : R / r ≤ R / rk := div_le_div_of_nonneg_left hR hrk hrkr
    have hsq : (R / r) ^ 2 = C / (c * e) := by
      rw [hRdef, mul_div_cancel_left₀ _ hr.ne', Real.sq_sqrt (by positivity)]
    calc C / e = c * (R / r) ^ 2 := by
          rw [hsq]
          field_simp
      _ ≤ c * (R / rk) ^ 2 := by
          gcongr
  obtain ⟨K, hK, H⟩ := molMean_moment
  have hmom : ∀ μ ∈ S, ∀ s t : ℝ, 1 ≤ s → s ≤ t → t ≤ T - 1 →
      ∫⁻ X, edist (evalPath h X s) (evalPath h X t) ^ 4 ∂μ ≤
        ENNReal.ofReal (K * A ^ 2 * (t - s) ^ 2) := by
    rintro _ ⟨k, rfl⟩ s t hs hst ht
    refine (H η (d k) (v k) (hd k) (hv k) (N.Ω k) (N.P k) (N.ξ k) (N.white k) T h s t hs hst
      ht).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    · exact (growthSize_posD (η := η) (d := d k) (v := v k) (P := N.P k) (ξ := N.ξ k)).le
    · exact hA k
  have ht := PolymerConstruct.isTightMeasureSet_of_moment (by linarith) h h0 hmom
  refine PolymerConstruct.tight_law_of_tight_mean (fun k => molPolymer η (d k) (v k) (N.ξ k) T)
    (fun k => measurable_molPolymer (hd k) (hv k).le (N.white k).toIsWhiteNoise hT.le) ?_
  intro ε hε
  obtain ⟨C, hC, hle⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht) ε hε
  refine ⟨C, hC, fun k => ?_⟩
  rw [lintegral_molPolymer (hd k) (hv k).le (N.white k).toIsWhiteNoise hT.le
    hC.isClosed.measurableSet.compl]
  exact hle _ ⟨k, rfl⟩

end KPZ.SHF.PolymerApprox
