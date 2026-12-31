module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.Convex.Function
public import KPZ.Proofs.Sec09a.Tails.ExpTailBasic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Passing bounds to limits in law

Measure-theoretic steps of the proof of Proposition 2.4 of the SHF paper
(`paper-shf/sections/02-setting.tex:199-213`), independent of the equation.

* `LawConv Pk X P Y`: `E[f(X_k)] → E[f(Y)]` for every bounded continuous real `f`; it follows from
  convergence in distribution (`LawConv.of_tendstoInDistribution`) and is preserved by continuous
  maps (`LawConv.comp`) and almost sure equality (`LawConv.congr_ae`).
* Fatou's lemma in law (`LawConv.lintegral_le`): for continuous `f ≥ 0`, a bound on
  `E[f(X_k)]` for large `k` holds for `E[f(Y)]` ("The exponential moment passes to the limit by
  Fatou's lemma", 02:207).
* Closed intervals (`LawConv.measure_Icc_le`) and closed half-lines (`LawConv.le_measure_Ici`),
  by continuous bumps (the portmanteau steps of (iv), (v), 02:207-209).
* Pointwise limits of concave functions are concave (`concaveOn_of_tendsto`, 02:207).
* `(P ⊗ Exp(1))[Y + E ≥ z] = E[e^{-(z - Y)_+}]` (`tailG_eq_integral`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.Transfer

section LawConv

variable {E : Type*} [TopologicalSpace E] {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)]
  {Pk : ∀ k, Measure (Ωk k)} {X : ∀ k, Ωk k → E} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {Y : Ω → E}

/-- `E[f(X_k)] → E[f(Y)]` for every bounded continuous real function `f`. -/
@[expose] public def LawConv (Pk : ∀ k, Measure (Ωk k)) (X : ∀ k, Ωk k → E) (P : Measure Ω)
    (Y : Ω → E) : Prop :=
  ∀ f : E → ℝ, Continuous f → (∃ B, ∀ x, |f x| ≤ B) →
    Tendsto (fun k => ∫ ω, f (X k ω) ∂Pk k) atTop (𝓝 (∫ ω, f (Y ω) ∂P))

/-- Convergence in distribution gives `LawConv`. -/
public theorem LawConv.of_tendstoInDistribution [MeasurableSpace E] [OpensMeasurableSpace E]
    [∀ k, IsProbabilityMeasure (Pk k)] [IsProbabilityMeasure P]
    (h : TendstoInDistribution X atTop Y Pk P) : LawConv Pk X P Y := by
  intro f hf ⟨B, hB⟩
  have h' := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
    h.aemeasurable_limit).1 h
  exact h' (BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * B) fun x y => by
    rw [Real.dist_eq]
    have h1 := hB x
    have h2 := hB y
    simp only [ContinuousMap.coe_mk]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith)

/-- `LawConv` is preserved by continuous maps. -/
public theorem LawConv.comp {F : Type*} [TopologicalSpace F] (h : LawConv Pk X P Y) {g : E → F}
    (hg : Continuous g) : LawConv Pk (fun k ω => g (X k ω)) P (fun ω => g (Y ω)) :=
  fun f hf ⟨B, hB⟩ => h (f ∘ g) (hf.comp hg) ⟨B, fun x => hB (g x)⟩

/-- `LawConv` is preserved by almost sure equality. -/
public theorem LawConv.congr_ae (h : LawConv Pk X P Y) {X' : ∀ k, Ωk k → E} {Y' : Ω → E}
    (hX : ∀ k, X k =ᵐ[Pk k] X' k) (hY : Y =ᵐ[P] Y') : LawConv Pk X' P Y' := by
  intro f hf hB
  have h1 : ∀ k, ∫ ω, f (X k ω) ∂Pk k = ∫ ω, f (X' k ω) ∂Pk k := fun k =>
    integral_congr_ae ((hX k).mono fun ω hω => congrArg f hω)
  have h2 : ∫ ω, f (Y ω) ∂P = ∫ ω, f (Y' ω) ∂P :=
    integral_congr_ae (hY.mono fun ω hω => congrArg f hω)
  simpa only [h1, h2] using h f hf hB

/-- For `f ≥ 0`, `ofReal (∫ f) ≤ ∫⁻ ofReal f`. -/
public theorem ofReal_integral_le_lintegral {W : Type*} [MeasurableSpace W] {Q : Measure W}
    {f : W → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂Q) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂Q := by
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm f).trans (le_of_eq ?_)
  congr 1
  funext x
  rw [Real.enorm_eq_ofReal (hf x)]

/-- A bounded continuous function of an a.e. measurable variable is integrable, and the lower
integral of its `ofReal` is the `ofReal` of its integral. -/
public theorem lintegral_ofReal_eq_of_bdd {W : Type*} [MeasurableSpace W] {Q : Measure W}
    [IsFiniteMeasure Q] {V : W → E} [MeasurableSpace E] [OpensMeasurableSpace E]
    (hV : AEMeasurable V Q) {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (f (V ω)) ∂Q = ENNReal.ofReal (∫ ω, f (V ω) ∂Q) := by
  have hi : Integrable (fun ω => f (V ω)) Q :=
    Integrable.of_bound (hf.measurable.comp_aemeasurable hV).aestronglyMeasurable B
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB _)
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => hf0 _)).symm

/-- **Fatou's lemma in law.** For continuous `f ≥ 0`, if `E[f(X_k)] ≤ B` for large `k`, then
`E[f(Y)] ≤ B`. -/
public theorem LawConv.lintegral_le [MeasurableSpace E] [OpensMeasurableSpace E]
    [IsFiniteMeasure P] (h : LawConv Pk X P Y) (hY : AEMeasurable Y P) {f : E → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {B : ℝ≥0∞}
    (hB : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal (f (X k ω)) ∂Pk k ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (f (Y ω)) ∂P ≤ B := by
  set fn : ℕ → E → ℝ := fun n x => min (f x) n
  have hfn : ∀ n, Continuous (fn n) := fun n => hf.min continuous_const
  have hfn0 : ∀ n x, 0 ≤ fn n x := fun n x => le_min (hf0 x) (Nat.cast_nonneg n)
  have hfnB : ∀ n x, |fn n x| ≤ n := fun n x => by
    rw [abs_of_nonneg (hfn0 n x)]
    exact min_le_right _ _
  -- each truncation
  have htr : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (fn n (Y ω)) ∂P ≤ B := by
    intro n
    rw [lintegral_ofReal_eq_of_bdd hY (hfn n) (hfn0 n) (hfnB n)]
    have hlim := ENNReal.tendsto_ofReal (h (fn n) (hfn n) ⟨n, hfnB n⟩)
    refine le_of_tendsto hlim (hB.mono fun k hk => ?_)
    refine (ofReal_integral_le_lintegral (fun ω => hfn0 n (X k ω))).trans (le_trans ?_ hk)
    exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  -- monotone convergence
  have hsup : ∀ x, ENNReal.ofReal (f x) = ⨆ n : ℕ, ENNReal.ofReal (fn n x) := by
    intro x
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (f x)
    refine le_iSup_of_le n (le_of_eq ?_)
    simp only [fn, min_eq_left hn]
  simp_rw [hsup]
  rw [lintegral_iSup' (f := fun n ω => ENNReal.ofReal (fn n (Y ω)))
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable
    ((hfn n).measurable.comp_aemeasurable hY)) (Eventually.of_forall fun ω n m hnm =>
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hnm)))]
  exact iSup_le htr

end LawConv

section Real

variable {Ωk : ℕ → Type*} [∀ k, MeasurableSpace (Ωk k)] {Pk : ∀ k, Measure (Ωk k)}
  {X : ∀ k, Ωk k → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

/-- The bump `1` on `[a, b]`, `0` outside `(a - ε, b + ε)`. -/
public noncomputable def bumpIcc (a b ε g : ℝ) : ℝ :=
  max 0 (min 1 (min ((g - (a - ε)) / ε) ((b + ε - g) / ε)))

public theorem continuous_bumpIcc (a b ε : ℝ) : Continuous (bumpIcc a b ε) := by
  unfold bumpIcc
  fun_prop

public theorem bumpIcc_nonneg (a b ε g : ℝ) : 0 ≤ bumpIcc a b ε g := le_max_left _ _

public theorem bumpIcc_le_one (a b ε g : ℝ) : bumpIcc a b ε g ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- **Upper bounds on closed intervals pass to the limit.** If `P_k[X_k ∈ [a-ε, b+ε]] ≤ B` for
large `k`, then `P[Y ∈ [a, b]] ≤ B`. -/
public theorem LawConv.measure_Icc_le [IsFiniteMeasure P] (h : LawConv Pk X P Y)
    (hY : AEMeasurable Y P) {a b ε : ℝ} (hε : 0 < ε) {B : ℝ≥0∞}
    (hB : ∀ᶠ k in atTop, Pk k {ω | X k ω ∈ Icc (a - ε) (b + ε)} ≤ B) :
    P {ω | Y ω ∈ Icc a b} ≤ B := by
  have hone : ∀ g ∈ Icc a b, bumpIcc a b ε g = 1 := by
    intro g hg
    unfold bumpIcc
    have h1 : 1 ≤ (g - (a - ε)) / ε := by rw [le_div_iff₀ hε]; linarith [hg.1]
    have h2 : 1 ≤ (b + ε - g) / ε := by rw [le_div_iff₀ hε]; linarith [hg.2]
    rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
  have hzero : ∀ g ∉ Icc (a - ε) (b + ε), bumpIcc a b ε g = 0 := by
    intro g hg
    unfold bumpIcc
    refine max_eq_left (min_le_of_right_le ?_)
    rcases not_and_or.1 hg with hg | hg
    · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hg])
        hε.le)
    · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 hg])
        hε.le)
  have hlim : ∫⁻ ω, ENNReal.ofReal (bumpIcc a b ε (Y ω)) ∂P ≤ B := by
    refine h.lintegral_le hY (continuous_bumpIcc a b ε) (bumpIcc_nonneg a b ε) (hB.mono
      fun k hk => le_trans ?_ hk)
    refine (lintegral_mono fun ω => ?_).trans (lintegral_indicator_one_le _)
    by_cases hω : X k ω ∈ Icc (a - ε) (b + ε)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | X k ω ∈ Icc (a - ε) (b + ε)} from hω)]
      simpa using bumpIcc_le_one a b ε (X k ω)
    · rw [hzero _ hω]
      simp
  refine le_trans ?_ hlim
  have hm := mul_meas_ge_le_lintegral₀ (μ := P) (ENNReal.measurable_ofReal.comp_aemeasurable
    ((continuous_bumpIcc a b ε).measurable.comp_aemeasurable hY)) 1
  rw [one_mul] at hm
  refine le_trans (measure_mono fun ω (hω : Y ω ∈ Icc a b) => ?_) hm
  show 1 ≤ ENNReal.ofReal (bumpIcc a b ε (Y ω))
  rw [hone _ hω, ENNReal.ofReal_one]

/-- The bump `1` on `[c, ∞)`, `0` on `(-∞, c - λ]`. -/
public noncomputable def bumpIci (c lam g : ℝ) : ℝ := max 0 (min 1 ((g - (c - lam)) / lam))

/-- **Lower bounds on closed half-lines pass to the limit.** If `a ≤ P_k[X_k ≥ c]` for large `k`,
then `a ≤ P[Y ≥ c - λ]`. -/
public theorem LawConv.le_measure_Ici [IsFiniteMeasure P] (h : LawConv Pk X P Y)
    (hX : ∀ k, AEMeasurable (X k) (Pk k)) [∀ k, IsFiniteMeasure (Pk k)]
    (hY : AEMeasurable Y P) {c lam : ℝ} (hlam : 0 < lam) {a : ℝ≥0∞}
    (ha : ∀ᶠ k in atTop, a ≤ Pk k {ω | c ≤ X k ω}) :
    a ≤ P {ω | c - lam ≤ Y ω} := by
  have hc : Continuous (bumpIci c lam) := by
    unfold bumpIci
    fun_prop
  have h0 : ∀ g, 0 ≤ bumpIci c lam g := fun g => le_max_left _ _
  have h1 : ∀ g, bumpIci c lam g ≤ 1 := fun g => max_le zero_le_one (min_le_left _ _)
  have hB : ∀ g, |bumpIci c lam g| ≤ 1 := fun g => by rw [abs_of_nonneg (h0 g)]; exact h1 g
  have hone : ∀ g, c ≤ g → bumpIci c lam g = 1 := by
    intro g hg
    unfold bumpIci
    have : 1 ≤ (g - (c - lam)) / lam := by rw [le_div_iff₀ hlam]; linarith
    rw [min_eq_left this, max_eq_right zero_le_one]
  have hzero : ∀ g, g < c - lam → bumpIci c lam g = 0 := by
    intro g hg
    unfold bumpIci
    exact max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hlam.le))
  -- the prelimit
  have hpre : ∀ᶠ k in atTop, a ≤ ENNReal.ofReal (∫ ω, bumpIci c lam (X k ω) ∂Pk k) := by
    filter_upwards [ha] with k hk
    rw [← lintegral_ofReal_eq_of_bdd (hX k) hc h0 hB]
    refine hk.trans ?_
    have hm := mul_meas_ge_le_lintegral₀ (μ := Pk k) (ENNReal.measurable_ofReal.comp_aemeasurable
      (hc.measurable.comp_aemeasurable (hX k))) 1
    rw [one_mul] at hm
    refine le_trans (measure_mono fun ω (hω : c ≤ X k ω) => ?_) hm
    show 1 ≤ ENNReal.ofReal (bumpIci c lam (X k ω))
    rw [hone _ hω, ENNReal.ofReal_one]
  have hlim := ENNReal.tendsto_ofReal (h (bumpIci c lam) hc ⟨1, hB⟩)
  refine (ge_of_tendsto hlim hpre).trans ?_
  rw [← lintegral_ofReal_eq_of_bdd hY hc h0 hB]
  refine (lintegral_mono fun ω => ?_).trans (lintegral_indicator_one_le {ω | c - lam ≤ Y ω})
  by_cases hω : c - lam ≤ Y ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | c - lam ≤ Y ω} from hω)]
    simpa using h1 (Y ω)
  · rw [hzero _ (not_le.1 hω)]
    simp

end Real

/-- **Pointwise limits of concave functions are concave.** -/
public theorem concaveOn_of_tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ k, ConcaveOn ℝ univ (f k)) (hg : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    ConcaveOn ℝ univ g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto' (((hg x).const_smul a).add ((hg y).const_smul b))
    (hg (a • x + b • y)) fun k => (hf k).2 (mem_univ x) (mem_univ y) ha hb hab

/-- The tail `P[E ≥ u] = e^{-u_+}` of the exponential law of mean one. -/
public noncomputable def expTail (u : ℝ) : ℝ := Real.exp (-max u 0)

public theorem continuous_expTail : Continuous expTail := by
  unfold expTail
  fun_prop

public theorem expTail_pos (u : ℝ) : 0 < expTail u := Real.exp_pos _

public theorem expTail_le_one (u : ℝ) : expTail u ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right _ _))

/-- `Exp(1)[u, ∞) = e^{-u_+}`. -/
public theorem expMeasure_Ici_eq (u : ℝ) :
    expMeasure 1 (Ici u) = ENNReal.ofReal (expTail u) := by
  rcases le_or_gt 0 u with hu | hu
  · rw [expTail, max_eq_left hu, ← Tails.expMeasure_Ici_real hu, ofReal_measureReal]
  · rw [expTail, max_eq_right hu.le, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
    refine le_antisymm prob_le_one ?_
    rw [← Tails.expMeasure_Ici_zero]
    exact measure_mono (Ici_subset_Ici.2 hu.le)

/-- `(P ⊗ Exp(1))[Y + E ≥ z] = E[e^{-(z - Y)_+}]` for measurable `Y`. -/
public theorem tailG_eq_integral {W : Type} [MeasurableSpace W] {Q : Measure W}
    [IsProbabilityMeasure Q] {V : W → ℝ} (hV : Measurable V) (z : ℝ) :
    Tails.tailG Q V z = ∫ ω, expTail (z - V ω) ∂Q := by
  unfold Tails.tailG
  have hS : MeasurableSet {q : W × ℝ | z ≤ V q.1 + q.2} :=
    measurableSet_le measurable_const ((hV.comp measurable_fst).add measurable_snd)
  rw [Measure.prod_apply hS]
  have hsec : ∀ ω, Prod.mk ω ⁻¹' {q : W × ℝ | z ≤ V q.1 + q.2} = Ici (z - V ω) := by
    intro ω
    ext e
    simp only [mem_preimage, mem_ofPred_eq, mem_Ici]
    constructor <;> intro h <;> linarith
  simp_rw [hsec, expMeasure_Ici_eq]
  have hm : Measurable fun ω => expTail (z - V ω) :=
    continuous_expTail.measurable.comp (measurable_const.sub hV)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => (expTail_pos _).le)
    hm.aestronglyMeasurable]

end KPZ.SHF.Transfer
