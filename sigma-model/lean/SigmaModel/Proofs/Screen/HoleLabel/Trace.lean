module

public import SigmaModel.Statements.Screen.Hole
public import SigmaModel.Statements.Bg.Forms.CostSmooth
public import SigmaModel.Statements.FormCalc.CostForms
import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
import SigmaModel.Proofs.Bg.Laws.Tower.Fubini
import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The trace weight for `ScreenHoleLabelEnergy`

L5850–L5854 and L5869–L5874. The weighted fibre law is an exponential law, and
the trace bound controls the integral of two trace weights by Cauchy–Schwarz.
-/

public section

open MeasureTheory
open scoped ENNReal ENat NNReal

namespace SigmaModel.ScreenHoleLabelEnergy

open Bg FormCalc

variable {n t w : ℕ}

theorem log_pos (r₀ h : ℝ) : 1 ≤ screenLog r₀ h :=
  le_add_of_nonneg_right (le_max_left _ _)

/-- The coefficient of a trace at the scale-dependent comparison radius. -/
@[expose] noncomputable def traceWeight (L i : ℕ) (β B : ℝ) (a : Site t w)
    (q : Config (Site t w) n) : ℝ :=
  β * traceRatio β ((L : ℝ) ^ i / B) a (L ^ i) q

theorem square_anchor (a : Site t w) {h : ℕ} (hh : 0 < h) : a ∈ square a h := by
  refine Finset.mem_image.mpr ⟨(0, 0), ?_, by simp⟩
  simp [hh]

/-- The normalization of the trace weight is included in the smooth potential. -/
theorem trace_potential (hSmooth : CostSmooth.Stmt) (hn : 3 ≤ n) {β d : ℝ}
    (hβ : 0 < β) (hd : 0 < d) (b : Site t w) (h : ℕ) (hh : 0 < h)
    (X P : Finset (Site t w)) (hPX : P ⊆ X)
    (hP : exteriorNeighbours (square b h) ⊆ (P : Set (Site t w))) :
    ∃ f : (X → Amb n) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧
      (∀ u v, (∀ x : X, (x : Site t w) ∈ P → u x = v x) → f u = f v) ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ u, f (fun x => g (u x)) = f u) ∧
      ∀ η : Config (Site t w) n,
        β * traceRatio β d b h η = Real.exp (-f (fun x : X => (η x : Amb n))) := by
  have hne : (square b h).Nonempty := ⟨b, square_anchor b hh⟩
  obtain ⟨K, hK, hloc, hval, hinv⟩ :=
    hSmooth n t w hn β (β / d ^ 2) hβ (by positivity) (square b h) X hne
      (fun _ hx => hPX (hP hx))
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨fun u => K u - Real.log (β / ((n : ℝ) - 1)), hK.sub contDiff_const, ?_, ?_, ?_⟩
  · intro u v huv
    simp only [hloc u v fun x hx => huv x (hP hx)]
  · intro g u
    simp only [hinv g u]
  · intro η
    dsimp only
    rw [traceRatio, ← hval η, neg_sub, Real.exp_sub, Real.exp_log (by positivity), Real.exp_neg]
    field_simp

theorem weightedLaw_scoreLaw (hn : 0 < n) {β : ℝ} (X : Finset (Site t w))
    (η : Config (Site t w) n) (W : Config (Site t w) n → ℝ) (f : (X → Amb n) → ℝ)
    (hf : Continuous f)
    (hW : ∀ q : Config X n, W (glue X q η) = Real.exp (-f (ambient q))) :
    ∃ d : ℝ, screenWeightedLaw β X η W =
      scoreLaw β (bondCount (Subtype.val : X → Site t w)) (exteriorField X η)
        (fun u => d + f u) := by
  obtain ⟨d, hd⟩ := (LawInstances.proof n t w hn β).1 X η
  refine ⟨d, ?_⟩
  unfold screenWeightedLaw scoreLaw
  simp_rw [hW]
  rw [hd f hf]
  congr 1
  funext u
  ring

/-- Tilting a conditional law and then averaging uses the original trace-weighted test. -/
theorem integral_weighted (hn : 0 < n) {β : ℝ} (X : Finset (Site t w))
    (W G : Config (Site t w) n → ℝ) (hW : Measurable W) (hW₀ : ∀ q, 0 ≤ W q)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) (hWG : Integrable (fun q => W q * G q) μ) :
    let H := fun η => ∫ q, G (glue X q η) ∂screenWeightedLaw β X η W
    Integrable H μ ∧ (∫ η, H η ∂μ) = ∫ q, W q * G q ∂μ := by
  intro H
  have he (η : Config (Site t w) n) :
      H η = ∫ q, W (glue X q η) * G (glue X q η) ∂condLaw β X η := by
    unfold H screenWeightedLaw
    let f : Config X n → ℝ≥0 := fun q => Real.toNNReal (W (glue X q η))
    change (∫ q, G (glue X q η) ∂(condLaw β X η).withDensity (fun q => (f q : ℝ≥0∞))) = _
    have hf : Measurable f := (hW.comp (continuous_glue X η).measurable).real_toNNReal
    refine (integral_withDensity_eq_integral_smul (μ := condLaw β X η) hf _).trans ?_
    exact integral_congr_ae (.of_forall fun q => by
      simp [NNReal.smul_def, f, Real.coe_toNNReal _ (hW₀ (glue X q η)), smul_eq_mul])
  rw [funext he]
  exact (CondLawFubini.proof n t w hn β μ X hμ ℝ _ hWG).2

theorem traceWeight_bounds (hTrace : TraceRatioBounds.Stmt) (hn : 3 ≤ n) {β : ℝ}
    (hβ : 0 < β) {L : ℕ} (hL : 2 ≤ L) (i : ℕ) {B : ℝ} (hB : 1 ≤ B) (a : Site t w) :
    Measurable (traceWeight (n := n) L i β B a) ∧
      ∀ q : Config (Site t w) n, 0 ≤ traceWeight L i β B a q ∧ traceWeight L i β B a q ≤ β := by
  have hL' : 0 < L := by omega
  have hL'' : (0 : ℝ) < L := by exact_mod_cast hL'
  obtain ⟨hm, hb, _⟩ := (hTrace n t w (by omega) β hβ a (L ^ i) (pow_pos hL' _)).1
    ((L : ℝ) ^ i / B) (by positivity)
  exact ⟨measurable_const.mul hm, fun q => ⟨mul_nonneg hβ.le (hb q).1,
    mul_le_of_le_one_right hβ.le (hb q).2⟩⟩

private theorem squared_norm (f : Config (Site t w) n → ℝ) {μ : Measure (Config (Site t w) n)}
    (hf : MemLp f 2 μ) (hf₀ : ∀ q, 0 ≤ f q) :
    (eLpNorm f 2 μ ^ 2).toReal = ∫ q, f q ^ 2 ∂μ := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hI : 0 ≤ ∫ q, f q ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [ENNReal.toReal_pow, h]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hf₀ _)]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  simpa only [Real.rpow_two] using Real.sq_sqrt hI

/-- Second moment estimate for any tile included in the trace bound. -/
theorem trace_moment (hTrace : TraceRatioBounds.Stmt) (hn : 3 ≤ n)
    {β : ℝ} (hβ : 0 < β) {L J i : ℕ} (hL : 2 ≤ L) (hi : i ≤ J)
    {B : ℕ → ℝ} (hB : 1 ≤ B i) (X : Finset (Site t w)) (a : Site t w)
    (hQ : square a (L ^ i) ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hT : screenTraceBound L (L ^ J) J β B X μ < ⊤) :
    let W := traceWeight L i β (B i) a
    let b := screenLog (L ^ J : ℕ) ((L : ℝ) ^ i)
    MemLp W 2 μ ∧
      (∫ q, W q ^ 2 ∂μ) ≤ (screenTraceBound L (L ^ J) J β B X μ).toReal * b ^ 2 := by
  intro W b
  obtain ⟨hm, hb⟩ := traceWeight_bounds hTrace hn hβ hL i hB a
  have hW : MemLp W 2 μ := memLp_of_bounded (.of_forall hb) hm.aestronglyMeasurable 2
  have hb₀ : 0 < b := lt_of_lt_of_le zero_lt_one (log_pos ..)
  let U := screenTraceTest (n := n) L (L ^ J) i β (B i) a
  have hu : U = fun q => (1 / b) * W q := by
    funext q
    change W q / b = (1 / b) * W q
    ring
  have huLp : MemLp U 2 μ := hu ▸ hW.const_mul (1 / b)
  have hu₀ (q) : 0 ≤ U q := by rw [hu]; exact mul_nonneg (by positivity) (hb q).1
  have hL' : 0 < L := by omega
  let a' : X := ⟨a, hQ (square_anchor a (pow_pos hL' i))⟩
  have hle : eLpNorm U 2 μ ^ 2 ≤ screenTraceBound L (L ^ J) J β B X μ := by
    unfold screenTraceBound
    refine le_sup_of_le_right ?_
    exact (le_iSup (fun j : {j : ℕ // j ≤ J} => ⨆ a : {a : X //
      square (a : Site t w) (L ^ (j : ℕ)) ⊆ X},
      eLpNorm (screenTraceTest L (L ^ J) j β (B j) (a : Site t w)) 2 μ ^ 2)
      ⟨i, hi⟩).trans' (le_iSup_of_le ⟨a', hQ⟩ le_rfl)
  have hI := ENNReal.toReal_mono hT.ne hle
  rw [squared_norm U huLp hu₀] at hI
  have he (q) : W q ^ 2 = b ^ 2 * U q ^ 2 := by
    rw [hu]
    field_simp
  refine ⟨hW, ?_⟩
  calc
    (∫ q, W q ^ 2 ∂μ) = b ^ 2 * (∫ q, U q ^ 2 ∂μ) := by
      simp_rw [he, integral_const_mul]
    _ ≤ _ := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hI (sq_nonneg b)

/-- Cauchy–Schwarz for two traces in the same trace bound. -/
theorem trace_product {β : ℝ} (hTrace : TraceRatioBounds.Stmt) (hn : 3 ≤ n)
    (hβ : 0 < β) {L J i j : ℕ} (hL : 2 ≤ L) (hi : i ≤ J) (hj : j ≤ J)
    {B : ℕ → ℝ} (hBi : 1 ≤ B i) (hBj : 1 ≤ B j)
    (X : Finset (Site t w)) (a b : Site t w)
    (ha : square a (L ^ i) ⊆ X) (hb : square b (L ^ j) ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hT : screenTraceBound L (L ^ J) J β B X μ < ⊤) :
    let U := traceWeight L i β (B i) a
    let W := traceWeight L j β (B j) b
    let d := screenLog (L ^ J : ℕ) ((L : ℝ) ^ i)
    let e := screenLog (L ^ J : ℕ) ((L : ℝ) ^ j)
    let T := (screenTraceBound L (L ^ J) J β B X μ).toReal
    Integrable (fun q => W q * U q) μ ∧ (∫ q, W q * U q ∂μ) ≤ T * d * e := by
  intro U W d e T
  obtain ⟨hu, hui⟩ := trace_moment hTrace hn hβ hL hi hBi X a ha μ hT
  obtain ⟨hw, hwi⟩ := trace_moment hTrace hn hβ hL hj hBj X b hb μ hT
  obtain ⟨hmu, hbu⟩ := traceWeight_bounds (n := n) hTrace hn hβ hL i hBi a
  obtain ⟨hmw, hbw⟩ := traceWeight_bounds (n := n) hTrace hn hβ hL j hBj b
  refine ⟨Integrable.of_bound (hmw.mul hmu).aestronglyMeasurable (β ^ 2) (.of_forall ?_), ?_⟩
  · intro q
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hbw q).1 (hbu q).1), pow_two]
    exact mul_le_mul (hbw q).2 (hbu q).2 (hbu q).1 hβ.le
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun q => (hbw q).1) (.of_forall fun q => (hbu q).1)
    (by simpa using hw : MemLp W (ENNReal.ofReal 2) μ)
    (by simpa using hu : MemLp U (ENNReal.ofReal 2) μ)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hTd : √(T * d ^ 2) = √T * d := by
    rw [Real.sqrt_mul' T (sq_nonneg d), Real.sqrt_sq (log_pos .. |>.trans' zero_le_one)]
  have hTe : √(T * e ^ 2) = √T * e := by
    rw [Real.sqrt_mul' T (sq_nonneg e), Real.sqrt_sq (log_pos .. |>.trans' zero_le_one)]
  refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hwi) (Real.sqrt_le_sqrt hui)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [hTd, hTe, show √T * e * (√T * d) = (√T) ^ 2 * d * e by ring,
    Real.sq_sqrt ENNReal.toReal_nonneg]

theorem cond_probability (hn : 0 < n) (β : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) : IsProbabilityMeasure (condLaw β X η) := by
  obtain ⟨κ, hκ, he⟩ := CondLawKernel.proof n t w hn β X
  rw [← he η]
  infer_instance

theorem weighted_finite (hn : 0 < n) {β M : ℝ} (X : Finset (Site t w))
    (η : Config (Site t w) n) (W : Config (Site t w) n → ℝ) (hW : ∀ q, W q ≤ M) :
    IsFiniteMeasure (screenWeightedLaw β X η W) := by
  let := cond_probability hn β X η
  constructor
  rw [screenWeightedLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (lintegral_mono (fun q => ENNReal.ofReal_le_ofReal (hW (glue X q η)))).trans_lt
    (by simp : (∫⁻ _ : Config X n, ENNReal.ofReal M ∂condLaw β X η) < ⊤)

/-- Integrating the fibre mass recovers the mean trace weight. -/
theorem weighted_mass (hn : 0 < n) {β M : ℝ} (X : Finset (Site t w))
    (W : Config (Site t w) n → ℝ) (hW : Measurable W)
    (hW₀ : ∀ q, 0 ≤ W q) (hW₁ : ∀ q, W q ≤ M)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) :
    let H := fun η => ((screenWeightedLaw β X η W) Set.univ).toReal
    Integrable H μ ∧ (∫ η, H η ∂μ) = ∫ q, W q ∂μ := by
  intro H
  have hi : Integrable W μ := Integrable.of_bound hW.aestronglyMeasurable M
    (.of_forall fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hW₀ q)]; exact hW₁ q)
  obtain ⟨hi', he⟩ := integral_weighted hn X W (fun _ => 1) hW hW₀ μ hμ
    (by simpa only [mul_one] using hi)
  have h : H = fun η => ∫ q : Config X n, (1 : ℝ) ∂screenWeightedLaw β X η W := by
    funext η
    simp [H, integral_const, Measure.real]
  rw [h]
  exact ⟨hi', by simpa only [mul_one] using he⟩

end SigmaModel.ScreenHoleLabelEnergy
