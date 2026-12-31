module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.Foundations.GammaTwo.Kernel
import Phi44Eps.Proofs.S20.Diagram.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The integrand of the diagram as a weight (Lemma 20.12)

Paper `paper/phi44eps.tex`, lines 9135–9157. All integrands of the proof are bounded by the integrand `dom α` of `I(1/2)`. `exists_dom_bounds`: its integral is bounded, and the part where one of the three momenta is at most
`b` is at most `C b`, for every `b > 0` (e.lower.smallp). This follows from `DiagramIntegral.Stmt` by scaling and by the symmetry under permutations of the momenta.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.LowerConst

/-- The integrand of `I(1/2)`. -/
@[expose] noncomputable def dom (α : ℝ) (p : Space × Space) : ℝ := diagramIntegrand α (1 / 2) p

theorem alpha_mem {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) : alphaExp ε ∈ Icc (3 / 2 : ℝ) (8 / 5) := by
  unfold alphaExp; constructor <;> linarith

theorem ae_norm_pos : ∀ᵐ p : Space × Space, 0 < ‖p.1‖ ∧ 0 < ‖p.2‖ ∧ 0 < ‖p.1 + p.2‖ := GammaTwo.ae_pos

theorem norm_third (p : Space × Space) : ‖-p.1 - p.2‖ = ‖p.1 + p.2‖ := by rw [← neg_add', norm_neg]

theorem measurable_diagramIntegrand (α s : ℝ) : Measurable (diagramIntegrand α s) := by unfold diagramIntegrand; fun_prop

theorem diagramIntegrand_nonneg (α s : ℝ) (p : Space × Space) : 0 ≤ diagramIntegrand α s p := by unfold diagramIntegrand; positivity

theorem dom_nonneg (α : ℝ) (p : Space × Space) : 0 ≤ dom α p := diagramIntegrand_nonneg _ _ p

theorem measurable_dom (α : ℝ) : Measurable (dom α) := measurable_diagramIntegrand _ _

theorem diagramIntegrand_scale {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (p : Space × Space) :
    diagramIntegrand α s p = s ^ 3 * diagramIntegrand α 1 (s ^ α⁻¹ • p) := by
  have hc : 0 < s ^ α⁻¹ := Real.rpow_pos_of_pos hs _
  have h (v : Space) : ‖s ^ α⁻¹ • v‖ ^ α = s * ‖v‖ ^ α := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, Real.mul_rpow hc.le (norm_nonneg _), ← Real.rpow_mul hs.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  have h3 : -(s ^ α⁻¹ • p.1) - s ^ α⁻¹ • p.2 = s ^ α⁻¹ • (-p.1 - p.2) := by rw [smul_sub, smul_neg]
  simp only [diagramIntegrand, Prod.smul_fst, Prod.smul_snd, h3, h]
  rw [show s * ‖p.1‖ ^ α * (s * ‖p.2‖ ^ α) * (s * ‖-p.1 - p.2‖ ^ α) = s ^ 3 * (‖p.1‖ ^ α * ‖p.2‖ ^ α * ‖-p.1 - p.2‖ ^ α) by ring, mul_div_assoc',
    mul_div_mul_left _ _ (by positivity)]
  congr 2
  ring

/-- Dilations of pairs of momenta. -/
theorem integral_pair_smul (f : Space × Space → ℝ) {c : ℝ} (hc : 0 < c) : ∫ p, f (c • p) = (c ^ 6)⁻¹ * ∫ p, f p := by
  have hvol : (volume : Measure (Space × Space)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have hd : Module.finrank ℝ (Space × Space) = 6 := by simp [Module.finrank_prod]
  rw [Measure.integral_comp_smul, hd, abs_of_pos (by positivity), smul_eq_mul]

theorem measurePreserving_cycle : MeasurePreserving (fun q : Space × Space => (q.2, -(q.1 + q.2))) := GammaTwo.measurePreserving_cycle

theorem diagramIntegrand_cycle (α s : ℝ) (q : Space × Space) : diagramIntegrand α s (q.2, -(q.1 + q.2)) = diagramIntegrand α s q := by
  simp only [diagramIntegrand, norm_third, norm_neg]
  rw [show -q.2 - -(q.1 + q.2) = q.1 by abel]
  congr 1
  · congr 1; ring
  · ring

/-- Cyclic permutations of the three momenta. -/
theorem integral_cycle {f : Space × Space → ℝ} (hf : Measurable f) : ∫ q : Space × Space, f (q.2, -(q.1 + q.2)) = ∫ q, f q := by
  have h := integral_map (μ := (volume : Measure (Space × Space))) (f := f) measurePreserving_cycle.measurable.aemeasurable
    (by rw [measurePreserving_cycle.map_eq]; exact hf.aestronglyMeasurable)
  rw [measurePreserving_cycle.map_eq] at h
  exact h.symm

private theorem measurableSet_first (b : ℝ) : MeasurableSet {p : Space × Space | ‖p.1‖ ≤ b} := measurableSet_le (by fun_prop) measurable_const
private theorem measurableSet_second (b : ℝ) : MeasurableSet {p : Space × Space | ‖p.2‖ ≤ b} := measurableSet_le (by fun_prop) measurable_const
private theorem measurableSet_third (b : ℝ) : MeasurableSet {p : Space × Space | ‖p.1 + p.2‖ ≤ b} := measurableSet_le (by fun_prop) measurable_const

private theorem second_eq (α b : ℝ) : ∫ p in {p : Space × Space | ‖p.2‖ ≤ b}, dom α p = ∫ p in {p : Space × Space | ‖p.1‖ ≤ b}, dom α p := by
  rw [← integral_indicator (measurableSet_second b), ← integral_indicator (measurableSet_first b),
    ← integral_cycle ((measurable_dom α).indicator (measurableSet_first b))]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [indicator, mem_ofPred_eq, dom, diagramIntegrand_cycle]

private theorem third_eq (α b : ℝ) : ∫ p in {p : Space × Space | ‖p.1 + p.2‖ ≤ b}, dom α p = ∫ p in {p : Space × Space | ‖p.2‖ ≤ b}, dom α p := by
  rw [← integral_indicator (measurableSet_third b), ← integral_indicator (measurableSet_second b),
    ← integral_cycle ((measurable_dom α).indicator (measurableSet_second b))]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [indicator, mem_ofPred_eq, dom, diagramIntegrand_cycle, norm_neg]

/-- The bounds of the weight. -/
theorem exists_dom_bounds : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 5 → Integrable (dom (alphaExp ε)) ∧ ∫ p, dom (alphaExp ε) p ≤ C ∧
    ∀ b : ℝ, 0 < b → ∫ p in {p : Space × Space | ‖p.1‖ ≤ b}, dom (alphaExp ε) p ≤ C * b ∧ ∫ p in {p : Space × Space | ‖p.2‖ ≤ b}, dom (alphaExp ε) p ≤ C * b ∧
      ∫ p in {p : Space × Space | ‖p.1 + p.2‖ ≤ b}, dom (alphaExp ε) p ≤ C * b := by
  obtain ⟨C, hC, h⟩ := diagramIntegral
  set G : ℝ := |9 * gammaTwo / (4 * Real.pi ^ 4)| + C with hG
  have hG0 : 0 < G := by positivity
  have hπ := Real.pi_pos
  refine ⟨2 * (2 * G * (2 * Real.pi) ^ 6) + 8 * C, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h ε hε hε1
  obtain ⟨a1, a2⟩ := alpha_mem hε hε1
  set α := alphaExp ε
  have hα : 0 < α := by linarith
  obtain ⟨hi, hs⟩ := h1 (1 / 2) (by norm_num)
  have htot : ∫ p, dom α p ≤ 2 * G * (2 * Real.pi) ^ 6 := by
    have e1 : Phi44Eps.diagramIntegral α 1 ≤ G := by
      have := abs_le.1 h2
      have h4 := le_abs_self (9 * gammaTwo / (4 * Real.pi ^ 4))
      have : C * ε ≤ C := mul_le_of_le_one_right hC.le (by linarith)
      linarith
    have e2 : (1 / 2 : ℝ) ^ (3 - 6 / α) ≤ 2 := by
      have h5 : -1 ≤ 3 - 6 / α := by
        have : 6 / α ≤ 4 := by rw [div_le_iff₀ hα]; linarith
        linarith
      refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h5).trans_eq ?_
      rw [Real.rpow_neg_one]; norm_num
    have e3 : (∫ p, dom α p) / (2 * Real.pi) ^ 6 ≤ 2 * G := by
      change Phi44Eps.diagramIntegral α (1 / 2) ≤ _
      rw [hs]
      exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans (mul_le_mul_of_nonneg_right e2 hG0.le)
    rwa [div_le_iff₀ (by positivity)] at e3
  have hT : 0 ≤ 2 * G * (2 * Real.pi) ^ 6 := by positivity
  have hfirst (b : ℝ) (hb : 0 < b) : ∫ p in {p : Space × Space | ‖p.1‖ ≤ b}, dom α p ≤ (2 * (2 * G * (2 * Real.pi) ^ 6) + 8 * C) * b := by
    set c : ℝ := (1 / 2 : ℝ) ^ α⁻¹ with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    have hc2 : 1 / 2 ≤ c := by
      have h6 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) h6
      rwa [Real.rpow_one] at this
    rcases le_or_gt (c * b) 1 with hb1 | hb1
    · have e : ∫ p in {p : Space × Space | ‖p.1‖ ≤ b}, dom α p = 1 / 8 * ((c ^ 6)⁻¹ * ∫ p in {p : Space × Space | ‖p.1‖ ≤ c * b}, diagramIntegrand α 1 p) := by
        rw [← integral_indicator (measurableSet_first b), ← integral_indicator (measurableSet_first _), ← integral_pair_smul _ hc0, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun p => ?_)
        have hn : ‖(c • p).1‖ ≤ c * b ↔ ‖p.1‖ ≤ b := by
          rw [Prod.smul_fst, norm_smul, Real.norm_of_nonneg hc0.le, mul_le_mul_iff_right₀ hc0]
        by_cases hp : ‖p.1‖ ≤ b
        · simp only [indicator, mem_ofPred_eq, hn, hp, ite_true]
          rw [dom, diagramIntegrand_scale hα (by norm_num)]
          norm_num [hc]
        · simp only [indicator, mem_ofPred_eq, hn, hp, ite_false, mul_zero]
      have e2 := h3 (c * b) ⟨by positivity, hb1⟩
      have e3 : (c ^ 6)⁻¹ ≤ 64 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hc2 6)
      have e4 : C * (c * b) ≤ C * b := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hb.le hc1) hC.le
      rw [e]
      have e5 := mul_le_mul e3 (e2.trans e4) (setIntegral_nonneg (measurableSet_first _) fun p _ => diagramIntegrand_nonneg α 1 p) (by norm_num)
      have e6 := mul_nonneg hT hb.le
      linarith
    · have hb2 : 1 ≤ b := hb1.le.trans (mul_le_of_le_one_left hb.le hc1)
      have e1 := (setIntegral_le_integral (s := {p : Space × Space | ‖p.1‖ ≤ b}) hi (.of_forall fun p => diagramIntegrand_nonneg α _ p)).trans htot
      refine (show ∫ p in {p : Space × Space | ‖p.1‖ ≤ b}, dom α p ≤ _ from e1).trans ?_
      have := mul_le_mul_of_nonneg_left hb2 hT
      have := mul_nonneg hC.le hb.le
      nlinarith
  refine ⟨hi, htot.trans (by linarith), fun b hb => ⟨hfirst b hb, ?_, ?_⟩⟩
  · rw [second_eq]; exact hfirst b hb
  · rw [third_eq, second_eq]; exact hfirst b hb

end Phi44Eps.Proofs.LowerConst
