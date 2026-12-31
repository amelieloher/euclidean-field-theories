module

public import KPZ.Proofs.Sec06.Expansion.FreeLaw
import KPZ.Proofs.Sec06.Expansion.GaussianWindow
import KPZ.Proofs.Sec06.Expansion.LiftError
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.TorusMeasures.FreeTransfer
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Sanity
import Mathlib.MeasureTheory.Integral.Indicator

/-! Free Gaussian marginal estimates for comparing the finite-period recursion
with the plane, Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Foundations

/-- Product of the free lifted position laws at a common time. -/
@[expose] public noncomputable def freeTupleLaw (n : ℕ) (s : ℝ) : Measure (Fin n → Plane) :=
  Measure.pi (fun _ : Fin n => freePositionLaw s)

public theorem freeTupleLaw_probability {s : ℝ} (hs : 0 < s) (n : ℕ) :
    IsProbabilityMeasure (freeTupleLaw n s) := by
  let _ := freePositionLaw_probability hs
  unfold freeTupleLaw
  infer_instance

private theorem top_periodic {E : Type*} {n : ℕ} (f : (Fin n → Plane) → E) :
    IsPeriodicTest ⊤ f := by
  intro β hβ X
  have he : β = 0 := funext fun i => by
    change β i = 0
    simpa only [lattice_top, Set.mem_singleton_iff] using hβ i
  rw [he, add_zero]

private theorem bounded_integrable {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ X, |f X| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hC X))

private theorem freeTransfer_mul_const (l : ℝ≥0∞) {n : ℕ} (r t : ℝ)
    (c : ℝ) (f : (Fin n → Plane) → ℝ) :
    freeTransfer l r t (fun X => c * f X) = fun X => c * freeTransfer l r t f X := by
  funext Z
  by_cases h : r < t
  · rw [freeTransfer, freeTransfer, ite_eq_left h, ite_eq_left h, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => by ring)
  · rw [freeTransfer, freeTransfer, ite_eq_right h, ite_eq_right h]

private theorem planeL1_contract {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    {n : ℕ} {f g : (Fin n → Plane) → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hbf : ∀ X, |f X| ≤ 1) (hbg : ∀ X, |g X| ≤ 1) :
    (∫ Z, |freeTransfer ⊤ r t f Z - freeTransfer ⊤ r t g Z| ∂freeTupleLaw n t) ≤
      ∫ X, |f X - g X| ∂freeTupleLaw n r := by
  have ht := hr.trans_le hrt
  let _ := freeTupleLaw_probability ht n
  let b (X : Fin n → Plane) : ℝ := |f X - g X| / 2
  have hmb : Measurable b := (continuous_abs.measurable.comp (hf.sub hg)).div_const _
  have hbb (X : Fin n → Plane) : |b X| ≤ 1 := by
    rw [show b X = |f X - g X| / 2 from rfl, abs_div, abs_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_one₀ (by norm_num)).mpr ((abs_sub _ _).trans
      ((add_le_add (hbf X) (hbg X)).trans_eq (by norm_num)))
  have F := freePositionTransfer ⊤ le_top n r r t hr le_rfl hrt f hf (top_periodic f) hbf
  have G := freePositionTransfer ⊤ le_top n r r t hr le_rfl hrt g hg (top_periodic g) hbg
  have B := freePositionTransfer ⊤ le_top n r r t hr le_rfl hrt b hmb (top_periodic b) hbb
  have hp (Z : Fin n → Plane) :
      |freeTransfer ⊤ r t f Z - freeTransfer ⊤ r t g Z| ≤ 2 * freeTransfer ⊤ r t b Z := by
    let μ := Measure.pi (fun i : Fin n => bridge 0 t 0 (Z i))
    let _ (i : Fin n) : IsProbabilityMeasure (bridge 0 t 0 (Z i)) := inferInstance
    let p (X : Fin n → Path) : Fin n → Plane := fun i => X i r
    have hm : Measurable p := measurable_pi_iff.mpr fun i =>
      (ContinuousMap.measurable_eval r).comp (measurable_pi_apply i)
    rw [F.2.2.2.2.2.1 rfl Z, G.2.2.2.2.2.1 rfl Z, B.2.2.2.2.2.1 rfl Z]
    have hiF : Integrable (f ∘ p) μ := bounded_integrable (hf.comp hm) (fun X => hbf (p X))
    have hiG : Integrable (g ∘ p) μ := bounded_integrable (hg.comp hm) (fun X => hbg (p X))
    change |(∫ X, (f ∘ p) X ∂μ) - ∫ X, (g ∘ p) X ∂μ| ≤ 2 * ∫ X, b (p X) ∂μ
    rw [← integral_sub hiF hiG, ← integral_const_mul, ← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs, b, show ∀ x : ℝ, 2 * (x / 2) = x from fun x => by ring, Function.comp_apply]
      using norm_integral_le_integral_norm (μ := μ) (fun X => (f ∘ p) X - (g ∘ p) X)
  have he := B.2.2.2.2.1
  have hπ : projectPositions ⊤ (n := n) = id := by
    funext X
    funext i
    apply PiLp.ext
    intro j
    change X i j - (⊤ : ℝ≥0∞).toReal *
      (⌊X i j / (⊤ : ℝ≥0∞).toReal + 1 / 2⌋ : ℝ) = X i j
    rw [ENNReal.toReal_top, zero_mul, sub_zero]
  simp only [hπ, Measure.map_id] at he
  change (∫ Z, freeTransfer ⊤ r t b Z ∂freeTupleLaw n t) = ∫ X, b X ∂freeTupleLaw n r at he
  calc
    _ ≤ ∫ Z, 2 * freeTransfer ⊤ r t b Z ∂freeTupleLaw n t := by
      apply integral_mono _ _ hp
      · exact bounded_integrable
          (continuous_abs.measurable.comp (F.2.1.sub G.2.1)) (C := 2) (fun X => by
            rw [abs_abs]
            exact (abs_sub _ _).trans ((add_le_add (F.1 X) (G.1 X)).trans_eq (by norm_num)))
      · exact (bounded_integrable B.2.1 B.1).const_mul _
    _ = _ := by
      rw [integral_const_mul, he, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun X => by dsimp [b]; ring)

private theorem freeTransfer_unit_error {c C : ℝ} (_hc : 0 < c) (hC : 0 < C)
    (hcentral : ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {r t : ℝ}, 0 < r → r ≤ t →
      Real.sqrt t ≤ l.toReal → ∀ {n : ℕ} {f : (Fin n → Plane) → ℝ}, Measurable f →
      IsPeriodicTest l f → (∀ X, |f X| ≤ 1) → ∀ Z : Fin n → Plane,
      (∀ i, ‖Z i‖ ≤ l.toReal/4) →
      |freeTransfer l r t f Z - freeTransfer ⊤ r t f Z| ≤
        2 * n * C * Real.exp (-c * l.toReal ^ 2 / t))
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (hscale : Real.sqrt t ≤ l.toReal) {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : Measurable f)
    (hp : IsPeriodicTest l f) (hb : ∀ X, |f X| ≤ 1) :
    (∫ Z, |freeTransfer l r t f Z - freeTransfer ⊤ r t f Z| ∂freeTupleLaw n t) ≤
      (2*C+4) * n * Real.exp (-min c (1/64) * l.toReal ^ 2 / t) := by
  have ht := hr.trans_le hrt
  let Q := freeTupleLaw n t
  let _ : IsProbabilityMeasure Q := freeTupleLaw_probability ht n
  let R := l.toReal/4
  let S : Set (Fin n → Plane) := ⋃ i, {Z | R < ‖Z i‖}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (measurable_pi_apply i))
  have hQ : Q S ≤ ENNReal.ofReal (2 * n * Real.exp (-(R ^ 2) / (4*t))) := by
    let _ := freePositionLaw_probability ht
    apply sampledGaussian_exit Q (fun i => Function.eval i) (fun _ => t)
      (fun i => measurable_pi_apply i) (fun i => (measurePreserving_eval
        (μ := fun _ : Fin n => freePositionLaw t) i).map_eq)
      (by positivity) (fun _ => ⟨ht,le_rfl⟩)
  let A := 2 * n * C * Real.exp (-c * l.toReal ^ 2 / t)
  have hA : 0 ≤ A := by positivity
  have F := freePositionTransfer l hl n r r t hr le_rfl hrt f hf hp hb
  have G := freePositionTransfer ⊤ le_top n r r t hr le_rfl hrt f hf (top_periodic f) hb
  have hpw (X : Fin n → Plane) :
      |freeTransfer l r t f X - freeTransfer ⊤ r t f X| ≤ A + S.indicator (fun _ => 2) X := by
    by_cases h : X ∈ S
    · rw [indicator_of_mem h _]
      exact ((abs_sub _ _).trans ((add_le_add (F.1 X) (G.1 X)).trans_eq (by norm_num))).trans
        (le_add_of_nonneg_left hA)
    · rw [indicator_of_notMem h _, add_zero]
      exact hcentral hl hlt hr hrt hscale hf hp hb X (fun i => le_of_not_gt fun hh =>
        h (mem_iUnion.mpr ⟨i,hh⟩))
  have hi : Integrable (S.indicator (fun _ : Fin n → Plane => (2 : ℝ))) Q :=
    (integrable_const _).indicator hS
  have hreal : Q.real S ≤ 2 * n * Real.exp (-(R ^ 2) / (4*t)) := by
    have hp : 0 ≤ 2 * (n : ℝ) * Real.exp (-(R ^ 2) / (4*t)) := by positivity
    simpa only [measureReal_def, ENNReal.toReal_ofReal hp] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ
  change (∫ X, |freeTransfer l r t f X - freeTransfer ⊤ r t f X| ∂Q) ≤ _
  calc
    _ ≤ ∫ X, A + S.indicator (fun _ : Fin n → Plane => (2 : ℝ)) X ∂Q := by
      apply integral_mono _ ((integrable_const A).add hi) hpw
      exact bounded_integrable (continuous_abs.measurable.comp (F.2.1.sub G.2.1)) (C := 2)
        (fun X => by
          rw [abs_abs]
          exact (abs_sub _ _).trans ((add_le_add (F.1 X) (G.1 X)).trans_eq (by norm_num)))
    _ = A + 2 * Q.real S := by
      rw [integral_add (integrable_const A) hi, integral_const, probReal_univ, one_smul,
        integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm (Q.real S)]
    _ ≤ (2*C+4) * n * Real.exp (-min c (1/64) * l.toReal ^ 2 / t) := by
      have h₁ : Real.exp (-c * l.toReal ^ 2 / t) ≤ Real.exp (-min c (1/64) * l.toReal ^ 2 / t) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)) ht.le)
      have h₂ : Real.exp (-(R ^ 2) / (4*t)) ≤ Real.exp (-min c (1/64) * l.toReal ^ 2 / t) := by
        rw [show -(R ^ 2) / (4*t) = -(1/64) * l.toReal ^ 2 / t by dsimp [R]; ring]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (sq_nonneg _)) ht.le)
      dsimp only [A]
      linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2 * (n : ℝ) * C by positivity),
        mul_le_mul_of_nonneg_left (hreal.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Propagate the difference of two tests one free step backwards. The
additional error comes solely from changing the row from the plane to the torus. -/
public theorem freeTransfer_L1_comparison :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {r t : ℝ},
      0 < r → r ≤ t → Real.sqrt t ≤ l.toReal → ∀ {n : ℕ} {f g : (Fin n → Plane) → ℝ},
      Measurable f → Measurable g → IsPeriodicTest l f →
      ∀ U : ℝ, 0 < U → (∀ X, |f X| ≤ U) → (∀ X, |g X| ≤ U) →
      (∫ Z, |freeTransfer l r t f Z - freeTransfer ⊤ r t g Z| ∂freeTupleLaw n t) ≤
        (∫ X, |f X - g X| ∂freeTupleLaw n r) + C * n * U * Real.exp (-c * l.toReal ^ 2 / t) := by
  obtain ⟨c,C,hc,hC,hcentral⟩ := freeTransfer_central_error
  refine ⟨min c (1/64),2*C+4,lt_min hc (by norm_num),by positivity,?_⟩
  intro l hl hlt r t hr hrt hscale n f g hf hg hp U hU hbf hbg
  let f' (X : Fin n → Plane) := U⁻¹ * f X
  let g' (X : Fin n → Plane) := U⁻¹ * g X
  have hf' : Measurable f' := hf.const_mul _
  have hg' : Measurable g' := hg.const_mul _
  have hp' : IsPeriodicTest l f' := fun β hβ X => congrArg (U⁻¹ * ·) (hp β hβ X)
  have hb' (X) : |f' X| ≤ 1 := by
    dsimp only [f']
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hU.le), ← div_eq_inv_mul, div_le_one₀ hU]
    exact hbf X
  have hbg' (X) : |g' X| ≤ 1 := by
    dsimp only [g']
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hU.le), ← div_eq_inv_mul, div_le_one₀ hU]
    exact hbg X
  let Q := freeTupleLaw n t
  let _ : IsProbabilityMeasure Q := freeTupleLaw_probability (hr.trans_le hrt) n
  have H := freePositionTransfer l hl n r r t hr le_rfl hrt f' hf' hp' hb'
  have F := freePositionTransfer ⊤ le_top n r r t hr le_rfl hrt f' hf' (top_periodic f') hb'
  have G := freePositionTransfer ⊤ le_top n r r t hr le_rfl hrt g' hg' (top_periodic g') hbg'
  have hi {p q : (Fin n → Plane) → ℝ} (hpm : Measurable p) (hqm : Measurable q)
      (hpb : ∀ Z, |p Z| ≤ 1) (hqb : ∀ Z, |q Z| ≤ 1) : Integrable (fun Z => |p Z-q Z|) Q :=
    bounded_integrable (continuous_abs.measurable.comp (hpm.sub hqm)) (C := 2) (fun Z => by
      rw [abs_abs]
      exact (abs_sub _ _).trans ((add_le_add (hpb Z) (hqb Z)).trans_eq (by norm_num)))
  have he₁ := freeTransfer_unit_error hc hC hcentral hl hlt hr hrt hscale hf' hp' hb'
  have he₂ := planeL1_contract hr hrt hf' hg' hb' hbg'
  have he : (∫ Z, |freeTransfer l r t f' Z - freeTransfer ⊤ r t g' Z| ∂Q) ≤
      (∫ X, |f' X - g' X| ∂freeTupleLaw n r) +
        (2*C+4) * n * Real.exp (-min c (1/64) * l.toReal ^ 2 / t) := by
    refine (integral_mono (hi H.2.1 G.2.1 H.1 G.1)
      ((hi H.2.1 F.2.1 H.1 F.1).add (hi F.2.1 G.2.1 F.1 G.1)) (fun Z => ?_)).trans ?_
    · exact abs_sub_le _ _ _
    · rw [integral_add' (hi H.2.1 F.2.1 H.1 F.1) (hi F.2.1 G.2.1 F.1 G.1), add_comm]
      exact add_le_add he₂ he₁
  have hf_eq : f = fun X => U * f' X := by
    funext X
    dsimp only [f']
    rw [← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]
  have hg_eq : g = fun X => U * g' X := by
    funext X
    dsimp only [g']
    rw [← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]
  have hff : freeTransfer l r t f = fun Z => U * freeTransfer l r t f' Z :=
    (congrArg (freeTransfer l r t) hf_eq).trans (freeTransfer_mul_const l r t U f')
  have hgg : freeTransfer ⊤ r t g = fun Z => U * freeTransfer ⊤ r t g' Z :=
    (congrArg (freeTransfer ⊤ r t) hg_eq).trans (freeTransfer_mul_const ⊤ r t U g')
  rw [hff, hgg]
  have hright : (∫ X, |f X - g X| ∂freeTupleLaw n r) =
      U * ∫ X, |f' X - g' X| ∂freeTupleLaw n r := by
    conv_lhs => rw [hf_eq, hg_eq]
    simp_rw [← mul_sub, abs_mul, abs_of_nonneg hU.le, integral_const_mul]
  rw [hright]
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg hU.le, integral_const_mul]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left he hU.le
    _ = _ := by ring

end KPZ.Expansion
