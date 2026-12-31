module

public import Phi44Eps.Statements.S10.LatticeOperations
public import Phi44Eps.Statements.S10.Comparison
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.LateLaw.Configs
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.LatticeOperations.Pinned

/-!
# The norms of signed measures on configurations: linear bounds

Paper `paper/phi44eps.tex`, lines 3410–3420. The norm `‖μ‖` is a seminorm, it does not see translations, and an orthogonal map changes it by a constant factor. The same for `‖μ‖₁`, the integral of the weight against
the variation (`cOne`, and `dOne` for displacements).
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open KernelNorm LatticeOps

variable {m : ℕ}

/-! ### The form norm -/

private theorem form_add (μ ν : SignedMeasure (Fin m → Space)) (hm : 1 ≤ m) {a : Fin m → Space} {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) :
    configForm (μ + ν) q = configForm μ q + configForm ν q := by
  have ht := isTuple_unitTest hq ⟨0, hm⟩
  have hc := ht.continuous_tupleInt.measurable
  have hb := ht.abs_tupleInt_le
  rw [configForm_eq, configForm_eq, configForm_eq]
  exact VectorMeasure.integral_add_vectorMeasure (integrable_bdd μ hc hb) (integrable_bdd ν hc hb)

/-- A bound of the form gives a bound of the norm. -/
theorem configNorm_le_of_form {μ ν : SignedMeasure (Fin m → Space)} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ (a : Fin m → Space) (q : Fin m → Space → ℝ), (∀ i, IsUnitTest (a i) (q i)) → ‖configForm ν q‖ₑ ≤ c * ‖configForm μ q‖ₑ) : configNorm ν ≤ c * configNorm μ := by
  rw [configNorm_eq, configNorm_eq, ← lintegral_const_mul' _ _ hc]
  refine lintegral_mono fun a => ?_
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (testSup_le (K := fun a => c * testSup μ a) (fun a x => by rw [testSup_add]) (fun a q hq => (h a q hq).trans (mul_le_mul' le_rfl (le_testSup μ hq))) a)

theorem configNorm_congr {μ ν : SignedMeasure (Fin m → Space)}
    (h : ∀ (a : Fin m → Space) (q : Fin m → Space → ℝ), (∀ i, IsUnitTest (a i) (q i)) → configForm ν q = configForm μ q) : configNorm ν = configNorm μ := by
  refine le_antisymm ?_ ?_
  · simpa only [one_mul] using configNorm_le_of_form (c := 1) ENNReal.one_ne_top fun a q hq => by rw [h a q hq, one_mul]
  · simpa only [one_mul] using configNorm_le_of_form (c := 1) ENNReal.one_ne_top fun a q hq => by rw [h a q hq, one_mul]

theorem configNorm_add_le (hm : 1 ≤ m) (μ ν : SignedMeasure (Fin m → Space)) : configNorm (μ + ν) ≤ configNorm μ + configNorm ν := by
  have hw : Measurable fun a : Fin m → Space => weight a * testSup μ a := measurable_weight.mul (measurable_testSup hm μ)
  rw [configNorm_eq, configNorm_eq, configNorm_eq, ← lintegral_add_left hw]
  refine lintegral_mono fun a => ?_
  rw [← mul_add]
  refine mul_le_mul' le_rfl (testSup_le (K := fun a => testSup μ a + testSup ν a) (fun a x => by rw [testSup_add, testSup_add]) (fun a q hq => ?_) a)
  rw [form_add μ ν hm hq]
  exact (enorm_add_le _ _).trans (add_le_add (le_testSup μ hq) (le_testSup ν hq))

theorem configNorm_smul_le (c : ℝ) (μ : SignedMeasure (Fin m → Space)) : configNorm (c • μ) ≤ ‖c‖ₑ * configNorm μ := by
  refine configNorm_le_of_form enorm_ne_top fun a q hq => le_of_eq ?_
  rw [← enorm_mul]
  congr 1
  exact VectorMeasure.integral_smul_vectorMeasure _ _

theorem configNorm_neg (μ : SignedMeasure (Fin m → Space)) : configNorm (-μ) = configNorm μ := by
  have h (μ : SignedMeasure (Fin m → Space)) : configNorm (-μ) ≤ configNorm μ := by
    have := configNorm_smul_le (-1) μ
    rwa [show (-1 : ℝ) • μ = -μ from VectorMeasure.ext fun s _ => by simp, enorm_neg, enorm_one, one_mul] at this
  exact le_antisymm (h μ) (by simpa only [neg_neg] using h (-μ))

theorem configNorm_sub_le (hm : 1 ≤ m) (μ ν : SignedMeasure (Fin m → Space)) : configNorm (μ - ν) ≤ configNorm μ + configNorm ν := by
  rw [sub_eq_add_neg, ← configNorm_neg ν]
  exact configNorm_add_le hm _ _

theorem configNorm_sub_comm (μ ν : SignedMeasure (Fin m → Space)) : configNorm (μ - ν) = configNorm (ν - μ) := by rw [← configNorm_neg, neg_sub]

theorem configNorm_triangle (hm : 1 ≤ m) (μ ν ρ : SignedMeasure (Fin m → Space)) : configNorm (μ - ρ) ≤ configNorm (μ - ν) + configNorm (ν - ρ) := by
  rw [← sub_add_sub_cancel μ ν ρ]
  exact configNorm_add_le hm _ _

theorem configNorm_add_sub_le (hm : 1 ≤ m) (μ ν μ' ν' : SignedMeasure (Fin m → Space)) : configNorm ((μ + ν) - (μ' + ν')) ≤ configNorm (μ - μ') + configNorm (ν - ν') := by
  rw [add_sub_add_comm]
  exact configNorm_add_le hm _ _

theorem configNorm_sub_sub_le (hm : 1 ≤ m) (μ ν μ' ν' : SignedMeasure (Fin m → Space)) : configNorm ((μ - ν) - (μ' - ν')) ≤ configNorm (μ - μ') + configNorm (ν - ν') := by
  rw [sub_sub_sub_comm]
  exact configNorm_sub_le hm _ _

theorem configNorm_smul_sub_le (hm : 1 ≤ m) (c c' : ℝ) (μ ν : SignedMeasure (Fin m → Space)) :
    configNorm (c • μ - c' • ν) ≤ ‖c‖ₑ * configNorm (μ - ν) + ‖c - c'‖ₑ * configNorm ν := by
  have h : c • μ - c' • ν = c • (μ - ν) + (c - c') • ν := VectorMeasure.ext fun s _ => by
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact (configNorm_add_le hm _ _).trans (add_le_add (configNorm_smul_le _ _) (configNorm_smul_le _ _))

theorem configNorm_sum_sub_le (hm : 1 ≤ m) {κ : Type*} (s : Finset κ) (μ ν : κ → SignedMeasure (Fin m → Space)) :
    configNorm (∑ k ∈ s, μ k - ∑ k ∈ s, ν k) ≤ ∑ k ∈ s, configNorm (μ k - ν k) := by
  classical
  rw [← sum_sub_distrib]
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, configNorm_zero, le_refl]
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk]
    exact (configNorm_add_le hm _ _).trans (add_le_add le_rfl ih)

/-- A difference of norm zero does not change the norm. -/
theorem configNorm_le_of_sub (hm : 1 ≤ m) (μ ν : SignedMeasure (Fin m → Space)) : configNorm μ ≤ configNorm (μ - ν) + configNorm ν := by
  have h := configNorm_add_le hm (μ - ν) ν
  rwa [sub_add_cancel] at h

/-! ### Translations and rotations -/

private theorem tupleInt_shift (q : Fin m → Space → ℝ) (z : Fin m → Space) (c : Space) : tupleInt q (fun i => z i - c) = tupleInt q z := by
  rw [tupleInt, tupleInt, ← integral_sub_right_eq_self (fun a => ∏ i, q i (a + z i)) c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => prod_congr rfl fun i _ => ?_)
  congr 1
  abel

/-- The norm does not see the choice of the representatives. -/
theorem configNorm_map_translate (hm : 1 ≤ m) (μ : SignedMeasure (Fin m → Space)) {φ : (Fin m → Space) → Fin m → Space} (hφ : Measurable φ) (h : ∀ z, ∃ c : Space, φ z = fun i => z i - c) :
    configNorm (μ.map φ - μ) = 0 := by
  have h0 : configNorm (μ.map φ - μ) = configNorm (0 : SignedMeasure (Fin m → Space)) := by
    refine configNorm_congr fun a q hq => ?_
    have ht := isTuple_unitTest hq ⟨0, hm⟩
    have hc := ht.continuous_tupleInt.measurable
    have hb := ht.abs_tupleInt_le
    rw [configForm_eq, configForm_eq, integral_sub_bdd _ _ hc hb, integral_map_bdd _ hφ hc hb, VectorMeasure.integral_zero_vectorMeasure, sub_eq_zero]
    congr 1
    funext z
    obtain ⟨c, hc⟩ := h z
    rw [hc, tupleInt_shift]
  rw [h0, configNorm_zero]

theorem configNorm_pin [NeZero m] (μ : SignedMeasure (Fin m → Space)) : configNorm (μ.map pinConfig - μ) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  exact configNorm_map_translate (by omega) μ measurable_pinConfig fun z => ⟨z 0, rfl⟩

/-- The factor of an orthogonal map. -/
@[expose] noncomputable def turn (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (9 ^ m * 9 ^ (40 * m))

theorem turn_ne_top (m : ℕ) : turn m ≠ ⊤ := ENNReal.ofReal_ne_top

theorem configNorm_rotate_le (hm : 1 ≤ m) (O : Space ≃ₗᵢ[ℝ] Space) (μ : SignedMeasure (Fin m → Space)) : configNorm (μ.map (rotateConfig O)) ≤ turn m * configNorm μ := by
  have h := LateFixed.configNorm_sub_rotate_le hm O 0 μ
  rwa [zero_sub, configNorm_neg, configNorm_zero, zero_add] at h

theorem configNorm_rotate_sub_le (hm : 1 ≤ m) (O : Space ≃ₗᵢ[ℝ] Space) (μ ν : SignedMeasure (Fin m → Space)) :
    configNorm (μ.map (rotateConfig O) - ν.map (rotateConfig O)) ≤ turn m * configNorm (μ - ν) := by
  rw [map_sub_signed _ _ (measurable_rotateConfig O)]
  exact configNorm_rotate_le hm O _

/-! ### Displacements -/

theorem displacementNorm_add_le (μ ν : SignedMeasure Space) : displacementNorm (μ + ν) ≤ displacementNorm μ + displacementNorm ν := by
  rw [displacementNorm, VectorMeasure.map_add]
  exact configNorm_add_le (by norm_num) _ _

theorem displacementNorm_sub_eq (μ ν : SignedMeasure Space) : displacementNorm (μ - ν) = configNorm (μ.map displacementConfig - ν.map displacementConfig) := by
  rw [displacementNorm, map_sub_signed _ _ measurable_displacementConfig]

theorem displacementNorm_triangle (μ ν ρ : SignedMeasure Space) : displacementNorm (μ - ρ) ≤ displacementNorm (μ - ν) + displacementNorm (ν - ρ) := by
  rw [← sub_add_sub_cancel μ ν ρ]
  exact displacementNorm_add_le _ _

theorem displacementNorm_sub_comm (μ ν : SignedMeasure Space) : displacementNorm (μ - ν) = displacementNorm (ν - μ) := by
  rw [displacementNorm_sub_eq, displacementNorm_sub_eq, configNorm_sub_comm]

theorem displacement_rotate (O : Space ≃ₗᵢ[ℝ] Space) (μ : SignedMeasure Space) : (μ.map O).map displacementConfig = (μ.map displacementConfig).map (rotateConfig O) := by
  refine ext_integral fun f hf hB => ?_
  have hO : Measurable O := O.continuous.measurable
  have hr := measurable_rotateConfig (m := 2) O
  rw [integral_map_bdd _ measurable_displacementConfig hf hB, integral_map_bdd _ hO (f := fun v => f (displacementConfig v)) (hf.comp measurable_displacementConfig) fun _ => hB _,
    integral_map_bdd _ hr hf hB, integral_map_bdd _ measurable_displacementConfig (f := fun z => f (rotateConfig O z)) (hf.comp hr) fun _ => hB _]
  congr 1
  funext v
  congr 1
  funext i
  fin_cases i <;> simp [displacementConfig, rotateConfig]

theorem displacementNorm_rotate_sub_le (O : Space ≃ₗᵢ[ℝ] Space) (μ ν : SignedMeasure Space) : displacementNorm (μ.map O - ν.map O) ≤ turn 2 * displacementNorm (μ - ν) := by
  rw [displacementNorm_sub_eq, displacementNorm_sub_eq, displacement_rotate, displacement_rotate]
  exact configNorm_rotate_sub_le (by norm_num) O _ _

/-! ### The norm of the variation -/

/-- `‖μ‖₁` for a signed measure on configurations. -/
@[expose] noncomputable def cOne (μ : SignedMeasure (Fin m → Space)) : ℝ≥0∞ := configNormOne μ.variation

/-- `‖η‖₁` for a signed measure on `ℝ³`. -/
@[expose] noncomputable def dOne (η : SignedMeasure Space) : ℝ≥0∞ := displacementNormOne η.variation

private theorem measurable_one_weight : Measurable fun v : Space => ENNReal.ofReal ((1 + ‖v‖) ^ 400) :=
  ((continuous_const.add continuous_norm).pow 400).measurable.ennreal_ofReal

private theorem measurable_diam_weight : Measurable fun z : Fin m → Space => ENNReal.ofReal ((1 + configDiam z) ^ 400) := by
  simpa only [← weight_eq] using (measurable_weight (m := m))

theorem cOne_add_le (μ ν : SignedMeasure (Fin m → Space)) : cOne (μ + ν) ≤ cOne μ + cOne ν := by
  refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq ?_
  rw [lintegral_add_measure]
  rfl

theorem dOne_add_le (μ ν : SignedMeasure Space) : dOne (μ + ν) ≤ dOne μ + dOne ν := by
  refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq ?_
  rw [lintegral_add_measure]
  rfl

private theorem variation_smul_le {X : Type*} [MeasurableSpace X] (c : ℝ) (μ : SignedMeasure X) : (c • μ).variation ≤ ‖c‖ₑ • μ.variation := by
  refine VectorMeasure.variation_le_of_forall_enorm_le fun s _ => ?_
  rw [_root_.smul_apply, smul_eq_mul, enorm_mul, Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' le_rfl (VectorMeasure.enorm_measure_le_variation _ _)

theorem cOne_smul_le (c : ℝ) (μ : SignedMeasure (Fin m → Space)) : cOne (c • μ) ≤ ‖c‖ₑ * cOne μ := by
  refine (lintegral_mono' (variation_smul_le c μ) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure]
  rfl

theorem dOne_smul_le (c : ℝ) (μ : SignedMeasure Space) : dOne (c • μ) ≤ ‖c‖ₑ * dOne μ := by
  refine (lintegral_mono' (variation_smul_le c μ) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure]
  rfl

theorem cOne_neg (μ : SignedMeasure (Fin m → Space)) : cOne (-μ) = cOne μ := by rw [cOne, VectorMeasure.variation_neg, cOne]

theorem dOne_neg (μ : SignedMeasure Space) : dOne (-μ) = dOne μ := by rw [dOne, VectorMeasure.variation_neg, dOne]

theorem cOne_sub_le (μ ν : SignedMeasure (Fin m → Space)) : cOne (μ - ν) ≤ cOne μ + cOne ν := by
  rw [sub_eq_add_neg, ← cOne_neg ν]
  exact cOne_add_le _ _

theorem dOne_sub_le (μ ν : SignedMeasure Space) : dOne (μ - ν) ≤ dOne μ + dOne ν := by
  rw [sub_eq_add_neg, ← dOne_neg ν]
  exact dOne_add_le _ _

theorem cOne_sum_le {κ : Type*} (s : Finset κ) (μ : κ → SignedMeasure (Fin m → Space)) : cOne (∑ k ∈ s, μ k) ≤ ∑ k ∈ s, cOne (μ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cOne, configNormOne]
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk]
    exact (cOne_add_le _ _).trans (add_le_add le_rfl ih)

theorem cOne_map_le (μ : SignedMeasure (Fin m → Space)) {φ : (Fin m → Space) → Fin m → Space} (hφ : Measurable φ) (h : ∀ z, configDiam (φ z) = configDiam z) : cOne (μ.map φ) ≤ cOne μ := by
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map measurable_diam_weight hφ]
  simp only [h]
  rfl

theorem cOne_pin_le [NeZero m] (μ : SignedMeasure (Fin m → Space)) : cOne (μ.map pinConfig) ≤ cOne μ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  refine cOne_map_le μ measurable_pinConfig fun z => ?_
  have h := configDiam_add z (-z 0)
  simp only [← sub_eq_add_neg] at h
  exact h

theorem configDiam_rotate (O : Space ≃ₗᵢ[ℝ] Space) (z : Fin m → Space) : configDiam (rotateConfig O z) = configDiam z := by
  refine le_antisymm (configDiam_le (configDiam_nonneg z) fun i j => ?_) (configDiam_le (configDiam_nonneg _) fun i j => ?_)
  · rw [rotateConfig, rotateConfig, ← map_sub, O.norm_map]
    exact dist_le_configDiam z i j
  · have h := dist_le_configDiam (rotateConfig O z) i j
    rwa [rotateConfig, rotateConfig, ← map_sub, O.norm_map] at h

theorem cOne_rotate_le (O : Space ≃ₗᵢ[ℝ] Space) (μ : SignedMeasure (Fin m → Space)) : cOne (μ.map (rotateConfig O)) ≤ cOne μ :=
  cOne_map_le μ (measurable_rotateConfig O) (configDiam_rotate O)

theorem dOne_rotate_le (O : Space ≃ₗᵢ[ℝ] Space) (μ : SignedMeasure Space) : dOne (μ.map O) ≤ dOne μ := by
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map measurable_one_weight O.continuous.measurable]
  simp only [O.norm_map]
  rfl

theorem dOne_signedDiff_le (P : Measure Space) : dOne (signedDiff P 0) ≤ displacementNormOne P := by
  refine lintegral_mono' ?_ le_rfl
  classical
  unfold signedDiff
  split_ifs with h
  · have := h.1
    refine VectorMeasure.variation_sub_le.trans ?_
    rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure, add_zero]
  · rw [VectorMeasure.variation_zero]
    exact Measure.zero_le _

theorem cOne_displacement_le (η : SignedMeasure Space) : cOne (η.map displacementConfig) ≤ dOne η := by
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  have h := displacementNormOne_eq η.variation
  rw [configNormOne] at h
  exact h.symm.le

end Phi44Eps.Proofs.Compare
