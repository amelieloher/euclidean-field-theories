module

public import Phi44Eps.Proofs.S10.Compare.Norms
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Transport
import Phi44Eps.Proofs.S10.Calculus.TreeMass
import Phi44Eps.Proofs.S10.LatticeOperations.FirstEdge
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# Differences of trees

Paper `paper/phi44eps.tex`, lines 3572 and 3680–3690: a difference of two trees is a sum of trees in which one edge has a difference of two laws. The bound is the one of Lemma 10.6 (ii), where the edge with the difference is the
first one. The edges are taken one after the other, and the other part of the tree is a law `ρ` of displacements.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open KernelNorm LatticeOps

variable {m : ℕ}

/-! ### The norm of a convolution -/

private theorem weight_edge_add_le (I : Finset (Fin m)) (v : Space) (y : Fin m → Space) :
    ENNReal.ofReal ((1 + configDiam (edgeShift I v + y)) ^ 400) ≤ ENNReal.ofReal ((1 + ‖v‖) ^ 400) * ENNReal.ofReal ((1 + configDiam y) ^ 400) := by
  have hy := configDiam_nonneg y
  have hv := norm_nonneg v
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (add_nonneg zero_le_one (configDiam_nonneg _)) ?_ _)
  have h : configDiam (edgeShift I v + y) ≤ ‖v‖ + configDiam y := by
    refine configDiam_le (by positivity) fun i j => ?_
    have h1 : (edgeShift I v + y) i - (edgeShift I v + y) j = (edgeShift I v i - edgeShift I v j) + (y i - y j) := by simp only [Pi.add_apply]; abel
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ (dist_le_configDiam y i j))
    unfold edgeShift
    split_ifs <;> simp
  nlinarith [mul_nonneg hv hy]

private theorem measurable_diam_weight : Measurable fun z : Fin m → Space => ENNReal.ofReal ((1 + configDiam z) ^ 400) := by
  simpa only [← weight_eq] using (measurable_weight (m := m))

/-- `‖·‖₁` of a law of displacements after one more edge. -/
theorem cOne_edge_le (I : Finset (Fin m)) (η : SignedMeasure Space) (ρ : SignedMeasure (Fin m → Space)) : cOne (signedConv (η.map (edgeShift I)) ρ) ≤ dOne η * cOne ρ := by
  have := isFiniteMeasure_variation ρ
  have hw : Measurable fun p : (Fin m → Space) × (Fin m → Space) => ENNReal.ofReal ((1 + configDiam (p.1 + p.2)) ^ 400) := measurable_diam_weight.comp measurable_add
  refine (lintegral_variation_conv_le _ _ measurable_diam_weight).trans ?_
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map hw.lintegral_prod_right' (measurable_edgeShift I)]
  calc _ ≤ ∫⁻ v, ENNReal.ofReal ((1 + ‖v‖) ^ 400) * cOne ρ ∂η.variation := by
        refine lintegral_mono fun v => ?_
        refine (lintegral_mono fun y => weight_edge_add_le I v y).trans_eq ?_
        rw [lintegral_const_mul _ measurable_diam_weight]
        rfl
    _ = _ := by
        have h : Measurable fun v : Space => ENNReal.ofReal ((1 + ‖v‖) ^ 400) := by fun_prop
        rw [lintegral_mul_const _ h]
        rfl

theorem signedConv_dirac (α : SignedMeasure (Fin m → Space)) : signedConv α (VectorMeasure.dirac 0 1) = α := by
  refine ext_integral fun f hf hB => ?_
  rw [integral_conv _ _ hf hB]
  simp

theorem cOne_dirac : cOne (VectorMeasure.dirac 0 1 : SignedMeasure (Fin m → Space)) = 1 := by
  have h : configDiam (0 : Fin m → Space) = 0 := le_antisymm (configDiam_le le_rfl fun i j => by simp) (configDiam_nonneg _)
  rw [cOne, configNormOne, VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ measurable_diam_weight, h]
  simp

theorem cOne_tree_conv_le {n : ℕ} (I : Fin n → Finset (Fin m)) (η : Fin n → SignedMeasure Space) (ρ : SignedMeasure (Fin m → Space)) :
    cOne (signedConv (treeMeasure I η) ρ) ≤ (∏ e, dOne (η e)) * cOne ρ := by
  induction n generalizing ρ with
  | zero =>
    have h : treeMeasure I η = VectorMeasure.dirac 0 1 := by simp [treeMeasure]
    rw [h, signedConv_comm, signedConv_dirac]
    simp
  | succ n ih =>
    rw [treeMeasure_succ, signedConv_assoc, Fin.prod_univ_succ, mul_assoc]
    exact (cOne_edge_le _ _ _).trans (mul_le_mul' le_rfl (ih _ _ ρ))

theorem cOne_tree_le {n : ℕ} (I : Fin n → Finset (Fin m)) (η : Fin n → SignedMeasure Space) : cOne (treeMeasure I η) ≤ ∏ e, dOne (η e) := by
  have h := cOne_tree_conv_le I η (VectorMeasure.dirac 0 1)
  rwa [signedConv_dirac, cOne_dirac, mul_one] at h

/-! ### Differences -/

/-- The product of the bounds of the other edges. -/
@[expose] noncomputable def others {n : ℕ} (A : Fin n → ℝ≥0∞) (e : Fin n) : ℝ≥0∞ := ∏ k, if k = e then 1 else A k

private theorem others_zero {n : ℕ} (A : Fin (n + 1) → ℝ≥0∞) : others A 0 = ∏ k : Fin n, A k.succ := by
  simp [others, Fin.prod_univ_succ, Fin.succ_ne_zero]

private theorem others_succ {n : ℕ} (A : Fin (n + 1) → ℝ≥0∞) (e : Fin n) : others A e.succ = A 0 * others (fun k => A k.succ) e := by
  simp [others, Fin.prod_univ_succ, (Fin.succ_ne_zero e).symm]

/-- **The difference of two trees**, both joined to a law `ρ` of displacements. -/
theorem exists_tree_sub (m : ℕ) (hm : 1 ≤ m) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (n : ℕ) (I : Fin n → Finset (Fin m)), (∀ e, (I e).Nonempty) → ∀ (η η' : Fin n → SignedMeasure Space) (A : Fin n → ℝ≥0∞),
    (∀ e, dOne (η e) ≤ A e) → (∀ e, dOne (η' e) ≤ A e) → ∀ ρ : SignedMeasure (Fin m → Space),
      configNorm (signedConv (treeMeasure I η) ρ - signedConv (treeMeasure I η') ρ) ≤ D * (∑ e, displacementNorm (η e - η' e) * others A e) * cOne ρ := by
  obtain ⟨D, hD, hedge⟩ := exists_edge_norm_le m
  refine ⟨D, hD, fun n => ?_⟩
  induction n with
  | zero =>
    intro I _ η η' A _ _ ρ
    have h : treeMeasure I η = treeMeasure I η' := by simp [treeMeasure]
    rw [h, sub_self, configNorm_zero]
    exact zero_le
  | succ n ih =>
    intro I hI η η' A hA hA' ρ
    set U := treeMeasure (fun e : Fin n => I e.succ) fun e => η e.succ with hU
    set U' := treeMeasure (fun e : Fin n => I e.succ) fun e => η' e.succ with hU'
    set a := (η 0).map (edgeShift (I 0)) with ha
    set a' := (η' 0).map (edgeShift (I 0)) with ha'
    have e1 : signedConv (treeMeasure I η) ρ = signedConv a (signedConv U ρ) := by rw [treeMeasure_succ, signedConv_assoc]
    have e2 : signedConv (treeMeasure I η') ρ = signedConv a' (signedConv U' ρ) := by rw [treeMeasure_succ, signedConv_assoc]
    have e3 (V : SignedMeasure (Fin m → Space)) : signedConv a' (signedConv V ρ) = signedConv V (signedConv a' ρ) := by
      rw [← signedConv_assoc, signedConv_comm a' V, signedConv_assoc]
    rw [e1, e2]
    refine (configNorm_triangle hm _ (signedConv a' (signedConv U ρ)) _).trans ?_
    have h1 : configNorm (signedConv a (signedConv U ρ) - signedConv a' (signedConv U ρ)) ≤ D * (displacementNorm (η 0 - η' 0) * others A 0) * cOne ρ := by
      rw [signedConv_sub_left, ha, ha', map_sub_signed _ _ (measurable_edgeShift _), mul_assoc, mul_assoc]
      refine (hedge _ (hI 0) _ _).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
      refine (cOne_tree_conv_le _ _ ρ).trans (mul_le_mul' ?_ le_rfl)
      rw [others_zero]
      exact Finset.prod_le_prod fun e _ => hA e.succ
    have h2 : configNorm (signedConv a' (signedConv U ρ) - signedConv a' (signedConv U' ρ)) ≤
        D * (∑ e : Fin n, displacementNorm (η e.succ - η' e.succ) * others A e.succ) * cOne ρ := by
      rw [e3, e3]
      refine (ih _ (fun e => hI e.succ) _ _ (fun e => A e.succ) (fun e => hA e.succ) (fun e => hA' e.succ) _).trans ?_
      refine (mul_le_mul' le_rfl ((cOne_edge_le _ _ ρ).trans (mul_le_mul' (hA' 0) le_rfl))).trans_eq ?_
      simp only [others_succ]
      rw [← mul_assoc, mul_assoc D, Finset.sum_mul]
      congr 2
      exact Finset.sum_congr rfl fun e _ => by ring
    refine (add_le_add h1 h2).trans_eq ?_
    rw [Fin.sum_univ_succ]
    ring

/-! ### Rotations -/

theorem edgeShift_rotate (O : Space ≃ₗᵢ[ℝ] Space) (I : Finset (Fin m)) (v : Space) : edgeShift I (O v) = rotateConfig O (edgeShift I v) := by
  funext i
  by_cases hi : i ∈ I <;> simp [edgeShift, rotateConfig, hi]

theorem edge_rotate (O : Space ≃ₗᵢ[ℝ] Space) (I : Finset (Fin m)) (η : SignedMeasure Space) : (η.map O).map (edgeShift I) = (η.map (edgeShift I)).map (rotateConfig O) := by
  refine ext_integral fun f hf hB => ?_
  have hO : Measurable O := O.continuous.measurable
  have hr := measurable_rotateConfig (m := m) O
  have hI := measurable_edgeShift I
  rw [integral_map_bdd _ hI hf hB, integral_map_bdd _ hO (f := fun v => f (edgeShift I v)) (hf.comp hI) fun _ => hB _,
    integral_map_bdd _ hr hf hB, integral_map_bdd _ hI (f := fun z => f (rotateConfig O z)) (hf.comp hr) fun _ => hB _]
  simp only [edgeShift_rotate]

theorem conv_rotate (O : Space ≃ₗᵢ[ℝ] Space) (α ρ : SignedMeasure (Fin m → Space)) :
    (signedConv α ρ).map (rotateConfig O) = signedConv (α.map (rotateConfig O)) (ρ.map (rotateConfig O)) :=
  map_signedConv (measurable_rotateConfig O) (fun x y => by funext i; simp [rotateConfig]) α ρ

theorem tree_rotate (O : Space ≃ₗᵢ[ℝ] Space) {n : ℕ} (I : Fin n → Finset (Fin m)) (η : Fin n → SignedMeasure Space) :
    (treeMeasure I η).map (rotateConfig O) = treeMeasure I fun e => (η e).map O := by
  induction n with
  | zero =>
    have h (η : Fin 0 → SignedMeasure Space) : treeMeasure I η = VectorMeasure.dirac 0 1 := by simp [treeMeasure]
    rw [h, h]
    refine ext_integral fun f hf hB => ?_
    have h0 : rotateConfig O (0 : Fin m → Space) = 0 := by funext i; simp [rotateConfig]
    rw [integral_map_bdd _ (measurable_rotateConfig O) hf hB, VectorMeasure.integral_dirac, VectorMeasure.integral_dirac, h0]
  | succ n ih => rw [treeMeasure_succ, treeMeasure_succ, conv_rotate, ih, edge_rotate]

end Phi44Eps.Proofs.Compare
