module

public import Phi44Eps.Proofs.S10.Compare.Sextic
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.TreeMass
import Phi44Eps.Proofs.S10.LatticeOperations.FirstEdge
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# The forcing of the evolution of `E₄ - Ẽ₄` and `E₆ - Ẽ₆`

Paper `paper/phi44eps.tex`, lines 3716–3738. The difference of two solutions of (e.fix.evolution) solves this equation with the jumps and the rate of the first law. The forcing contains the difference of the two forcings, and the
difference of the two operators, applied to the measure of the second law.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps KernelNorm

variable {ι : Type*} {C : ℝ≥0∞} {e s N : ι → ℝ≥0∞} {a b t : ι → ℝ} {L L' : ι → LateData} {m : ℕ}

/-! ### Convolutions of laws of displacements -/

theorem edge_eq_displacement : edgeShift ({1} : Finset (Fin 2)) = displacementConfig := by
  funext v i
  fin_cases i <;> simp [edgeShift, displacementConfig]

theorem displacement_add (v w : Space) : displacementConfig (v + w) = displacementConfig v + displacementConfig w := by
  funext i
  fin_cases i <;> simp [displacementConfig]

theorem conv_displacement (α β : SignedMeasure Space) : (signedConv α β).map displacementConfig = signedConv (α.map displacementConfig) (β.map displacementConfig) :=
  map_signedConv measurable_displacementConfig displacement_add α β

theorem exists_conv_norm_le : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ α β : SignedMeasure Space, displacementNorm (signedConv α β) ≤ D * (displacementNorm α * dOne β) := by
  obtain ⟨D, hD, h⟩ := exists_edge_norm_le 2
  refine ⟨D, hD, fun α β => ?_⟩
  have h1 := h {1} (singleton_nonempty _) α (β.map displacementConfig)
  rw [edge_eq_displacement, ← conv_displacement] at h1
  exact h1.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (cOne_displacement_le β)))

theorem dOne_conv_le (α β : SignedMeasure Space) : dOne (signedConv α β) ≤ dOne α * dOne β := by
  have hw : Measurable fun v : Space => ENNReal.ofReal ((1 + ‖v‖) ^ 400) := by fun_prop
  refine (lintegral_variation_conv_le _ _ hw).trans ?_
  have h1 (v : Space) : ∫⁻ w, ENNReal.ofReal ((1 + ‖v + w‖) ^ 400) ∂β.variation ≤ ENNReal.ofReal ((1 + ‖v‖) ^ 400) * dOne β := by
    rw [dOne, displacementNormOne, ← lintegral_const_mul _ hw]
    refine lintegral_mono fun w => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
    nlinarith [norm_add_le v w, norm_nonneg v, norm_nonneg w, mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  refine (lintegral_mono h1).trans_eq ?_
  rw [lintegral_mul_const _ hw]
  rfl

/-! ### The operator of the jumps -/

theorem jumps_sub (Q : SignedMeasure Space) (j : ℝ) (μ ν : SignedMeasure (Fin m → Space)) : jumps Q j μ - jumps Q j ν = jumps Q j (μ - ν) := by
  have h : ∑ i, (signedConv (μ - ν) (Q.map (edgeShift {i})) - (μ - ν)) = ∑ i, (signedConv μ (Q.map (edgeShift {i})) - μ) - ∑ i, (signedConv ν (Q.map (edgeShift {i})) - ν) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← signedConv_sub_left]
    abel
  rw [jumps, jumps, jumps, h]
  refine VectorMeasure.ext fun s _ => ?_
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- The change of the operator. -/
theorem exists_jumps_le (m : ℕ) (hm : 1 ≤ m) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (Q Q' : SignedMeasure Space) (j j' : ℝ) (μ : SignedMeasure (Fin m → Space)),
    configNorm (jumps Q j μ - jumps Q' j' μ) ≤ D * ((‖j‖ₑ * displacementNorm (Q - Q') + ‖j - j'‖ₑ * (1 + dOne Q')) * cOne μ) := by
  obtain ⟨D, hD, hedge⟩ := exists_edge_norm_le m
  obtain ⟨K, hK⟩ := kernelCalculusNorms m hm
  refine ⟨m * (D + ENNReal.ofReal K), by finiteness, fun Q Q' j j' μ => ?_⟩
  have h1 (i : Fin m) : configNorm (signedConv μ (Q.map (edgeShift {i})) - μ - (signedConv μ (Q'.map (edgeShift {i})) - μ)) ≤ D * (displacementNorm (Q - Q') * cOne μ) := by
    rw [sub_sub_sub_cancel_right, signedConv_comm μ, signedConv_comm μ, signedConv_sub_left, map_sub_signed _ _ (measurable_edgeShift _)]
    exact hedge _ (singleton_nonempty _) _ _
  have h2 (i : Fin m) : configNorm (signedConv μ (Q'.map (edgeShift {i})) - μ - 0) ≤ ENNReal.ofReal K * ((1 + dOne Q') * cOne μ) := by
    rw [sub_zero]
    refine (hK _).2.trans (mul_le_mul' le_rfl ((cOne_sub_le _ _).trans ?_))
    rw [signedConv_comm, add_mul, one_mul, add_comm]
    exact add_le_add le_rfl (cOne_edge_le _ _ _)
  have h3 := configNorm_sum_sub_le hm univ (fun i => signedConv μ (Q'.map (edgeShift {i})) - μ) fun _ => 0
  rw [sum_const_zero, sub_zero] at h3
  refine (configNorm_smul_sub_le hm j j' _ _).trans ((add_le_add (mul_le_mul' le_rfl ((configNorm_sum_sub_le hm _ _ _).trans (sum_le_sum fun i _ => h1 i)))
    (mul_le_mul' le_rfl (h3.trans (sum_le_sum fun i _ => h2 i)))).trans ?_)
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  calc _ = m * D * (‖j‖ₑ * displacementNorm (Q - Q') * cOne μ) + m * ENNReal.ofReal K * (‖j - j'‖ₑ * (1 + dOne Q') * cOne μ) := by ring
    _ ≤ m * (D + ENNReal.ofReal K) * (‖j‖ₑ * displacementNorm (Q - Q') * cOne μ) + m * (D + ENNReal.ofReal K) * (‖j - j'‖ₑ * (1 + dOne Q') * cOne μ) :=
      add_le_add (mul_le_mul' (mul_le_mul' le_rfl le_self_add) le_rfl) (mul_le_mul' (mul_le_mul' le_rfl (le_add_of_nonneg_left zero_le)) le_rfl)
    _ = _ := by ring

/-- What remains of the derivative `μ̇` without the jumps and the rate. -/
@[expose] noncomputable def remainder (μdot μ : SignedMeasure (Fin m → Space)) (Q : SignedMeasure Space) (j r : ℝ) : SignedMeasure (Fin m → Space) := μdot - (jumps Q j μ + r • μ)

/-- **The forcing of the difference of two solutions.** -/
theorem remainder_sub_le (hm : 1 ≤ m) (δ δ' μ μ' F F' : SignedMeasure (Fin m → Space)) (Q Q' : SignedMeasure Space) (j j' r r' : ℝ) :
    configNorm (remainder (δ - δ') (μ - μ') Q j r) ≤ configNorm (δ - (jumps Q j μ + r • μ + F)) + configNorm (δ' - (jumps Q' j' μ' + r' • μ' + F')) + configNorm (F - F') +
      configNorm (jumps Q j μ' - jumps Q' j' μ') + ‖r - r'‖ₑ * configNorm μ' := by
  have h : remainder (δ - δ') (μ - μ') Q j r = (δ - (jumps Q j μ + r • μ + F)) - (δ' - (jumps Q' j' μ' + r' • μ' + F')) + (F - F') + (jumps Q j μ' - jumps Q' j' μ') + (r - r') • μ' := by
    rw [remainder, ← jumps_sub]
    refine VectorMeasure.ext fun s _ => ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [h]
  refine (configNorm_add_le hm _ _).trans (add_le_add ((configNorm_add_le hm _ _).trans (add_le_add ((configNorm_add_le hm _ _).trans (add_le_add (configNorm_sub_le hm _ _) le_rfl)) le_rfl))
    (configNorm_smul_le _ _))

namespace IsPair

/-- The laws of the jumps. -/
theorem close_jumpLaw (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) :
    CloseLaw e N 0 0 (fun j => signedConv (L j).P (L j).K) fun j => signedConv (L' j).P (L' j).K := by
  obtain ⟨A, hA, hP⟩ := hP
  obtain ⟨D, hD, hc⟩ := exists_conv_norm_le
  have hC := h.ne_top
  have hone (j : ι) {L : LateData} (hL : IsLate C (e j) (s j) (a j) (b j) (t j) L) : dOne (signedConv L.P L.K) ≤ (C * C + D * (A * C + 2 * C * C)) * e j ^ 0 := by
    rw [pow_zero, mul_one]
    exact (dOne_conv_le _ _).trans ((mul_le_mul' hL.P_one hL.K_one).trans le_self_add)
  refine ⟨C * C + D * (A * C + 2 * C * C), by finiteness, fun j => ⟨hone j (h.fst j), hone j (h.snd j), ?_⟩⟩
  rw [pow_zero, one_mul]
  have hK : displacementNorm ((L j).K - (L' j).K) ≤ 2 * C * N j := by
    refine (displacementNorm_triangle _ (signedDiff heatLaw 0) _).trans ?_
    rw [displacementNorm_sub_comm (signedDiff heatLaw 0)]
    have h1 : C * (e j ^ 2 * s j) ≤ C * N j := mul_le_mul' le_rfl ((mul_le_of_le_one_left' (pow_le_one₀ zero_le (h.e_le j))).trans (hs j))
    exact (add_le_add ((h.fst j).K_near.trans h1) ((h.snd j).K_near.trans h1)).trans_eq (by ring)
  have e1 : signedConv (L j).P (L j).K - signedConv (L' j).P (L' j).K = signedConv ((L j).P - (L' j).P) (L j).K + signedConv ((L j).K - (L' j).K) (L' j).P := by
    rw [← signedConv_sub_left, ← signedConv_sub_left, signedConv_comm (L j).K (L' j).P, signedConv_comm (L' j).K (L' j).P]
    abel
  rw [e1]
  have h3 := (hP j).2.2
  rw [pow_zero, one_mul] at h3
  calc _ ≤ D * (A * N j * C) + D * (2 * C * N j * C) := (displacementNorm_add_le _ _).trans (add_le_add ((hc _ _).trans (mul_le_mul' le_rfl (mul_le_mul' h3 (h.fst j).K_one)))
        ((hc _ _).trans (mul_le_mul' le_rfl (mul_le_mul' hK (h.snd j).P_one))))
    _ = D * (A * C + 2 * C * C) * N j := by ring
    _ ≤ _ := mul_le_mul' (le_add_of_nonneg_left zero_le) le_rfl

/-- The change of the operator of the jumps, applied to a measure of size `i` in `‖·‖₁`. -/
theorem jumps_change (h : IsPair C e s a b t L L') (hm : 1 ≤ m) (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y)
    (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P) {i : ℕ} {μ : ι → SignedMeasure (Fin m → Space)} (hμ : ∀ j, cOne (μ j) ≤ C * e j ^ i) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ j, configNorm (jumps (signedConv (L j).P (L j).K) (a j * (L j).y) (μ j) - jumps (signedConv (L' j).P (L' j).K) (a j * (L' j).y) (μ j)) ≤ D * (e j ^ i * N j) := by
  obtain ⟨A, hA, hq⟩ := h.close_jumpLaw hs hP
  obtain ⟨B, hB, hj⟩ := h.close_ay hy
  obtain ⟨D, hD, hc⟩ := exists_jumps_le m hm
  have hC := h.ne_top
  refine ⟨D * ((B * A + B * (1 + A)) * C), by finiteness, fun j => ?_⟩
  obtain ⟨-, q1, q2⟩ := hq j
  obtain ⟨j1, -, j2⟩ := hj j
  simp only [pow_zero, one_mul, mul_one] at q1 q2 j1 j2
  calc _ ≤ D * ((B * (A * N j) + B * N j * (1 + A)) * (C * e j ^ i)) := (hc _ _ _ _ _).trans (by gcongr; exact hμ j)
    _ = _ := by ring

theorem forcing_E4 (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P)
    (hM2 : CloseConfig e N 1 0 (fun j => (L j).M2) fun j => (L' j).M2) (hM3 : CloseConfig e N 2 1 (fun j => (L j).M3) fun j => (L' j).M3) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ j, configNorm (remainder ((L j).E4dot - (L' j).E4dot) ((L j).E4 - (L' j).E4) (signedConv (L j).P (L j).K) (a j * (L j).y) (t j + 4 * (L j).rho)) ≤ D * (e j * N j) := by
  obtain ⟨A, hA, hF⟩ := h.close_F4 hs hy hP hM2 hM3
  obtain ⟨B, hB, hJ⟩ := h.jumps_change (by norm_num) hs hy hP (i := 1) (μ := fun j => (L' j).E4) fun j => by rw [pow_one]; exact (h.snd j).E4_one
  obtain ⟨D, hD, hr⟩ := h.close_const_mul 4 (h.close_rho hs hy (r := 0) (by norm_num) hM2)
  have hC := h.ne_top
  refine ⟨A + B + D * C, by finiteness, fun j => (remainder_sub_le (by norm_num) _ _ _ _ (L j).F4 (L' j).F4 _ (signedConv (L' j).P (L' j).K) _ (a j * (L' j).y) _ (t j + 4 * (L' j).rho)).trans ?_⟩
  rw [(h.fst j).E4dot_eq, (h.snd j).E4dot_eq, add_sub_add_left_eq_sub, zero_add, zero_add]
  have h1 := (hF j).2.2
  have h2 := hJ j
  have h3 := (hr j).2.2
  rw [pow_one] at h1 h2
  rw [pow_zero, one_mul] at h3
  have h4 : configNorm (L' j).E4 ≤ C * e j := (h.snd j).E4_norm.trans (mul_le_mul' le_rfl ((pow_le_pow_right_of_le_one' (h.e_le j) (by norm_num : 1 ≤ 2)).trans_eq (pow_one _)))
  exact (add_le_add (add_le_add h1 h2) (mul_le_mul' h3 h4)).trans_eq (by ring)

theorem forcing_E6 (h : IsPair C e s a b t L L') (hs : ∀ j, s j ≤ N j) (hy : CloseNum e N 0 0 (fun j => (L j).y) fun j => (L' j).y) (hP : CloseLaw e N 0 0 (fun j => (L j).P) fun j => (L' j).P)
    (hM2 : CloseConfig e N 1 0 (fun j => (L j).M2) fun j => (L' j).M2) (hM3 : CloseConfig e N 2 1 (fun j => (L j).M3) fun j => (L' j).M3)
    (hM4 : CloseConfig e N 3 2 (fun j => (L j).M4) fun j => (L' j).M4) (hE : CloseConfig e N 2 1 (fun j => (L j).E4) fun j => (L' j).E4) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ j, configNorm (remainder ((L j).E6dot - (L' j).E6dot) ((L j).E6 - (L' j).E6) (signedConv (L j).P (L j).K) (a j * (L j).y) (-(6 - 3 * a j - 6 * (L j).rho))) ≤ D * (e j ^ 2 * N j) := by
  obtain ⟨A, hA, hF⟩ := h.close_F6 hs hy hP hM2 hM3 hM4 hE
  obtain ⟨B, hB, hJ⟩ := h.jumps_change (by norm_num) hs hy hP (i := 2) (μ := fun j => (L' j).E6) fun j => (h.snd j).E6_one
  obtain ⟨D, hD, hr⟩ := h.close_const_mul 6 (h.close_rho hs hy (r := 0) (by norm_num) hM2)
  obtain ⟨K, hK⟩ := kernelCalculusNorms 6 (by norm_num)
  have hC := h.ne_top
  refine ⟨A + B + D * (ENNReal.ofReal K * C), by finiteness, fun j =>
    (remainder_sub_le (by norm_num) _ _ _ _ (L j).F6 (L' j).F6 _ (signedConv (L' j).P (L' j).K) _ (a j * (L' j).y) _ (-(6 - 3 * a j - 6 * (L' j).rho))).trans ?_⟩
  have e1 (L : LateData) : L.E6dot - (jumps (signedConv L.P L.K) (a j * L.y) L.E6 + -(6 - 3 * a j - 6 * L.rho) • L.E6 + L.F6) =
      L.E6dot - (jumps (signedConv L.P L.K) (a j * L.y) L.E6 - (6 - 3 * a j - 6 * L.rho) • L.E6 + L.F6) := by
    refine VectorMeasure.ext fun s _ => ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [e1, e1, (h.fst j).E6dot_eq, (h.snd j).E6dot_eq, show -(6 - 3 * a j - 6 * (L j).rho) - -(6 - 3 * a j - 6 * (L' j).rho) = 6 * (L j).rho - 6 * (L' j).rho by ring, zero_add, zero_add]
  have h1 := (hF j).2.2
  have h2 := hJ j
  have h3 := (hr j).2.2
  rw [pow_zero, one_mul] at h3
  have h4 : configNorm (L' j).E6 ≤ ENNReal.ofReal K * (C * e j ^ 2) := (hK _).2.trans (mul_le_mul' le_rfl (h.snd j).E6_one)
  exact (add_le_add (add_le_add h1 h2) (mul_le_mul' h3 h4)).trans_eq (by ring)

end IsPair

end Phi44Eps.Proofs.Compare
