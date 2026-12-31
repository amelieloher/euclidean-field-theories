module

public import Phi44Eps.Proofs.S10.Compare.Jumps
import Phi44Eps.Proofs.S10.Calculus.Norms
import Phi44Eps.Proofs.S10.Compare.Laws
import Phi44Eps.Proofs.S10.Compare.Linear
import Phi44Eps.Proofs.S10.Compare.Moves
import Phi44Eps.Proofs.S10.Compare.Rotate
import Phi44Eps.Proofs.S10.Compare.Trees
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals

/-!
# The evolution of the difference of the profiles

Paper `paper/phi44eps.tex`, lines 3716–3724. On configurations `(0,v)` of two points the difference `D = P - P'` solves (e.fix.evolution) with the jump law `½(P*K + P'*K')`, the rate `b = αy` and a forcing that contains only
`y - y'`, `K - K'` and `η - η'`: `P*K*P - P'*K'*P' = D*(P*K + P'*K') + P*P'*(K - K')`, and a jump of each of the two points displaces `v` by an independent vector with an even law.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

open LatticeOps

/-! ### Convolutions -/

section Conv

variable {G : Type*} [MeasurableSpace G]

theorem conv_add_left [Add G] [MeasurableAdd₂ G] (α β γ : SignedMeasure G) : signedConv (α + β) γ = signedConv α γ + signedConv β γ := by
  refine ext_integral fun f hf hB => ?_
  obtain ⟨A, hA⟩ := exists_bound_inner γ (g := fun p : G × G => f (p.1 + p.2)) fun p => hB _
  have hm := measurable_inner γ (g := fun p : G × G => f (p.1 + p.2)) (hf.comp measurable_add)
  rw [integral_add_bdd _ _ hf hB, integral_conv _ _ hf hB, integral_conv _ _ hf hB, integral_conv _ _ hf hB, integral_add_bdd _ _ hm hA]

theorem conv_smul_left [Add G] [MeasurableAdd₂ G] (c : ℝ) (α γ : SignedMeasure G) : signedConv (c • α) γ = c • signedConv α γ := by
  refine ext_integral fun f hf hB => ?_
  rw [integral_smul_signed, integral_conv _ _ hf hB, integral_conv _ _ hf hB, integral_smul_signed]

theorem conv_add_right [AddCommMagma G] [MeasurableAdd₂ G] (α β γ : SignedMeasure G) : signedConv γ (α + β) = signedConv γ α + signedConv γ β := by
  rw [signedConv_comm, conv_add_left, signedConv_comm α, signedConv_comm β]

theorem conv_smul_right [AddCommMagma G] [MeasurableAdd₂ G] (c : ℝ) (α γ : SignedMeasure G) : signedConv γ (c • α) = c • signedConv γ α := by
  rw [signedConv_comm, conv_smul_left, signedConv_comm α]

end Conv

/-! ### Two points -/

theorem displacement_neg (v : Space) : displacementConfig (-v) = -displacementConfig v := by
  funext i
  fin_cases i <;> simp [displacementConfig]

/-- The jumps of the two points displace `v` twice. -/
theorem jumps_displacement (D Q : SignedMeasure Space) (hQ : Q.map (fun v => -v) = Q) (j : ℝ) :
    configNorm (jumps Q j (D.map displacementConfig) - ((2 * j) • (signedConv D Q - D)).map displacementConfig) = 0 := by
  have hd := measurable_displacementConfig
  have hp : Measurable (pinConfig : (Fin 2 → Space) → _) := Measurable.of_eval fun i => (measurable_pi_apply i).sub (measurable_pi_apply 0)
  have h1 : (Q.map (edgeShift ({1} : Finset (Fin 2)))) = Q.map displacementConfig := by rw [edge_eq_displacement]
  have h0 : (signedConv (D.map displacementConfig) (Q.map (edgeShift ({0} : Finset (Fin 2))))).map pinConfig = (signedConv D Q).map displacementConfig := by
    have hadd (x y : Fin 2 → Space) : pinConfig (x + y) = pinConfig x + pinConfig y := by
      funext i
      simp only [pinConfig, Pi.add_apply]
      abel
    have e1 : (D.map displacementConfig).map pinConfig = D.map displacementConfig := by
      refine VectorMeasure.ext fun s hs => ?_
      rw [VectorMeasure.map_apply _ hp hs, VectorMeasure.map_apply _ hd (hp hs), VectorMeasure.map_apply _ hd hs]
      congr 1
      ext v
      have : pinConfig (displacementConfig v) = displacementConfig v := by funext i; simp [pinConfig, displacementConfig]
      simp only [Set.mem_preimage, this]
    have e2 : (Q.map (edgeShift ({0} : Finset (Fin 2)))).map pinConfig = Q.map displacementConfig := by
      conv_rhs => rw [← hQ]
      refine VectorMeasure.ext fun s hs => ?_
      rw [VectorMeasure.map_apply _ hp hs, VectorMeasure.map_apply _ (measurable_edgeShift _) (hp hs), VectorMeasure.map_apply _ hd hs, VectorMeasure.map_apply _ measurable_neg (hd hs)]
      congr 1
      ext v
      have : pinConfig (edgeShift ({0} : Finset (Fin 2)) v) = displacementConfig (-v) := by
        funext i
        fin_cases i <;> simp [pinConfig, displacementConfig, edgeShift]
      simp only [Set.mem_preimage, this]
    rw [map_signedConv hp hadd, e1, e2, conv_displacement]
  have h2 : jumps Q j (D.map displacementConfig) - ((2 * j) • (signedConv D Q - D)).map displacementConfig =
      (-j) • ((signedConv (D.map displacementConfig) (Q.map (edgeShift ({0} : Finset (Fin 2))))).map pinConfig - signedConv (D.map displacementConfig) (Q.map (edgeShift ({0} : Finset (Fin 2))))) := by
    rw [h0, jumps, Fin.sum_univ_two, h1, ← conv_displacement, map_smul_signed _ _ hd, ← map_sub_signed _ _ hd]
    refine VectorMeasure.ext fun s _ => ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [h2]
  refine le_antisymm ((configNorm_smul_le _ _).trans ?_) zero_le
  rw [configNorm_pin, mul_zero]

/-! ### The forcing -/

/-- The law of the jumps of the difference. -/
@[expose] noncomputable def meanLaw (L L' : LateData) : SignedMeasure Space := (1 / 2 : ℝ) • signedConv L.P L.K + (1 / 2 : ℝ) • signedConv L'.P L'.K

theorem profile_identity (P P' K K' η η' : SignedMeasure Space) (j j' : ℝ) :
    (j • (signedConv (signedConv P K) P - P) + η) - (j' • (signedConv (signedConv P' K') P' - P') + η') -
        ((2 * j) • (signedConv (P - P') ((1 / 2 : ℝ) • signedConv P K + (1 / 2 : ℝ) • signedConv P' K') - (P - P')) + j • (P - P')) =
      j • signedConv (K - K') (signedConv P P') + (j - j') • (signedConv (signedConv P' K') P' - P') + (η - η') := by
  have c1 : signedConv P (signedConv P' K') = signedConv K' (signedConv P P') := by rw [← signedConv_assoc, signedConv_comm]
  have c2 : signedConv P' (signedConv P K) = signedConv K (signedConv P P') := by rw [← signedConv_assoc, signedConv_comm, signedConv_comm P' P]
  rw [conv_add_right, conv_smul_right, conv_smul_right, ← signedConv_sub_left P P', ← signedConv_sub_left P P', ← signedConv_sub_left K K', c1, c2, signedConv_comm P (signedConv P K),
    signedConv_comm P' (signedConv P' K')]
  refine VectorMeasure.ext fun s _ => ?_
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

variable {ι : Type*} {C : ℝ≥0∞} {e s : ι → ℝ≥0∞} {a b t : ι → ℝ} {L L' : ι → LateData}

theorem even_conv {P Q : SignedMeasure Space} (hP : P.map (fun v => -v) = P) (hQ : Q.map (fun v => -v) = Q) : (signedConv P Q).map (fun v => -v) = signedConv P Q := by
  rw [map_signedConv measurable_neg (fun x y => by rw [neg_add]), hP, hQ]

theorem IsPair.meanLaw_even (h : IsPair C e s a b t L L') (j : ι) : (meanLaw (L j) (L' j)).map (fun v => -v) = meanLaw (L j) (L' j) := by
  rw [meanLaw, map_add_signed _ _ measurable_neg, map_smul_signed _ _ measurable_neg, map_smul_signed _ _ measurable_neg, even_conv (h.fst j).P_even (h.fst j).K_even, even_conv (h.snd j).P_even (h.snd j).K_even]

theorem IsPair.meanLaw_mass (h : IsPair C e s a b t L L') (j : ι) : meanLaw (L j) (L' j) Set.univ = 1 := by
  rw [meanLaw, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, mass_conv, mass_conv, (h.fst j).P_mass, (h.fst j).K_mass, (h.snd j).P_mass, (h.snd j).K_mass]
  norm_num

/-- **The forcing of the difference of the profiles.** -/
theorem IsPair.forcing_P (h : IsPair C e s a b t L L') : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ j,
    configNorm (remainder (((L j).Pdot - (L' j).Pdot).map displacementConfig) (((L j).P - (L' j).P).map displacementConfig) (meanLaw (L j) (L' j)) (a j * (L j).y) (a j * (L j).y)) ≤
      D * (‖(L j).y - (L' j).y‖ₑ + displacementNorm ((L j).eta - (L' j).eta) + e j ^ 2 * s j) := by
  obtain ⟨D, hD, hc⟩ := exists_conv_norm_le
  obtain ⟨K, hK⟩ := kernelCalculusNorms 2 (by norm_num)
  have hC := h.ne_top
  set A : ℝ≥0∞ := C * C * (D * (2 * C * (C * C))) + C * (ENNReal.ofReal K * (C * C * C + C)) + 1 with hA
  refine ⟨A, by finiteness, fun j => ?_⟩
  have h1 := h.fst j
  have h2 := h.snd j
  have hd := measurable_displacementConfig
  set M := ((L j).Pdot - (L' j).Pdot).map displacementConfig with hM
  set μ := ((L j).P - (L' j).P).map displacementConfig with hμ
  set Q := meanLaw (L j) (L' j) with hQ
  set r := a j * (L j).y with hr
  set r' := a j * (L' j).y with hr'
  have e1 : remainder M μ Q r r = (r • signedConv ((L j).K - (L' j).K) (signedConv (L j).P (L' j).P) + (r - r') • (signedConv (signedConv (L' j).P (L' j).K) (L' j).P - (L' j).P) +
      ((L j).eta - (L' j).eta)).map displacementConfig - (jumps Q r μ - ((2 * r) • (signedConv ((L j).P - (L' j).P) Q - ((L j).P - (L' j).P))).map displacementConfig) := by
    rw [← profile_identity, ← map_sub_signed _ _ hd, map_add_signed _ _ hd, map_smul_signed r _ hd, ← h1.Pdot_eq, ← h2.Pdot_eq, remainder]
    refine VectorMeasure.ext fun s _ => ?_
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change _ = _ - ((((2 * r) • (signedConv ((L j).P - (L' j).P) Q - ((L j).P - (L' j).P))).map displacementConfig) s + _) - _
    ring
  rw [e1]
  refine (configNorm_sub_le (by norm_num) _ _).trans ?_
  rw [jumps_displacement _ _ (h.meanLaw_even j), add_zero, map_add_signed _ _ hd, map_add_signed _ _ hd, map_smul_signed _ _ hd, map_smul_signed _ _ hd]
  refine (configNorm_add_le (by norm_num) _ _).trans ((add_le_add ((configNorm_add_le (by norm_num) _ _).trans (add_le_add (configNorm_smul_le _ _) (configNorm_smul_le _ _))) le_rfl).trans ?_)
  have b1 : ‖r‖ₑ ≤ C * C := by rw [hr, enorm_mul]; exact mul_le_mul' h1.a_le h1.y_le
  have b2 : ‖r - r'‖ₑ ≤ C * ‖(L j).y - (L' j).y‖ₑ := by rw [hr, hr', ← mul_sub, enorm_mul]; exact mul_le_mul' h1.a_le le_rfl
  have b3 : configNorm ((signedConv ((L j).K - (L' j).K) (signedConv (L j).P (L' j).P)).map displacementConfig) ≤ D * (2 * C * (C * C)) * (e j ^ 2 * s j) := by
    have hk : displacementNorm ((L j).K - (L' j).K) ≤ 2 * C * (e j ^ 2 * s j) := by
      refine (displacementNorm_triangle _ (signedDiff heatLaw 0) _).trans ?_
      rw [displacementNorm_sub_comm (signedDiff heatLaw 0)]
      exact (add_le_add h1.K_near h2.K_near).trans_eq (by ring)
    refine (hc _ _).trans ((mul_le_mul' le_rfl (mul_le_mul' hk ((dOne_conv_le _ _).trans (mul_le_mul' h1.P_one h2.P_one)))).trans_eq (by ring))
  have b4 : configNorm ((signedConv (signedConv (L' j).P (L' j).K) (L' j).P - (L' j).P).map displacementConfig) ≤ ENNReal.ofReal K * (C * C * C + C) := by
    refine (hK _).2.trans (mul_le_mul' le_rfl ((cOne_displacement_le _).trans ((dOne_sub_le _ _).trans (add_le_add ?_ h2.P_one))))
    exact (dOne_conv_le _ _).trans (mul_le_mul' ((dOne_conv_le _ _).trans (mul_le_mul' h2.P_one h2.K_one)) h2.P_one)
  calc _ ≤ C * C * (D * (2 * C * (C * C)) * (e j ^ 2 * s j)) + C * ‖(L j).y - (L' j).y‖ₑ * (ENNReal.ofReal K * (C * C * C + C)) + displacementNorm ((L j).eta - (L' j).eta) :=
        add_le_add (add_le_add (mul_le_mul' b1 b3) (mul_le_mul' b2 b4)) le_rfl
    _ = C * C * (D * (2 * C * (C * C))) * (e j ^ 2 * s j) + C * (ENNReal.ofReal K * (C * C * C + C)) * ‖(L j).y - (L' j).y‖ₑ + 1 * displacementNorm ((L j).eta - (L' j).eta) := by ring
    _ ≤ A * (e j ^ 2 * s j) + A * ‖(L j).y - (L' j).y‖ₑ + A * displacementNorm ((L j).eta - (L' j).eta) := by
        refine add_le_add (add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' ?_ le_rfl)) (mul_le_mul' ?_ le_rfl)
        · rw [hA, add_assoc]; exact le_self_add
        · rw [hA, add_assoc]; exact le_self_add.trans (le_add_of_nonneg_left zero_le)
        · exact le_add_of_nonneg_left zero_le
    _ = _ := by ring

end Phi44Eps.Proofs.Compare
