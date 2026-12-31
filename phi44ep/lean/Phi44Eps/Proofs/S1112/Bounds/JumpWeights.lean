module

public import Phi44Eps.Proofs.S1112.Bounds.VertexIntegrated
public import Phi44Eps.Proofs.S1112.Bounds.VertexWeights
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pair weights under single-point displacements

Paper lines 4486–4492. Evenness cancels the mixed term in the second
moment. Only two of the four displacements affect the inverse-square
weight of the distinguished pair.
-/

open MeasureTheory Set Finset
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.Bounds

@[expose] public noncomputable def squareWeight (x : Space) : ℝ≥0∞ := ‖x‖ₑ ^ 2
@[expose] public noncomputable def pairSquare (z : Fin 4 → Space) : ℝ≥0∞ := squareWeight (z 0 - z 1)
@[expose] public noncomputable def pairInverse (z : Fin 4 → Space) : ℝ≥0∞ := inverseSquare (z 0 - z 1)

public theorem squareWeight_measurable : Measurable squareWeight := by unfold squareWeight; fun_prop
public theorem pairSquare_measurable : Measurable pairSquare := squareWeight_measurable.comp (by fun_prop)
public theorem pairInverse_measurable : Measurable pairInverse := inverseSquare_measurable.comp (by fun_prop)

public theorem pairSquare_pin (z : Fin 4 → Space) : pairSquare (pinConfig z) = pairSquare z := by simp [pairSquare, pinConfig]
public theorem pairInverse_pin (z : Fin 4 → Space) : pairInverse (pinConfig z) = pairInverse z := by simp [pairInverse, pinConfig]
public theorem pairSquare_neg (z : Fin 4 → Space) : pairSquare (-z) = pairSquare z := by
  rw [pairSquare, pairSquare, squareWeight, squareWeight, Pi.neg_apply, Pi.neg_apply, show -z 0 - -z 1 = -(z 0 - z 1) by abel, enorm_neg]
public theorem pairInverse_neg (z : Fin 4 → Space) : pairInverse (-z) = pairInverse z := by
  rw [pairInverse, pairInverse, inverseSquare, inverseSquare, Pi.neg_apply, Pi.neg_apply, show -z 0 - -z 1 = -(z 0 - z 1) by abel, enorm_neg]

public theorem pairSquare_hom (t : ℝ) (ht : 0 < t) (z : Fin 4 → Space) : pairSquare (fun i => t • z i) = ENNReal.ofReal (t ^ (2 : ℝ)) * pairSquare z := by
  rw [pairSquare, pairSquare, squareWeight, squareWeight, ← smul_sub, enorm_smul, mul_pow, Real.enorm_eq_ofReal ht.le, Real.rpow_two, ENNReal.ofReal_pow ht.le]

public theorem pairInverse_hom (t : ℝ) (ht : 0 < t) (z : Fin 4 → Space) : pairInverse (fun i => t • z i) = ENNReal.ofReal (t ^ (-2 : ℝ)) * pairInverse z := by
  rw [pairInverse, pairInverse, inverseSquare, inverseSquare, ← smul_sub, enorm_smul, mul_pow, Real.enorm_eq_ofReal ht.le, ENNReal.mul_inv, ← ENNReal.ofReal_pow ht.le, Real.rpow_neg ht.le, Real.rpow_two, ENNReal.ofReal_inv_of_pos (by positivity)] <;> first | exact Or.inl (by positivity) | exact Or.inl (by finiteness)

private theorem squareWeight_eq (x : Space) : squareWeight x = ENNReal.ofReal (‖x‖ ^ 2) := by rw [squareWeight, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

public theorem even_square_shift (N : Measure Space) [IsFiniteMeasure N] (hN : IsEvenMeasure N) (v : Space) :
    ∫⁻ x, squareWeight (v + x) ∂N = N univ * squareWeight v + ∫⁻ x, squareWeight x ∂N := by
  have hm : Measurable (fun x : Space => squareWeight (v + x)) := squareWeight_measurable.comp (by fun_prop)
  have he : ∫⁻ x, squareWeight (v + x) ∂N = ∫⁻ x, squareWeight (v - x) ∂N := by
    conv_lhs => rw [← show N.map (fun x => -x) = N from hN, lintegral_map hm measurable_neg]
    simp only [sub_eq_add_neg]
  have hp (x : Space) : squareWeight (v + x) + squareWeight (v - x) = 2 * (squareWeight v + squareWeight x) := by
    simp only [squareWeight_eq]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    calc
      _ = ENNReal.ofReal (2 * (‖v‖ ^ 2 + ‖x‖ ^ 2)) := by congr 1; rw [norm_add_sq_real, norm_sub_sq_real]; ring
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hh : 2 * (∫⁻ x, squareWeight (v + x) ∂N) = 2 * (N univ * squareWeight v + ∫⁻ x, squareWeight x ∂N) := by
    calc
      _ = (∫⁻ x, squareWeight (v + x) ∂N) + ∫⁻ x, squareWeight (v - x) ∂N := by rw [he, two_mul]
      _ = ∫⁻ x, (squareWeight (v + x) + squareWeight (v - x)) ∂N := (lintegral_add_left hm _).symm
      _ = _ := by
        simp_rw [hp]
        have hme : Measurable (fun x => squareWeight v + squareWeight x) := measurable_const.add squareWeight_measurable
        rw [lintegral_const_mul _ hme, lintegral_add_left measurable_const, lintegral_const, mul_comm (squareWeight v)]
  exact (ENNReal.mul_left_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp (by simpa only [mul_comm (2 : ℝ≥0∞)] using hh)

private theorem displace_meas (i : Fin 4) : Measurable (fun p : (Fin 4 → Space) × Space => pinConfig (p.1 + Pi.single i p.2)) := by
  unfold pinConfig
  refine Measurable.of_eval fun j => ?_
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases hj : j = i <;> by_cases h0 : (0 : Fin 4) = i <;> simp only [hj, h0, ite_true, ite_false] <;> fun_prop

private theorem pair_displacement (i : Fin 4) (z : Fin 4 → Space) (x : Space) :
    pinConfig (z + Pi.single i x) 0 - pinConfig (z + Pi.single i x) 1 =
      (z 0 - z 1) + (if i = 0 then x else if i = 1 then -x else 0) := by
  fin_cases i <;> simp [pinConfig] <;> abel

public theorem displace_square_bound (i : Fin 4) (N : Measure Space) [IsFiniteMeasure N] (M : Measure (Fin 4 → Space)) [IsFiniteMeasure M]
    (hN : IsEvenMeasure N) : ∫⁻ z, pairSquare z ∂displacePoint i N M ≤
      N univ * (∫⁻ z, pairSquare z ∂M) + (∫⁻ x, squareWeight x ∂N) * M univ := by
  have hm : Measurable (fun a : (Fin 4 → Space) × Space => pairSquare (pinConfig (a.1 + Pi.single i a.2))) := pairSquare_measurable.comp (displace_meas i)
  rw [displacePoint, lintegral_map pairSquare_measurable (displace_meas i), lintegral_prod _ hm.aemeasurable]
  have hh (z : Fin 4 → Space) : ∫⁻ x, pairSquare (pinConfig (z + Pi.single i x)) ∂N ≤ N univ * pairSquare z + ∫⁻ x, squareWeight x ∂N := by
    simp only [pairSquare, pair_displacement]
    fin_cases i
    · simpa using (even_square_shift N hN (z 0 - z 1)).le
    · norm_num
      have he : ∫⁻ x, squareWeight (z 0 - z 1 + -x) ∂N = ∫⁻ x, squareWeight (z 0 - z 1 + x) ∂N := by
        have hm' : Measurable (fun x => squareWeight (z 0 - z 1 + x)) := squareWeight_measurable.comp (by fun_prop)
        conv_rhs => rw [← show N.map (fun x => -x) = N from hN, lintegral_map hm' measurable_neg]
      rw [he, even_square_shift N hN]
    · norm_num
      exact (mul_comm _ _).le.trans le_self_add
    · norm_num
      exact (mul_comm _ _).le.trans le_self_add
  refine (lintegral_mono hh).trans_eq ?_
  have hme : Measurable (fun z => N univ * pairSquare z) := measurable_const.mul pairSquare_measurable
  rw [lintegral_add_left hme, lintegral_const_mul _ pairSquare_measurable, lintegral_const]

public theorem displace_inverse_bound (i : Fin 4) (N : Measure Space) [IsFiniteMeasure N] (M : Measure (Fin 4 → Space)) [IsFiniteMeasure M]
    {B : ℝ≥0∞} (hN : IsEvenMeasure N) (hB : ∀ v : Space, ∫⁻ x, inverseSquare (v + x) ∂N ≤ B) :
    ∫⁻ z, pairInverse z ∂displacePoint i N M ≤ if i = 0 ∨ i = 1 then B * M univ else N univ * ∫⁻ z, pairInverse z ∂M := by
  have hm : Measurable (fun a : (Fin 4 → Space) × Space => pairInverse (pinConfig (a.1 + Pi.single i a.2))) := pairInverse_measurable.comp (displace_meas i)
  rw [displacePoint, lintegral_map pairInverse_measurable (displace_meas i), lintegral_prod _ hm.aemeasurable]
  have hh (z : Fin 4 → Space) : ∫⁻ x, pairInverse (pinConfig (z + Pi.single i x)) ∂N ≤ if i = 0 ∨ i = 1 then B else N univ * pairInverse z := by
    simp only [pairInverse, pair_displacement]
    fin_cases i
    · simpa using hB (z 0 - z 1)
    · norm_num
      have he : ∫⁻ x, inverseSquare (z 0 - z 1 + -x) ∂N = ∫⁻ x, inverseSquare (z 0 - z 1 + x) ∂N := by
        have hm' : Measurable (fun x => inverseSquare (z 0 - z 1 + x)) := inverseSquare_measurable.comp (by fun_prop)
        conv_rhs => rw [← show N.map (fun x => -x) = N from hN, lintegral_map hm' measurable_neg]
      rw [he]
      exact hB _
    · simp [lintegral_const, mul_comm]
    · simp [lintegral_const, mul_comm]
  refine (lintegral_mono hh).trans_eq ?_
  split_ifs
  · rw [lintegral_const]
  · rw [lintegral_const_mul _ pairInverse_measurable]

public theorem jumpSum_square_bound (N : Measure Space) [IsFiniteMeasure N] (R S : Measure (Fin 4 → Space)) [IsFiniteMeasure R] [IsFiniteMeasure S]
    (hN : IsEvenMeasure N) : ∫⁻ z, pairSquare z ∂vertexJumpSum N R S ≤
      4 * N univ * (∫⁻ z, pairSquare z ∂R) + 4 * (∫⁻ x, squareWeight x ∂N) * R univ + ∫⁻ z, pairSquare z ∂S := by
  rw [vertexJumpSum, lintegral_add_measure, lintegral_finsetSum_measure]
  refine add_le_add ((sum_le_sum fun i _ => displace_square_bound i N R hN).trans_eq ?_) le_rfl
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

public theorem jumpSum_inverse_bound (N : Measure Space) [IsFiniteMeasure N] (R S : Measure (Fin 4 → Space)) [IsFiniteMeasure R] [IsFiniteMeasure S]
    {B : ℝ≥0∞} (hN : IsEvenMeasure N) (hB : ∀ v : Space, ∫⁻ x, inverseSquare (v + x) ∂N ≤ B) :
    ∫⁻ z, pairInverse z ∂vertexJumpSum N R S ≤ 2 * N univ * (∫⁻ z, pairInverse z ∂R) + 2 * B * R univ + ∫⁻ z, pairInverse z ∂S := by
  rw [vertexJumpSum, lintegral_add_measure, lintegral_finsetSum_measure]
  refine add_le_add ((sum_le_sum fun i _ => displace_inverse_bound i N R hN hB).trans_eq ?_) le_rfl
  rw [Fin.sum_univ_four]
  norm_num
  ring

end Phi44Eps.Proofs.Bounds
