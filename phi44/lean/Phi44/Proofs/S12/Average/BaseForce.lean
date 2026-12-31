module

public import Phi44.Statements.S12.ResponseIdentities
import Phi44.Proofs.S12.OneForm.L2Calculus
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.WeakLinear
import Mathlib.Tactic.Linarith

/-!
# Recovering the base force bound from the response estimates

The norm estimate from (S4) used at paper line 4239 can also be recovered
from (e.entry) and (e.gradZ) by letting the response length tend to zero.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace Phi44.Proofs.Average

open TwoGrad

private theorem scalar_pair_le {I : Type*} {μ : Measure (I → ℝ)}
    {v w : (I → ℝ) → ℂ} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    ‖l2Inner μ v w‖ ≤ ‖hv.toLp v‖ * ‖hw.toLp w‖ := by
  rw [scalar_pairing_eq hv hw]
  exact norm_inner_le_norm _ _

private theorem lp_norm_le_of_sqNorm {I : Type*} {μ : Measure (I → ℝ)}
    {f : (I → ℝ) → ℂ} (hf : MemLp f 2 μ) {a : ℝ} (ha : 0 ≤ a)
    (h : sqNorm μ f ≤ ENNReal.ofReal (a ^ 2)) : ‖hf.toLp f‖ ≤ a := by
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (sq_nonneg _), scalar_sqNorm_eq hf] at hh
  exact (sq_le_sq₀ (norm_nonneg _) ha).mp hh

private theorem vector_pair_le {I : Type*} [Fintype I] {μ : Measure (I → ℝ)}
    {V W : (I → ℝ) → I → ℂ} (hV : ∀ i, MemLp (fun φ => V φ i) 2 μ)
    (hW : ∀ i, MemLp (fun φ => W φ i) 2 μ) {a : ℝ} (ha : 0 ≤ a)
    (h : sqNormField μ W ≤ ENNReal.ofReal (a ^ 2)) :
    ‖l2InnerField μ V W‖ ≤ (∑ i, ‖(hV i).toLp (fun φ => V φ i)‖) * a := by
  classical
  have hrow (i : I) : sqNorm μ (fun φ => W φ i) ≤ sqNormField μ W := by
    apply lintegral_mono
    intro φ
    exact Finset.single_le_sum (f := fun j => ‖W φ j‖ₑ ^ 2)
      (fun _ _ => zero_le) (Finset.mem_univ i)
  unfold l2InnerField
  rw [integral_finsetSum _ (fun i _ => OneForm.integrableInner (hV i) (hW i)), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (scalar_pair_le (hV i) (hW i)).trans
    (mul_le_mul_of_nonneg_left (lp_norm_le_of_sqNorm (hW i) ha ((hrow i).trans h)) (norm_nonneg _))

/-- Uniform short-length bounds control the limit of their weak generators.
Here (P) is the score of the linear wave, (aX) its projection onto the wave,
and (F=P-aX) the projected force. -/
public theorem projected_force_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    {μ : Measure (I → ℝ)}
    {X P : (I → ℝ) → ℂ} {c : I → ℂ} {a : ℝ}
    {Z : ℝ → (I → ℝ) → ℂ} {G : ℝ → (I → ℝ) → I → ℂ}
    {W : ℝ → (I → ℝ) → ℂ}
    (hX : IsWeakGenerator μ X (fun _ => c) (fun φ => -P φ))
    (hgen : ∀ r : ℝ, 0 < r →
      IsWeakGenerator μ (Z r) (G r) (fun φ => -(a : ℂ) * X φ + ((r ^ 2)⁻¹ : ℝ) * W r φ))
    (hW : ∀ r : ℝ, 0 < r → MemLp (W r) 2 μ)
    (F : (I → ℝ) → ℂ) (hF : F = fun φ => P φ - (a : ℂ) * X φ)
    (V : (I → ℝ) → I → ℂ) (hV : IsWeakGrad μ F V)
    (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hWr : ∀ r : ℝ, 0 < r → sqNorm μ (W r) ≤ ENNReal.ofReal ((B * r ^ 2) ^ 2))
    (hGr : ∀ r : ℝ, 0 < r →
      sqNormField μ (fun φ i => c i - G r φ i) ≤ ENNReal.ofReal ((K * r) ^ 2)) :
    ‖hV.1.toLp F‖ ≤ B := by
  let L := ‖hV.1.toLp F‖
  let D := ∑ i, ‖(hV.2.1 i).toLp (fun φ => V φ i)‖
  have hL : 0 ≤ L := norm_nonneg _
  have hself : ‖l2Inner μ F F‖ = L ^ 2 := by
    rw [scalar_pairing_eq hV.1 hV.1, ← inner_self_re_eq_norm, inner_self_eq_norm_sq]
  have hineq (r : ℝ) (hr : 0 < r) : L ^ 2 ≤ D * K * r + L * B := by
    let h := hgen r hr
    let U := fun φ i => c i - G r φ i
    have hu : ∀ i, MemLp (fun φ => U φ i) 2 μ := fun i =>
      (hX.1.2.1 i).sub (h.1.2.1 i)
    have hP : MemLp P 2 μ := by simpa only [Pi.neg_def, neg_neg] using hX.2.1.neg
    have hFX : l2InnerField μ V (fun _ => c) = l2Inner μ F P := by
      have hh := hX.2.2 F V hV
      have hi := integral_neg (μ := μ) (fun φ => conj (F φ) * P φ)
      simpa only [l2Inner, mul_neg, hi, neg_neg] using hh
    have hj : l2Inner μ F F = l2InnerField μ V U - ((r ^ 2)⁻¹ : ℝ) * l2Inner μ F (W r) := by
      have hh := h.2.2 F V hV
      have hMul (p q : ℂ) (f w : (I → ℝ) → ℂ) (hf : MemLp f 2 μ) (hw : MemLp w 2 μ) :
          l2Inner μ F (fun φ => p * f φ + q * w φ) =
            p * l2Inner μ F f + q * l2Inner μ F w := by
        unfold l2Inner
        simp_rw [mul_add, mul_left_comm (conj (F _))]
        rw [integral_add ((OneForm.integrableInner hV.1 hf).const_mul p)
          ((OneForm.integrableInner hV.1 hw).const_mul q), integral_const_mul, integral_const_mul]
      rw [hMul _ _ _ _ hX.1.1 (hW r hr)] at hh
      have he : l2InnerField μ V U = l2InnerField μ V (fun _ => c) - l2InnerField μ V (G r) := by
        simpa only [U, one_mul, neg_one_mul, sub_eq_add_neg] using
          l2InnerField_lincomb hV.2.1 hX.1.2.1 h.1.2.1 (1 : ℂ) (-1)
      have hFF : l2Inner μ F F = l2Inner μ F P - (a : ℂ) * l2Inner μ F X := by
        conv_lhs => arg 3; rw [hF, show (fun φ => P φ - (a : ℂ) * X φ) =
          fun φ => (1 : ℂ) * P φ + (-(a : ℂ)) * X φ by funext φ; ring]
        rw [hMul _ _ _ _ hP hX.1.1, one_mul, neg_mul, sub_eq_add_neg]
      rw [hFF, he, hFX, hh]
      ring
    have hw : ‖l2Inner μ F (W r)‖ ≤ L * (B * r ^ 2) :=
      (scalar_pair_le hV.1 (hW r hr)).trans (mul_le_mul_of_nonneg_left
        (lp_norm_le_of_sqNorm (hW r hr) (by positivity) (hWr r hr)) hL)
    rw [← hself, hj]
    calc
      _ ≤ ‖l2InnerField μ V U‖ + ‖(((r ^ 2)⁻¹ : ℝ) : ℂ) * l2Inner μ F (W r)‖ := norm_sub_le _ _
      _ ≤ D * (K * r) + (r ^ 2)⁻¹ * (L * (B * r ^ 2)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact add_le_add (vector_pair_le hV.2.1 hu (mul_nonneg hK hr.le) (hGr r hr))
          (mul_le_mul_of_nonneg_left hw (by positivity))
      _ = D * K * r + L * B := by field_simp [hr.ne']
  have hlim : L ^ 2 ≤ L * B := by
    have hh : Tendsto (fun r : ℝ => D * K * r + L * B) (𝓝[>] 0) (𝓝 (L * B)) := by
      have hc : Continuous (fun r : ℝ => D * K * r + L * B) := by fun_prop
      have hc' : Tendsto (fun r : ℝ => D * K * r + L * B) (𝓝[>] 0) (𝓝 (D * K * 0 + L * B)) :=
        hc.continuousWithinAt
      simpa only [mul_zero, zero_add] using hc'
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hh
      (Filter.mem_of_superset self_mem_nhdsWithin fun r hr => hineq r hr)
  change L ≤ B
  by_contra! h
  have ht := mul_lt_mul_of_pos_left h (hB.trans_lt h)
  nlinarith only [ht, hlim]

end Phi44.Proofs.Average
