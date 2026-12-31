module

public import YMFlow.M1.Proofs.ManySteps.Trunc
public import YMFlow.M1.Defs.Cstar
public import Mathlib.Analysis.Normed.Group.Tannery
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Laplace.Laplace01
import YMFlow.Lib.Series.Series03

/-!
# A form which vanishes on gradients vanishes on fields of polynomial growth

If `F` has a finite weighted norm and vanishes on gradients, and `W_1, …, W_l` are fields of
polynomial growth with `W_i = ∇ψ`, `ψ` of polynomial growth, then `Σ_es F(es)[W_1(e_1),…,W_l(e_l)] = 0`
(truncation to the balls and dominated convergence).
-/

@[expose] public section

noncomputable section

open YMFlow Filter Topology
open scoped ENNReal

namespace YMFlow.M1.ManySteps

variable {N : ℕ}

theorem growsPoly_uniform {l : ℕ} (W : Fin l → Field ℤ (Lie N)) (hW : ∀ s, GrowsPoly (W s)) :
    ∃ (C : ℝ) (q : ℕ), 0 ≤ C ∧ ∀ s e, ‖W s e‖ ≤ C * (1 + (pdist e.1 0 : ℝ)) ^ q := by
  choose C q hCq using hW
  refine ⟨∑ s, |C s|, Finset.univ.sup q, Finset.sum_nonneg fun s _ => abs_nonneg _, fun s e => ?_⟩
  have hr : 1 ≤ 1 + (pdist e.1 0 : ℝ) := by
    have : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
    linarith
  calc ‖W s e‖ ≤ C s * (1 + (pdist e.1 0 : ℝ)) ^ q s := hCq s e
    _ ≤ |C s| * (1 + (pdist e.1 0 : ℝ)) ^ q s := by
        gcongr; exact le_abs_self _
    _ ≤ (∑ s, |C s|) * (1 + (pdist e.1 0 : ℝ)) ^ q s := by
        have h1 : |C s| ≤ ∑ s, |C s| :=
          Finset.single_le_sum (f := fun s => |C s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
        have h2 : 0 ≤ (1 + (pdist e.1 0 : ℝ)) ^ q s := by positivity
        exact mul_le_mul_of_nonneg_right h1 h2
    _ ≤ (∑ s, |C s|) * (1 + (pdist e.1 0 : ℝ)) ^ (Finset.univ.sup q) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Finset.le_sup (f := q) (Finset.mem_univ s)))
          (Finset.sum_nonneg fun s _ => abs_nonneg _)

theorem exp_poly_bound {ν : ℝ} (hν : 0 < ν) {K : ℝ} (hK : 0 ≤ K) (Q l : ℕ) :
    ∃ K' : ℝ, ∀ r : ℝ, 0 ≤ r → (K * (1 + r) ^ Q) ^ l ≤ K' * Real.exp (ν * r) := by
  refine ⟨K ^ l * (((Q * l).factorial / ν ^ (Q * l)) * Real.exp ν), fun r hr => ?_⟩
  rw [mul_pow, ← pow_mul]
  calc K ^ l * (1 + r) ^ (Q * l)
      ≤ K ^ l * (((Q * l).factorial / ν ^ (Q * l) * Real.exp ν) * Real.exp (ν * r)) :=
        mul_le_mul_of_nonneg_left (Lib.Series.exp_poly_le hν r hr) (by positivity)
    _ = _ := by ring

theorem vanish_tsum {l : ℕ} {ν : ℝ} (hν : 0 < ν) (F : Form N l) (hF : F.onorm ν ≠ ⊤)
    (hv : F.VanishesOnGrad) (W : Fin l → Field ℤ (Lie N)) (hW : ∀ s, GrowsPoly (W s)) (i : Fin l)
    (ψ : Pt ℤ → Lie N) (hψ : GrowsPolyPt ψ) (hi : W i = grad ψ) :
    ∑' es : Fin l → Link ℤ, F es (fun s => W s (es s)) = 0 := by
  classical
  obtain ⟨Cψ, qψ, hψb⟩ := hψ
  have hCψ : 0 ≤ Cψ := (norm_nonneg (ψ 0)).trans (by simpa using hψb 0)
  obtain ⟨C, q, hC0, hCb⟩ := growsPoly_uniform W hW
  set K : ℝ := C + 2 * Cψ * 2 ^ qψ with hK
  set Q : ℕ := q + qψ with hQ
  have hK0 : 0 ≤ K := by positivity
  -- the truncated fields
  let X : ℕ → Fin l → Link ℤ → Lie N := fun n s e =>
    if s = i then grad (⇑(truncPt n ψ)) e else truncField n (W s) e
  have hXb : ∀ n s e, ‖X n s e‖ ≤ K * (1 + (pdist e.1 0 : ℝ)) ^ Q := by
    intro n s e
    set t : ℝ := 1 + (pdist e.1 0 : ℝ) with ht
    have hr : 1 ≤ t := by
      have : (0 : ℝ) ≤ pdist e.1 0 := Nat.cast_nonneg _
      linarith
    have ht0 : 0 ≤ t := by linarith
    have h1 : t ^ qψ ≤ t ^ Q := pow_le_pow_right₀ hr (by omega)
    have h1' : t ^ q ≤ t ^ Q := pow_le_pow_right₀ hr (by omega)
    have h2 : 0 ≤ 2 * Cψ * 2 ^ qψ := by positivity
    have h3 : 2 * Cψ * 2 ^ qψ * t ^ qψ ≤ K * t ^ Q := by
      have := mul_le_mul_of_nonneg_left h1 h2
      have h4 : 2 * Cψ * 2 ^ qψ * t ^ Q ≤ K * t ^ Q := by
        rw [hK]; nlinarith [pow_nonneg ht0 Q]
      linarith
    have h5 : C * t ^ q ≤ K * t ^ Q := by
      have := mul_le_mul_of_nonneg_left h1' hC0
      have h4 : C * t ^ Q ≤ K * t ^ Q := by
        rw [hK]; nlinarith [pow_nonneg ht0 Q, mul_nonneg h2 (pow_nonneg ht0 Q)]
      linarith
    simp only [X]
    split_ifs
    · exact (grad_bound (norm_truncPt_le hψb hCψ n) e).trans h3
    · exact (norm_truncField_le (hCb _) hC0 n e).trans h5
  -- the sums of the truncations vanish
  have hzero : ∀ n, ∑' es : Fin l → Link ℤ, F es (fun s => X n s (es s)) = 0 := by
    intro n
    have h := hv (fun s => truncField n (W s)) i (truncPt n ψ)
    rw [Lib.Gaussian.evalFin_eq_tsum] at h
    rw [← h]
    refine tsum_congr fun es => ?_
    congr 1
    funext s
    by_cases hs : s = i
    · subst hs
      simp [X, gradFin_apply]
    · simp [X, hs]
  -- the limit
  obtain ⟨K', hK'⟩ := exp_poly_bound hν hK0 Q l
  have hbound : Summable fun es : Fin l → Link ℤ => ‖F es‖ * (K * (1 + (tupleRadius es : ℝ)) ^ Q) ^ l := by
    refine Summable.of_nonneg_of_le (fun es => mul_nonneg (ContinuousMultilinearMap.opNorm_nonneg _)
      (pow_nonneg (by positivity) _)) (fun es => ?_) ((Lib.Series.summable_of_onorm_ne_top F hF).mul_left K')
    calc ‖F es‖ * (K * (1 + (tupleRadius es : ℝ)) ^ Q) ^ l
        ≤ ‖F es‖ * (K' * Real.exp (ν * tupleRadius es)) :=
          mul_le_mul_of_nonneg_left (hK' _ (Nat.cast_nonneg _)) (ContinuousMultilinearMap.opNorm_nonneg _)
      _ = K' * (Real.exp (ν * tupleRadius es) * ‖F es‖) := by ring
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (n : ℕ) (es : Fin l → Link ℤ) => F es (fun s => X n s (es s)))
    (g := fun es => F es (fun s => W s (es s))) hbound ?_ ?_
  · have h0 : Tendsto (fun n : ℕ => ∑' es : Fin l → Link ℤ, F es (fun s => X n s (es s))) atTop (𝓝 0) := by
      simp only [hzero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim h0
  · intro es
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.2 ⟨tupleRadius es + 1, fun n hn => ?_⟩
    show F es (fun s => W s (es s)) = F es (fun s => X n s (es s))
    congr 1
    funext s
    have hs : pdist (es s).1 0 + 1 ≤ n := (Nat.add_le_add_right (Lib.Laplace.tupleRadius_ge es s) 1).trans hn
    by_cases hsi : s = i
    · subst hsi
      simp only [X, if_true]
      rw [grad_truncPt n ψ (es s) hs, hi]
    · simp only [X, hsi, if_false, truncField_apply]
      rw [if_pos (by omega)]
  · refine Filter.Eventually.of_forall fun n es => ?_
    refine (F es).le_opNorm _ |>.trans ?_
    calc ‖F es‖ * ∏ s, ‖X n s (es s)‖
        ≤ ‖F es‖ * ∏ _s : Fin l, (K * (1 + (tupleRadius es : ℝ)) ^ Q) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun s _ => norm_nonneg _)
            fun s _ => (hXb n s (es s)).trans ?_) (ContinuousMultilinearMap.opNorm_nonneg _)
          gcongr
          exact_mod_cast Lib.Laplace.tupleRadius_ge es s
      _ = _ := by simp

end YMFlow.M1.ManySteps
