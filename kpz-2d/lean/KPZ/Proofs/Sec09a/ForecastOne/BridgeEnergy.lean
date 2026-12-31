module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Foundations.Bridge.Law
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Sec09a.ForecastOne.Gaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic.Linarith

/-!
# Energy of disjoint free-bridge increments

The covariance of disjoint increments of a planar bridge is the diagonal
matrix of increment lengths minus the correction for conditioning on the
endpoint. This yields the exponential moment in Step 1 of the proof of Lemma 9.11.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace KPZ.ForecastOne

private theorem lintegral_stdBridge {J : Type*} [Fintype J] (T : ℝ) (hT : 0 < T)
    (a b : J → unitInterval) (hab : ∀ j, a j ≤ b j)
    (hdisj : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hshort : ∀ j, T * ((b j : ℝ) - a j) ≤ 1 / 2) :
    ∫⁻ f : C(unitInterval, Plane), ENNReal.ofReal
      (Real.exp ((∑ j, ‖Real.sqrt T • (f (b j) - f (a j))‖ ^ 2) / 4)) ∂stdBridge ≤
      ENNReal.ofReal (4 / 3) ^ Fintype.card J := by
  classical
  let h := Foundations.stdBridge
  let X : J × Fin 2 → C(unitInterval, Plane) → ℝ :=
    fun i f => Real.sqrt T * (f (b i.1) i.2 - f (a i.1) i.2)
  have hg : IsGaussianProcess (fun (t : unitInterval × Fin 2) (f : C(unitInterval, Plane)) =>
      f t.1 t.2) stdBridge :=
    (h.isGaussianProcess.comp_right Prod.fst).comp_left fun t => EuclideanSpace.proj t.2
  have hXg : IsGaussianProcess X stdBridge := by
    refine hg.of_isGaussianProcess ?_
    intro i
    refine ⟨{(a i.1, i.2), (b i.1, i.2)}, Real.sqrt T •
      (ContinuousLinearMap.proj ⟨(b i.1, i.2), by simp⟩ -
        ContinuousLinearMap.proj ⟨(a i.1, i.2), by simp⟩), fun f => ?_⟩
    simp only [X, smul_apply, sub_apply,
      ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
  have hXm (i : J × Fin 2) : Measurable (X i) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i.2).continuous.measurable.comp
      (ContinuousMap.measurable_eval (b i.1))).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) i.2).continuous.measurable.comp
        (ContinuousMap.measurable_eval (a i.1)))).const_mul _
  have hxlp (i : J × Fin 2) : MemLp (X i) 2 stdBridge := (hXg.hasGaussianLaw_eval i).memLp_two
  have hm (t : unitInterval) (i : Fin 2) : (∫ f, f t i ∂stdBridge) = 0 := by
    change (∫ f, (EuclideanSpace.proj (𝕜 := ℝ) i) (f t) ∂stdBridge) = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (h.isGaussianProcess.hasGaussianLaw_eval t).integrable, h.integral_eval]
    exact map_zero (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hm₀ (i : J × Fin 2) : (∫ f, X i f ∂stdBridge) = 0 := by
    simp only [X, integral_const_mul]
    rw [integral_sub ((hg.hasGaussianLaw_eval (b i.1, i.2)).integrable)
      ((hg.hasGaussianLaw_eval (a i.1, i.2)).integrable), hm, hm, sub_zero, mul_zero]
  let d : J → ℝ := fun i => (b i : ℝ) - a i
  have hcov (i j : J × Fin 2) : covariance (X i) (X j) stdBridge =
      (if i = j then T * d i.1 else 0) -
        (if i.2 = j.2 then T * d i.1 * d j.1 else 0) := by
    rw [covariance_eq_sub (hxlp i) (hxlp j), hm₀, hm₀, mul_zero, sub_zero]
    have hprod (s t : unitInterval) :
        Integrable (fun f : C(unitInterval, Plane) => f s i.2 * f t j.2) stdBridge :=
      (hg.hasGaussianLaw_eval (s, i.2)).memLp_two.integrable_mul
        (hg.hasGaussianLaw_eval (t, j.2)).memLp_two
    change (∫ f, X i f * X j f ∂stdBridge) = _
    have hexp : (fun f => X i f * X j f) = fun f =>
        T * ((f (b i.1) i.2 * f (b j.1) j.2 - f (a i.1) i.2 * f (b j.1) j.2) -
             (f (b i.1) i.2 * f (a j.1) j.2 - f (a i.1) i.2 * f (a j.1) j.2)) := by
      funext f
      change (Real.sqrt T * _) * (Real.sqrt T * _) = _
      rw [mul_mul_mul_comm (Real.sqrt T) _ (Real.sqrt T), Real.mul_self_sqrt hT.le]
      ring
    let F (s t : unitInterval) (f : C(unitInterval, Plane)) := f s i.2 * f t j.2
    have hexp' : (fun f => X i f * X j f) = fun f =>
        T * ((F (b i.1) (b j.1) f - F (a i.1) (b j.1) f) -
          (F (b i.1) (a j.1) f - F (a i.1) (a j.1) f)) := hexp
    have hs (t : unitInterval) :
        Integrable (fun f => F (b i.1) t f - F (a i.1) t f) stdBridge :=
      (hprod (b i.1) t).sub (hprod (a i.1) t)
    rw [hexp', integral_const_mul, integral_sub (hs (b j.1)) (hs (a j.1))]
    rw [integral_sub (hprod (b i.1) (b j.1)) (hprod (a i.1) (b j.1)),
      integral_sub (hprod (b i.1) (a j.1)) (hprod (a i.1) (a j.1))]
    simp only [h.integral_coord_mul]
    by_cases hc : i.2 = j.2
    · simp only [hc, ite_true]
      by_cases ht : i.1 = j.1
      · have hij : i = j := Prod.ext ht hc
        subst j
        simp only [ite_true, min_self, d]
        rw [min_eq_left (show (a i.1 : ℝ) ≤ b i.1 from hab i.1), min_eq_right
          (show (a i.1 : ℝ) ≤ b i.1 from hab i.1)]
        ring
      · have hij : i ≠ j := fun e => ht (congrArg Prod.fst e)
        simp only [hij, ite_false, d]
        have hi : (a i.1 : ℝ) ≤ b i.1 := hab i.1
        have hj : (a j.1 : ℝ) ≤ b j.1 := hab j.1
        rcases hdisj _ _ ht with h₁ | h₂
        · have hb : (b i.1 : ℝ) ≤ a j.1 := h₁
          rw [min_eq_left (hb.trans hj), min_eq_left (hi.trans (hb.trans hj)),
            min_eq_left hb, min_eq_left (hi.trans hb)]
          ring
        · have hb : (b j.1 : ℝ) ≤ a i.1 := h₂
          rw [min_eq_right (hb.trans hi), min_eq_right hb, min_eq_right (hj.trans (hb.trans hi)),
            min_eq_right (hj.trans hb)]
          ring
    · have hij : i ≠ j := fun e => hc (congrArg Prod.snd e)
      simp only [hc, hij, ite_false, sub_zero, mul_zero]
  have hv (u : J × Fin 2 → ℝ) :
      variance (fun f => ∑ i, u i * X i f) stdBridge ≤ (∑ i, u i ^ 2) / 2 := by
    have hu₂ : ∀ i, MemLp (fun f => u i * X i f) 2 stdBridge := fun i => (hxlp i).const_mul _
    rw [← covariance_self (memLp_finsetSum _ fun i _ => hu₂ i).aemeasurable,
      covariance_fun_sum_fun_sum hu₂ hu₂]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov, mul_sub]
    simp_rw [Finset.sum_sub_distrib]
    have hdiag : (∑ i : J × Fin 2, ∑ j : J × Fin 2,
        u i * (u j * (if i = j then T * d i.1 else 0))) =
        ∑ i : J × Fin 2, u i ^ 2 * (T * d i.1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_ite, pow_two, mul_assoc]
    have hcorr : (∑ i : J × Fin 2, ∑ j : J × Fin 2,
        u i * (u j * (if i.2 = j.2 then T * d i.1 * d j.1 else 0))) =
        T * ∑ c : Fin 2, (∑ j : J, u (j, c) * d j) ^ 2 := by
      simp only [Fintype.sum_prod_type, mul_ite, mul_zero]
      simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hdiag, hcorr]
    have hbound : (∑ i : J × Fin 2, u i ^ 2 * (T * d i.1)) ≤ (∑ i, u i ^ 2) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hshort i.1)
        (sq_nonneg (u i))).trans_eq (by ring)
    exact (sub_le_self _ (mul_nonneg hT.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans hbound
  have hb := lintegral_exp_sum_sq_le hXm
    (fun u => by
      have hu : HasGaussianLaw (fun f => ∑ i, u i • X i f) stdBridge :=
        (hXg.smul u).hasGaussianLaw_fun_sum
      simpa only [smul_eq_mul] using hu)
    (fun u => by
      rw [integral_finsetSum _ (fun i _ => ((hxlp i).integrable one_le_two).const_mul _)]
      simp only [integral_const_mul, hm₀, mul_zero, Finset.sum_const_zero]) hv
  have he (f : C(unitInterval, Plane)) :
      (∑ j, ‖Real.sqrt T • (f (b j) - f (a j))‖ ^ 2) = ∑ i, X i f ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [X, EuclideanSpace.real_norm_sq_eq, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  simp_rw [he]
  refine hb.trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm, pow_mul, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3)]

/-- Exponential increment energy for disjoint intervals of lengths at most one half. -/
public theorem lintegral_bridge_energy {J : Type*} [Fintype J] (T : ℝ) (hT : 0 < T)
    (a b : J → ℝ) (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) (hb : ∀ j, b j ≤ T)
    (hdisj : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i)
    (hshort : ∀ j, b j - a j ≤ 1 / 2) :
    ∫⁻ f : Path, ENNReal.ofReal
      (Real.exp ((∑ j, ‖f (b j) - f (a j)‖ ^ 2) / 4)) ∂bridge 0 T 0 0 ≤
      ENNReal.ofReal (4 / 3) ^ Fintype.card J := by
  have haT (i : J) : a i ≤ T := (hab i).trans (hb i)
  have hb₀ (i : J) : 0 ≤ b i := (ha i).trans (hab i)
  let a' (i : J) : unitInterval := ⟨a i / T, div_nonneg (ha i) hT.le, (div_le_one hT).2 (haT i)⟩
  let b' (i : J) : unitInterval := ⟨b i / T, div_nonneg (hb₀ i) hT.le, (div_le_one hT).2 (hb i)⟩
  have he (f : C(unitInterval, Plane)) (j : J) :
      bridgePath 0 T 0 0 f (b j) - bridgePath 0 T 0 0 f (a j) =
        Real.sqrt T • (f (b' j) - f (a' j)) := by
    simp only [bridgePath, sub_zero, smul_zero, zero_add, ContinuousMap.coe_mk]
    rw [Set.projIcc_of_mem zero_le_one (b' j).property, Set.projIcc_of_mem zero_le_one
      (a' j).property, smul_sub]
  rw [bridge, lintegral_map]
  · simp_rw [he]
    refine lintegral_stdBridge T hT a' b' (fun j => div_le_div_of_nonneg_right (hab j) hT.le)
      (fun i j hij => (hdisj i j hij).imp (fun h => div_le_div_of_nonneg_right h hT.le)
        (fun h => div_le_div_of_nonneg_right h hT.le)) (fun j => ?_)
    change T * (b j / T - a j / T) ≤ _
    rw [← sub_div, mul_div_cancel₀ _ hT.ne']
    exact hshort j
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Finset.measurable_sum _ fun j _ =>
        ((ContinuousMap.measurable_eval (b j)).sub (ContinuousMap.measurable_eval (a j))).norm.pow_const 2).div_const _))
  · have hm : Measurable (fun f : C(unitInterval, Plane) => (((0, 0) : Plane × Plane), f)) :=
      measurable_const.prodMk measurable_id
    exact (Foundations.Measurability.measurable_bridgePath 0 T).comp
      (f := fun f : C(unitInterval, Plane) => (((0, 0) : Plane × Plane), f)) hm

end KPZ.ForecastOne
