module

public import KPZ.Proofs.Sec06.Expansion.ControlledRows
public import KPZ.Proofs.Sec06.Expansion.IntervalComparison
import KPZ.Proofs.Sec06.Futures.ProfileKernel
import KPZ.Proofs.Sec06.OneStep.Normalize
import KPZ.Proofs.Sec06.OneStep.Units

/-! Exact Gaussian domination for the interval coefficients, including
smoothing times beyond the saturation scale (Step 5 of the proof of Theorem 6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Futures Trial OneStep

/-- Single-period Gaussian control of a transfer coefficient, with the
one-step increment as the time unit. -/
public theorem controlledInterval_same (η : Mollifier) {l : ℝ≥0∞}
    (hlt : l < ⊤) {d s S : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hs : 0 < s) (hδ : 1 ≤ S-s)
    (hl' : 1 ≤ l.toReal/Real.sqrt (S-s))
    (D : ℕ → ℝ) (hD : ∀ j, D j ∈ Ioc (0:ℝ) 1) {m : ℕ} (a : ℕ) (b : Fin (a+1) → ℝ)
    (F : PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures m)
    (hF : ∀ ν, IsProjectedMeasure l ν → IsProjectedMeasure l (F ν) ∧
      ∀ f ∈ unitTests l m, integrateSigned (F ν) f =
        ∑ q, b q * integrateSigned ν (intervalTrialTerm η d l s S D a f q))
    (M : Fin (a+1) → ℝ) {C : ℝ} (hC : 0 < C) (hSum : ∑ q, |b q| * M q ≤ C)
    (hrows : ∀ q : Fin (a+1),
      let δ := S-s
      let z := Real.sqrt δ
      let l' := ENNReal.ofReal (l.toReal/z)
      ∀ {g : (Fin m → Plane) → ℝ}, Measurable g → IsPeriodicTest l' g →
        ∀ U, 0 < U → (∀ X, |g X| ≤ U) →
          let R := profileTrialTest η (d/z) l' (s/δ) D g q 1 0
          (∀ X, |R X| ≤ M q * U) ∧
          (∫ X, |R X| ∂freeTupleLaw (m+2*(q:ℕ)) (s/δ+1)) ≤
            M q * (∫ X, |g X| ∂freeTupleLaw m (s/δ))) :
    ControlledMap l l (freeTupleLaw m s) (freeTupleLaw (m+2*a) S) F F C 0 := by
  refine controlledMap_of_rows hC (fun ν hν => (hF ν hν).1) (fun ν hν => (hF ν hν).1) ?_
  intro f hf g hg
  let δ := S-s
  let z := Real.sqrt δ
  let l' := ENNReal.ofReal (l.toReal/z)
  have hδ₀ : 0 < δ := zero_lt_one.trans_le hδ
  have hS : 0 < S := by linarith only [hs,hδ]
  have hz : 0 < z := Real.sqrt_pos.mpr hδ₀
  have hz₁ : 1 ≤ z := by dsimp only [z]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ
  have hzsq : z^2 = δ := Real.sq_sqrt hδ₀.le
  have hτ : S/z^2 = s/δ+1 := by rw [hzsq]; dsimp only [δ]; field_simp; ring
  have hs' : 0 < s/δ := div_pos hs hδ₀
  have hd' : d/z ≤ 1 := (div_le_self hd.le hz₁).trans hd₁
  have hl'₀ : 0 < l' := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hl')
  have hlEq : l' = l / ENNReal.ofReal z := normalizedPeriod hlt hz
  let f' (X : Fin m → Plane) := f (z • X)
  let g' (X : Fin m → Plane) := g (z • X)
  have hf' : Measurable f' := hf.1.comp (continuous_const_smul z).measurable
  have hg' : Measurable g' := hg.1.comp (continuous_const_smul z).measurable
  have hfp' : IsPeriodicTest l' f' := by rw [hlEq]; exact periodic_test_rescale hz hf.2.1
  have hgp' : IsPeriodicTest l' g' := by rw [hlEq]; exact periodic_test_rescale hz hg.2.1
  let U (q : Fin (a+1)) := intervalTrialTerm η d l s S D a f q
  let V (q : Fin (a+1)) := intervalTrialTerm η d l s S D a g q
  let P (q : Fin (a+1)) (h : (Fin m → Plane) → ℝ) := profileTrialTest η (d/z) l' (s/δ) D h q 1 0
  let e (q : Fin (a+1)) : Fin (m+2*(q:ℕ)) ↪ Fin (m+2*a) := ⟨Fin.castLE (by omega),Fin.castLE_injective _⟩
  let p (q : Fin (a+1)) (X : Fin (m+2*a) → Plane) := z⁻¹ • (X ∘ e q)
  have he (q : Fin (a+1)) : Measurable (fun X : Fin (m+2*a) → Plane => X ∘ e q) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (e q i)
  have hp (q : Fin (a+1)) : Measurable (p q) := (continuous_const_smul z⁻¹).measurable.comp (he q)
  have hu (q : Fin (a+1)) :
      Measurable (U q) ∧ IsPeriodicTest l (U q) := by
    have hh := profile_measurable_periodic η (div_pos hd hz) hd' hl'₀ ENNReal.ofReal_lt_top
      (s/δ) D (fun q => (hD q).1) hf' hfp' q 0
    have hm : Measurable (P q f') :=
      hh.1.comp ((measurable_const (a := (1:ℝ))).prodMk measurable_id)
    have hper : IsPeriodicTest (l / ENNReal.ofReal z) (P q f') := hlEq ▸ hh.2 1
    exact ⟨hm.comp (hp q),fun β hβ X =>
      periodic_test_unscale hz hper (β ∘ e q) (fun i => hβ (e q i)) (X ∘ e q)⟩
  have hv (q : Fin (a+1)) :
      Measurable (V q) ∧ IsPeriodicTest l (V q) := by
    have hh := profile_measurable_periodic η (div_pos hd hz) hd' hl'₀ ENNReal.ofReal_lt_top
      (s/δ) D (fun q => (hD q).1) hg' hgp' q 0
    have hm : Measurable (P q g') :=
      hh.1.comp ((measurable_const (a := (1:ℝ))).prodMk measurable_id)
    have hper : IsPeriodicTest (l / ENNReal.ofReal z) (P q g') := hlEq ▸ hh.2 1
    exact ⟨hm.comp (hp q),fun β hβ X =>
      periodic_test_unscale hz hper (β ∘ e q) (fun i => hβ (e q i)) (X ∘ e q)⟩
  have hfb (X) : |f' X| ≤ 1 := hf.2.2 (z • X)
  have hgb (X) : |g' X| ≤ 1 := hg.2.2 (z • X)
  have hb (q : Fin (a+1)) (X) : |U q X| ≤ M q ∧ |V q X| ≤ M q := by
    change |P q f' (p q X)| ≤ M q ∧ |P q g' (p q X)| ≤ M q
    exact ⟨by simpa only [mul_one] using (hrows q hf' hfp' 1 one_pos hfb).1 (p q X),
      by simpa only [mul_one] using (hrows q hg' hgp' 1 one_pos hgb).1 (p q X)⟩
  let J := ∫ X, |f X-g X| ∂freeTupleLaw m s
  have hJ : 0 ≤ J := integral_nonneg fun _ => abs_nonneg _
  have hcmp (q : Fin (a+1)) : (∫ X, |U q X-V q X| ∂freeTupleLaw (m+2*a) S) ≤ M q * J := by
    let j (X) := f' X-g' X
    have hj : Measurable j := hf'.sub hg'
    have hjp : IsPeriodicTest l' j := fun β hβ X => by dsimp only [j]; rw [hfp' β hβ X,hgp' β hβ X]
    have hjb (X) : |j X| ≤ 2 := (abs_sub _ _).trans ((add_le_add (hfb X) (hgb X)).trans_eq (by norm_num))
    have hrepr : Represented (P q) := profileTrial_represented η (div_pos hd hz) hd'
      hl'₀ ENNReal.ofReal_lt_top hs' zero_le_one D hD m q 0
    have hreprj : Measurable (P q j) := represented_measurable hrepr hj ⟨2,hjb⟩
    have hdiff (X) : P q j X = P q f' X-P q g' X :=
      represented_sub_test hrepr hf' hg' hfb hgb X
    have hdom := (hrows q hj hjp 2 (by norm_num) hjb).2
    have hjmap : (∫ X, |j X| ∂freeTupleLaw m (s/δ)) = J := by
      have hh := integral_map (μ := freeTupleLaw m s)
        ((continuous_const_smul z⁻¹).measurable (α := Fin m → Plane)).aemeasurable
        (continuous_abs.measurable.comp hj).aestronglyMeasurable
      rw [freeTupleLaw_rescale hz hs m,hzsq] at hh
      simpa only [Function.comp_apply,j,f',g',smul_smul,mul_inv_cancel₀ hz.ne',one_smul] using hh
    change (∫ X, |P q j X| ∂freeTupleLaw (m+2*(q:ℕ)) (s/δ+1)) ≤ M q * _ at hdom
    rw [hjmap] at hdom
    have hpres := freeTupleLaw_rescale_marginal hz hS (e q)
    have hmap := integral_map hpres.measurable.aemeasurable
      (continuous_abs.measurable.comp hreprj).aestronglyMeasurable (μ := freeTupleLaw (m+2*a) S)
    rw [hpres.map_eq,hτ] at hmap
    change (∫ X, |P q j X| ∂freeTupleLaw (m+2*(q:ℕ)) (s/δ+1)) =
      ∫ X, |P q j (p q X)| ∂freeTupleLaw (m+2*a) S at hmap
    simp_rw [hdiff] at hmap hdom
    exact hmap ▸ hdom
  let _ := freeTupleLaw_probability hS (m+2*a)
  let R (X) := ∑ q, b q * U q X
  let S' (X) := ∑ q, b q * V q X
  have hsum := sumRow_bounds (freeTupleLaw (m+2*a) S) Finset.univ b M U V
    (fun q _ => (hu q).1) (fun q _ => (hv q).1) (fun q _ => hb q)
    hJ (fun q _ => hcmp q) hSum
  refine ⟨R,S',Finset.measurable_sum _ (fun q _ => (hu q).1.const_mul _),
    fun β hβ X => Finset.sum_congr rfl (fun q _ => congrArg (b q * ·) ((hu q).2 β hβ X)),
    Finset.measurable_sum _ (fun q _ => (hv q).1.const_mul _),
    fun β hβ X => Finset.sum_congr rfl (fun q _ => congrArg (b q * ·) ((hv q).2 β hβ X)),
    hsum.1,?_,?_,?_⟩
  · intro ν hν
    rw [(hF ν hν).2 f hf]
    have h := integrateSigned_sum_test ν Finset.univ (fun q X => b q * U q X)
      (fun q _ => (hu q).1.const_mul _) (fun q _ => ⟨|b q| * M q,fun X => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb q X).1 (abs_nonneg _)⟩)
    simpa only [R, integrateSigned_test_mul] using h.symm
  · intro ν hν
    rw [(hF ν hν).2 g hg]
    have h := integrateSigned_sum_test ν Finset.univ (fun q X => b q * V q X)
      (fun q _ => (hv q).1.const_mul _) (fun q _ => ⟨|b q| * M q,fun X => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb q X).2 (abs_nonneg _)⟩)
    simpa only [S', integrateSigned_test_mul] using h.symm
  · simpa only [add_zero] using hsum.2

end KPZ.Expansion
