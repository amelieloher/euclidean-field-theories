module

public import KPZ.Proofs.Sec06.Expansion.ControlledRows
public import KPZ.Proofs.Sec06.Expansion.IntervalComparison
public import KPZ.Proofs.Sec06.Expansion.FutureComparison
import KPZ.Proofs.Sec06.OneStep.Normalize
import KPZ.Proofs.Sec06.OneStep.Units

/-! The interval adjoint is controlled by its normalized annular trial
recursions, Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open OneStep Trial

/-- The trial action of an interval, using a common sequence of scalars
in the two periods. -/
public theorem controlledInterval
    (η : Mollifier) {l L : ℝ≥0∞} (hlt : l < ⊤) (hLt : L < ⊤)
    {d e s : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (he : 0 < e) (he₁ : e ≤ 1) (hs : 1 ≤ s)
    (hl' : 1 ≤ l.toReal/Real.sqrt s) (hL' : 1 ≤ L.toReal/Real.sqrt s)
    (D : ℕ → ℝ) (hD : ∀ j, 0 < D j) {m : ℕ} (a : ℕ) (b : Fin (a+1) → ℝ)
    (F G : PositionMeasures (m+2*a) →ₗ[ℝ] PositionMeasures m)
    (hF : ∀ ν, IsProjectedMeasure l ν → IsProjectedMeasure l (F ν) ∧
      ∀ f ∈ unitTests l m, integrateSigned (F ν) f =
        ∑ q, b q * integrateSigned ν (intervalTrialTerm η d l s (2*s) D a f q))
    (hG : ∀ ν, IsProjectedMeasure L ν → IsProjectedMeasure L (G ν) ∧
      ∀ g ∈ unitTests L m, integrateSigned (G ν) g =
        ∑ q, b q * integrateSigned ν (intervalTrialTerm η e L s (2*s) D a g q))
    (M : Fin (a+1) → ℝ) {C ε : ℝ} (hC : 0 < C) (hε : 0 ≤ ε)
    (hSum : ∑ q, |b q| * M q ≤ C)
    (hrows : ∀ q : Fin (a+1), let z := Real.sqrt s
      let l' := ENNReal.ofReal (l.toReal/z)
      let L' := ENNReal.ofReal (L.toReal/z)
      TrialRowsClose (n := m) (q := q.val) 1 l' L'
        (fun f Z => profileTrialTest η (d/z) l' 1 D f q 1 0 Z)
        (fun f Z => profileTrialTest η (e/z) L' 1 D f q 1 0 Z) (M q) ε) :
    ControlledMap l L (freeTupleLaw m s) (freeTupleLaw (m+2*a) (2*s)) F G C ε := by
  refine controlledMap_of_rows hC (fun ν hν => (hF ν hν).1) (fun ν hν => (hG ν hν).1) ?_
  intro f hf g hg
  let z := Real.sqrt s
  let l' := ENNReal.ofReal (l.toReal/z)
  let L' := ENNReal.ofReal (L.toReal/z)
  let f' (X : Fin m → Plane) := f (z • X)
  let g' (X : Fin m → Plane) := g (z • X)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hz : 0 < z := Real.sqrt_pos.mpr hs₀
  have hz₁ : 1 ≤ z := by dsimp only [z]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs
  have hf' : Measurable f' := hf.1.comp (continuous_const_smul z).measurable
  have hg' : Measurable g' := hg.1.comp (continuous_const_smul z).measurable
  have hfp' : IsPeriodicTest l' f' := by
    rw [show l' = _ from normalizedPeriod hlt hz]
    exact periodic_test_rescale hz hf.2.1
  have hgp' : IsPeriodicTest L' g' := by
    rw [show L' = _ from normalizedPeriod hLt hz]
    exact periodic_test_rescale hz hg.2.1
  have hd' : d/z ≤ 1 := (div_le_self hd.le hz₁).trans hd₁
  have he' : e/z ≤ 1 := (div_le_self he.le hz₁).trans he₁
  have hl'₀ : 0 < l' := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hl')
  have hL'₀ : 0 < L' := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hL')
  let u := fun q => intervalTrialTerm η d l s (2*s) D a f q
  let v := fun q => intervalTrialTerm η e L s (2*s) D a g q
  have hu (q : Fin (a+1)) := intervalTrialTerm_properties η hlt hs hd hd₁ hl' D hD a f hf.1 hf.2.1 q
  have hv (q : Fin (a+1)) := intervalTrialTerm_properties η hLt hs he he₁ hL' D hD a g hg.1 hg.2.1 q
  have hcmp (q : Fin (a+1)) := hrows q hf' hg' hfp' hgp' 1 zero_lt_one
    (fun X => hf.2.2 (z • X)) (fun X => hg.2.2 (z • X))
  have hb (q : Fin (a+1)) (X) : |u q X| ≤ M q ∧ |v q X| ≤ M q := by
    have hh := (hcmp q).1 (fun j => z⁻¹ • X (Fin.castLE (by omega) j))
    have hrw : 2*s-s = s := by ring
    simp only [u,v]
    unfold intervalTrialTerm
    dsimp only
    rw [hrw,div_self hs₀.ne']
    rw [show (fun Z : Fin m → Plane => f (fun j => z • Z j)) = f' from rfl,
      show (fun Z : Fin m → Plane => g (fun j => z • Z j)) = g' from rfl]
    simpa only [mul_one] using hh
  have hLi (q : Fin (a+1)) : (∫ X, |u q X-v q X| ∂freeTupleLaw (m+2*a) (2*s)) ≤
      M q * ((∫ X, |f X-g X| ∂freeTupleLaw m s) + ε) := by
    have hFu := (profile_measurable_periodic η (div_pos hd hz) hd' hl'₀ ENNReal.ofReal_lt_top
      1 D hD hf' hfp' q 0).1.comp ((measurable_const (a := (1 : ℝ))).prodMk measurable_id)
    have hFv := (profile_measurable_periodic η (div_pos he hz) he' hL'₀ ENNReal.ofReal_lt_top
      1 D hD hg' hgp' q 0).1.comp ((measurable_const (a := (1 : ℝ))).prodMk measurable_id)
    change (∫ X, |intervalTrialTerm η d l s (2*s) D a f q X -
      intervalTrialTerm η e L s (2*s) D a g q X| ∂freeTupleLaw (m+2*a) (2*s)) ≤ _
    rw [intervalTrialTerm_difference η d e l L hs₀ D a f g q hFu hFv]
    have hh := (hcmp q).2
    rw [one_mul,show (1:ℝ)+1 = 2 by norm_num,rescaledTest_difference hs₀ hf.1 hg.1] at hh
    exact hh
  let _ := freeTupleLaw_probability (by positivity : 0 < 2*s) (m+2*a)
  let R (X) := ∑ q, b q * u q X
  let S (X) := ∑ q, b q * v q X
  have hsum := sumRow_bounds (freeTupleLaw (m+2*a) (2*s)) Finset.univ b M u v
    (fun q _ => (hu q).1) (fun q _ => (hv q).1) (fun q _ => hb q)
    (add_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hε) (fun q _ => hLi q) hSum
  refine ⟨R,S,Finset.measurable_sum _ (fun q _ => (hu q).1.const_mul _),
    fun β hβ X => Finset.sum_congr rfl (fun q _ => congrArg (b q * ·) ((hu q).2 β hβ X)),
    Finset.measurable_sum _ (fun q _ => (hv q).1.const_mul _),
    fun β hβ X => Finset.sum_congr rfl (fun q _ => congrArg (b q * ·) ((hv q).2 β hβ X)),
    hsum.1,?_,?_,hsum.2⟩
  · intro ν hν
    rw [(hF ν hν).2 f hf]
    have h := integrateSigned_sum_test ν Finset.univ (fun q X => b q * u q X)
      (fun q _ => (hu q).1.const_mul _) (fun q _ => ⟨|b q| * M q,fun X => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb q X).1 (abs_nonneg _)⟩)
    simpa only [R, integrateSigned_test_mul] using h.symm
  · intro ν hν
    rw [(hG ν hν).2 g hg]
    have h := integrateSigned_sum_test ν Finset.univ (fun q X => b q * v q X)
      (fun q _ => (hv q).1.const_mul _) (fun q _ => ⟨|b q| * M q,fun X => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb q X).2 (abs_nonneg _)⟩)
    simpa only [S, integrateSigned_test_mul] using h.symm

end KPZ.Expansion
