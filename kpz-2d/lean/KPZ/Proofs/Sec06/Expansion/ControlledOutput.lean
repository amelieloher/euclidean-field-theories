module

public import KPZ.Proofs.Sec06.Expansion.ControlledRows
public import KPZ.Proofs.Sec06.Expansion.FutureComparison
import KPZ.Proofs.Sec06.OneStep.Normalize

/-! The two-future adjoint is controlled by the comparisons for the
individual annular trial recursions, Step 4 of the proof of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Futures Trial OneStep

/-- The lifted reference distribution for a long-initial observation. -/
@[expose] public noncomputable def freeOutputLaw (T : ℝ) (n₀ n₁ n₂ : ℕ) :
    Measure (Fin (n₀+n₁+n₂) → Plane) :=
  ((freeTupleLaw n₀ (1+T)).prod ((freeTupleLaw n₁ 1).prod (freeTupleLaw n₂ 1))).map joinBlocks

private theorem futureCoefficientRow_sum (η : Mollifier) (d : ℝ) (l : ℝ≥0∞)
    (D₁ D₂ : ℕ → ℝ) (T : ℝ) (n₀ n₁ n₂ r₁ r₂ a : ℕ)
    (b : ℕ → ℕ → ℕ → ℝ) (f : (Fin (n₀+n₁+n₂) → Plane) → ℝ)
    (Z : Fin (n₀+n₁+n₂+2*a) → Plane) :
    futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f Z =
      ∑ q ∈ (Finset.range (a+1) ×ˢ Finset.range (a+1)).filter (fun q => q.1+q.2 ≤ a),
        ((r₁.factorial : ℝ)*r₂.factorial*b q.1 q.2 a) *
          (if h : q.1+q.2 ≤ a then
            futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q.1 q.2 r₁ r₂ a h f Z else 0) := by
  rw [futureCoefficientRow,Finset.sum_filter,Finset.sum_product]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q₁ _
  apply Finset.sum_congr rfl
  intro q₂ _
  split_ifs
  · ring
  · rw [mul_zero]

/-- Comparison of the complete two-future coefficient row on arbitrary
periodic tests, with the input law at time (1+T). -/
public theorem controlledOutput (η : Mollifier) {l L : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) (hL : 1 ≤ L) (hLt : L < ⊤)
    {d e : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (he : 0 < e) (he₁ : e ≤ 1)
    (D₁ D₂ : ℕ → ℝ) (hD₁ : ∀ q, D₁ q ∈ Ioc (0:ℝ) 1) (hD₂ : ∀ q, D₂ q ∈ Ioc (0:ℝ) 1)
    {T : ℝ} (hT : 0 ≤ T) (n₀ n₁ n₂ r₁ r₂ a : ℕ) (b : ℕ → ℕ → ℕ → ℝ)
    (F G : PositionMeasures (n₀+n₁+n₂+2*a) →ₗ[ℝ] PositionMeasures (n₀+n₁+n₂))
    (hF : ∀ ν, IsProjectedMeasure l ν → IsProjectedMeasure l (F ν) ∧
      ∀ f ∈ unitTests l (n₀+n₁+n₂), integrateSigned (F ν) f = integrateSigned ν
        (futureCoefficientRow η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f))
    (hG : ∀ ν, IsProjectedMeasure L ν → IsProjectedMeasure L (G ν) ∧
      ∀ g ∈ unitTests L (n₀+n₁+n₂), integrateSigned (G ν) g = integrateSigned ν
        (futureCoefficientRow η e L D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b g))
    (M₁ M₂ : ℕ → ℝ) (hM₁ : ∀ q, 0 < M₁ q) (hM₂ : ∀ q, 0 < M₂ q)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 ≤ ε)
    (hSum : ∑ q ∈ (Finset.range (a+1) ×ˢ Finset.range (a+1)).filter (fun q => q.1+q.2 ≤ a),
      |(r₁.factorial : ℝ)*r₂.factorial*b q.1 q.2 a| * (M₁ q.1 * M₂ q.2) ≤ C)
    (hrows₁ : ∀ q ≤ a, TrialRowsClose (n := n₁) (q := q) T l L
      (fun f Z => profileTrialTest η d l 1 D₁ f q T r₁ Z)
      (fun f Z => profileTrialTest η e L 1 D₁ f q T r₁ Z) (M₁ q) ε)
    (hrows₂ : ∀ q ≤ a, TrialRowsClose (n := n₂) (q := q) T l L
      (fun f Z => profileTrialTest η d l 1 D₂ f q T r₂ Z)
      (fun f Z => profileTrialTest η e L 1 D₂ f q T r₂ Z) (M₂ q) ε) :
    ControlledMap l L (freeOutputLaw T n₀ n₁ n₂) (freeTupleLaw (n₀+n₁+n₂+2*a) (1+T))
      F G C (2*ε) := by
  refine controlledMap_of_rows hC (fun ν hν => (hF ν hν).1) (fun ν hν => (hG ν hν).1) ?_
  intro f hf g hg
  let S := (Finset.range (a+1) ×ˢ Finset.range (a+1)).filter (fun q => q.1+q.2 ≤ a)
  let c (q : ℕ × ℕ) := (r₁.factorial : ℝ)*r₂.factorial*b q.1 q.2 a
  let B (q : ℕ × ℕ) := M₁ q.1*M₂ q.2
  let R (q : ℕ × ℕ) (X) := if h : q.1+q.2 ≤ a then
    futureProfileRow η d l D₁ D₂ T n₀ n₁ n₂ q.1 q.2 r₁ r₂ a h f X else 0
  let V (q : ℕ × ℕ) (X) := if h : q.1+q.2 ≤ a then
    futureProfileRow η e L D₁ D₂ T n₀ n₁ n₂ q.1 q.2 r₁ r₂ a h g X else 0
  have ha (q : ℕ × ℕ) (hq : q ∈ S) : q.1+q.2 ≤ a := (Finset.mem_filter.mp hq).2
  have hs₀ : 0 < 1+T := by linarith only [hT]
  let Q := freeTupleLaw (n₀+n₁+n₂+2*a) (1+T)
  let _ : IsProbabilityMeasure Q := freeTupleLaw_probability hs₀ _
  let P := freeOutputLaw T n₀ n₁ n₂
  let E := ∫ X, |f X-g X| ∂P
  have hE : 0 ≤ E := integral_nonneg fun _ => abs_nonneg _
  have hmap : (∫ Y, |f (joinBlocks Y)-g (joinBlocks Y)|
        ∂(freeTupleLaw n₀ (1+T)).prod ((freeTupleLaw n₁ 1).prod (freeTupleLaw n₂ 1))) = E :=
    (integral_map (measurable_joinBlocks n₀ n₁ n₂).aemeasurable
      (continuous_abs.measurable.comp (hf.1.sub hg.1)).aestronglyMeasurable).symm
  have hrepr (q : ℕ × ℕ) (h : q.1+q.2 ≤ a) :=
    represented_futureProfileRow η hd hd₁ (zero_lt_one.trans_le hl) hlt D₁ D₂ hD₁ hD₂ hT
      n₀ n₁ n₂ q.1 q.2 r₁ r₂ a h
  have hrepr' (q : ℕ × ℕ) (h : q.1+q.2 ≤ a) :=
    represented_futureProfileRow η he he₁ (zero_lt_one.trans_le hL) hLt D₁ D₂ hD₁ hD₂ hT
      n₀ n₁ n₂ q.1 q.2 r₁ r₂ a h
  have hk (q : ℕ × ℕ) (hq : q ∈ S) :=
    futureProfileRow_L1 hT (ha q hq) (hM₁ q.1) (hM₂ q.2)
      (hrows₁ q.1 (by have := ha q hq; omega)) (hrows₂ q.2 (by have := ha q hq; omega))
      (profileTrial_represented η hd hd₁ (zero_lt_one.trans_le hl) hlt one_pos hT D₂ hD₂ n₂ q.2 r₂)
      (profileTrial_represented η he he₁ (zero_lt_one.trans_le hL) hLt one_pos hT D₂ hD₂ n₂ q.2 r₂)
      (profileTrial_represented η hd hd₁ (zero_lt_one.trans_le hl) hlt one_pos hT D₁ hD₁ n₁ q.1 r₁)
      (profileTrial_represented η he he₁ (zero_lt_one.trans_le hL) hLt one_pos hT D₁ hD₁ n₁ q.1 r₁)
      hf.1 hg.1 hf.2.1 hg.2.1 one_pos hf.2.2 hg.2.2
  have hpoint (q : ℕ × ℕ) (hq : q ∈ S) (X) : |R q X| ≤ B q ∧ |V q X| ≤ B q := by
    simpa only [R,V,dite_eq_left (ha q hq),mul_one,B] using (hk q hq).1 X
  have hL1 (q : ℕ × ℕ) (hq : q ∈ S) : (∫ X, |R q X-V q X| ∂Q) ≤ B q * (E+2*ε) := by
    simpa only [R,V,dite_eq_left (ha q hq),mul_one,B,hmap] using (hk q hq).2
  have hRm (q : ℕ × ℕ) (hq : q ∈ S) : Measurable (R q) := by
    simpa only [R,dite_eq_left (ha q hq)] using represented_measurable (hrepr q (ha q hq)) hf.1 ⟨1,hf.2.2⟩
  have hVm (q : ℕ × ℕ) (hq : q ∈ S) : Measurable (V q) := by
    simpa only [V,dite_eq_left (ha q hq)] using represented_measurable (hrepr' q (ha q hq)) hg.1 ⟨1,hg.2.2⟩
  have hzero (l' : ℝ≥0∞) (n : ℕ) : (0 : (Fin n → Plane) → ℝ) ∈ unitTests l' n :=
    ⟨measurable_zero,fun _ _ _ => rfl,fun _ => by simp⟩
  have haux {n q r : ℕ} {D : ℕ → ℝ} (hD : ∀ q, D q ∈ Ioc (0:ℝ) 1) {M : ℝ}
      (hrow : TrialRowsClose (n := n) (q := q) T l L
        (fun f Z => profileTrialTest η d l 1 D f q T r Z)
        (fun f Z => profileTrialTest η e L 1 D f q T r Z) M ε) :
      (∀ u ∈ unitTests l n, IsPeriodicTest l (profileTrialTest η d l 1 D u q T r) ∧
        ∀ Z, |profileTrialTest η d l 1 D u q T r Z| ≤ M) ∧
      (∀ v ∈ unitTests L n, IsPeriodicTest L (profileTrialTest η e L 1 D v q T r) ∧
        ∀ Z, |profileTrialTest η e L 1 D v q T r Z| ≤ M) := by
    have hu := hzero l n
    have hv := hzero L n
    refine ⟨fun u hu' => ⟨?_,?_⟩,fun v hv' => ⟨?_,?_⟩⟩
    · exact (profile_measurable_periodic η hd hd₁ (zero_lt_one.trans_le hl) hlt 1 D
        (fun q => (hD q).1) hu'.1 hu'.2.1 q r).2 T
    · intro Z
      simpa only [mul_one] using
        ((hrow hu'.1 hv.1 hu'.2.1 hv.2.1 1 one_pos hu'.2.2 hv.2.2).1 Z).1
    · exact (profile_measurable_periodic η he he₁ (zero_lt_one.trans_le hL) hLt 1 D
        (fun q => (hD q).1) hv'.1 hv'.2.1 q r).2 T
    · intro Z
      simpa only [mul_one] using
        ((hrow hu.1 hv'.1 hu.2.1 hv'.2.1 1 one_pos hu.2.2 hv'.2.2).1 Z).2
  have hRp (q : ℕ × ℕ) (hq : q ∈ S) : IsPeriodicTest l (R q) := by
    have h₁ := haux (q := q.1) hD₁
      (hrows₁ q.1 (by have := ha q hq; omega))
    have h₂ := haux (q := q.2) hD₂
      (hrows₂ q.2 (by have := ha q hq; omega))
    simpa only [R,dite_eq_left (ha q hq)] using
      (futureProfileRow_bound η hd hd₁ (zero_lt_one.trans_le hl) hlt D₁ D₂ hD₁ hD₂ hT
        (ha q hq) (hM₂ q.2) h₁.1 h₂.1 f hf).2.1
  have hVp (q : ℕ × ℕ) (hq : q ∈ S) : IsPeriodicTest L (V q) := by
    have h₁ := haux (q := q.1) hD₁
      (hrows₁ q.1 (by have := ha q hq; omega))
    have h₂ := haux (q := q.2) hD₂
      (hrows₂ q.2 (by have := ha q hq; omega))
    simpa only [V,dite_eq_left (ha q hq)] using
      (futureProfileRow_bound η he he₁ (zero_lt_one.trans_le hL) hLt D₁ D₂ hD₁ hD₂ hT
        (ha q hq) (hM₂ q.2) h₁.2 h₂.2 g hg).2.1
  have hRs := futureCoefficientRow_sum η d l D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b f
  have hVs := futureCoefficientRow_sum η e L D₁ D₂ T n₀ n₁ n₂ r₁ r₂ a b g
  have hsum := sumRow_bounds Q S c B R V hRm hVm hpoint
    (add_nonneg hE (mul_nonneg (by norm_num) hε)) hL1 hSum
  refine ⟨fun X => ∑ q ∈ S, c q * R q X,fun X => ∑ q ∈ S, c q * V q X,
    Finset.measurable_sum _ (fun q hq => (hRm q hq).const_mul _),
    fun β hβ X => Finset.sum_congr rfl (fun q hq => congrArg (c q * ·) (hRp q hq β hβ X)),
    Finset.measurable_sum _ (fun q hq => (hVm q hq).const_mul _),
    fun β hβ X => Finset.sum_congr rfl (fun q hq => congrArg (c q * ·) (hVp q hq β hβ X)),
    hsum.1,fun ν hν => ((hF ν hν).2 f hf).trans (congrArg (integrateSigned ν) (funext hRs)),
    fun ν hν => ((hG ν hν).2 g hg).trans (congrArg (integrateSigned ν) (funext hVs)),hsum.2⟩

end KPZ.Expansion
