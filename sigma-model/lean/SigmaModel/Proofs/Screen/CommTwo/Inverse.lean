module

public import SigmaModel.Proofs.Screen.Interior.InverseMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Tactic.FieldSimp

/-! Linear graph projections for the sum of two-form sources, L6038–L6041. -/

public section

namespace SigmaModel.ScreenCommTwo

open MeasureTheory FormCalc
open scoped ENNReal

noncomputable section

variable {n t w p : ℕ}

abbrev Source (n t w p : ℕ) := Config (Site t w) n → Idx (Site t w) n (p + 1) → ℂ

private def continuousArray (X : Finset (Site t w)) (η : Config (Site t w) n)
    (V : Source n t w p) (hV : ∀ I, Continuous (fun q => V q I)) :
    C(Config X n, Arr ℂ X n (p + 1)) :=
  ⟨fun q => arr (boxArr X V η q), (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_const.mul ((hV _).comp (continuous_glue X η)))⟩

private def trial (X : Finset (Site t w)) (η : Config (Site t w) n)
    (β r : ℝ) (_hn : 0 < n) :
    C(Config X n, Arr ℂ X n (p + 1)) →ₗ[ℂ]
      WithLp 2 (FormSp ℂ (condLaw β X η) (p + 1) × PairSp ℂ (condLaw β X η) p) := by
  let ν := condLaw β X η
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw _hn β X η
  let : InnerProductSpace ℂ (PairSp ℂ ν p) := WithLp.instProdInnerProductSpace
  let : InnerProductSpace ℂ (WithLp 2 (FormSp ℂ ν (p + 1) × PairSp ℂ ν p)) :=
    WithLp.instProdInnerProductSpace
  exact {
    toFun := fun a => minPair (hodgeGraph ℂ ν (fun _ => r / √β) p)
      ((formSpace ℂ ν (p + 1)).orthogonalProjectionOnto (ContinuousMap.toLp 2 ν ℂ a))
    map_add' := by
      intro a b
      simp only [minPair, ← map_add, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
    map_smul' := by
      intro a b
      simp only [minPair, ← map_smul, ← WithLp.toLp_smul, Prod.smul_mk, RingHom.id_apply]
      apply congrArg ((hodgeGraph ℂ ν (fun _ => r / √β) p).starProjection)
      apply congrArg (WithLp.toLp 2)
      refine Prod.ext rfl ?_
      change (0 : PairSp ℂ ν p) = a • 0
      apply WithLp.ofLp_injective
      apply Prod.ext
      · change (0 : FormSp ℂ ν p) = a • 0
        exact (smul_zero a : a • (0 : FormSp ℂ ν p) = 0).symm
      · change (0 : FormSp ℂ ν (p + 1 + 1)) = a • 0
        exact (smul_zero a : a • (0 : FormSp ℂ ν (p + 1 + 1)) = 0).symm }

private theorem trial_eq (X : Finset (Site t w)) (η : Config (Site t w) n)
    (β r : ℝ) (hn : 0 < n) (V : Source n t w p) (hV : ∀ I, Continuous (fun q => V q I)) :
    screenBoxInverse β r X V η = ‖trial X η β r hn (continuousArray X η V hV)‖ ^ 2 := by
  let ν := condLaw β X η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β X η
  let A := continuousArray X η V hV
  have hA : MemLp (fun q => arr (boxArr X V η q)) 2 ν :=
    A.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : hA.toLp _ = ContinuousMap.toLp 2 ν ℂ A := by
    apply Lp.ext
    exact hA.coeFn_toLp.trans (ContinuousMap.coeFn_toLp ν A).symm
  unfold screenBoxInverse screenInverseSq boxCls cls
  rw [dite_eq_left hA, he]
  rfl

/-- A uniform bound for the squared array implies the same inverse squared bound. -/
theorem inverse_le_of_array_bound (hn : 0 < n) (β r : ℝ) (X : Finset (Site t w))
    (V : Source n t w p) (hV : ∀ I, Continuous (fun q => V q I)) (η : Config (Site t w) n)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ q : Config X n, ‖arr (boxArr X V η q)‖ ^ 2 ≤ D) :
    screenBoxInverse β r X V η ≤ D := by
  let ν := condLaw β X η
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β X η
  let A := continuousArray X η V hV
  have hA : MemLp (fun q => arr (boxArr X V η q)) 2 ν :=
    A.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F := hA.toLp (fun q => arr (boxArr X V η q))
  have hp : ‖F‖ ≤ √D := by
    have hp' := Lp.norm_le_of_ae_bound (Real.sqrt_nonneg D) (f := F) (by
      filter_upwards [hA.coeFn_toLp] with q hq
      rw [show F q = arr (boxArr X V η q) from hq]
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg D)
        (by rw [Real.sq_sqrt hD]; exact h q))
    simpa [measureUnivNNReal] using hp'
  have hc : ‖boxCls β X V η‖ ≤ √D := by
    unfold boxCls cls
    rw [dite_eq_left hA]
    exact ((formSpace ℂ ν (p + 1)).norm_orthogonalProjectionOnto_apply_le F).trans hp
  let : InnerProductSpace ℂ (PairSp ℂ ν p) := WithLp.instProdInnerProductSpace
  let : InnerProductSpace ℂ (WithLp 2 (FormSp ℂ ν (p + 1) × PairSp ℂ ν p)) :=
    WithLp.instProdInnerProductSpace
  have hmin := (hodgeGraph ℂ ν (fun _ => r / √β) p).norm_starProjection_apply_le
    (WithLp.toLp 2 (boxCls β X V η, (0 : PairSp ℂ ν p)))
  have hm : ‖minPair (hodgeGraph ℂ ν (fun _ => r / √β) p) (boxCls β X V η)‖ ≤ √D :=
    (by simpa only [minPair, WithLp.norm_toLp_fst] using hmin :
      _ ≤ ‖boxCls β X V η‖).trans hc
  unfold screenBoxInverse screenInverseSq
  exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq (Real.sq_sqrt hD)

private theorem weighted_norm {E α : Type*} [SeminormedAddCommGroup E]
    (S : Finset α) (U : α → E) (w : α → ℝ) (hw : ∀ i ∈ S, 0 < w i) :
    ‖∑ i ∈ S, U i‖ ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, ‖U i‖ ^ 2 / w i := by
  classical
  let a i := √(w i)
  let b i := ‖U i‖ / a i
  have ha (i : α) (hi : i ∈ S) : 0 < a i := Real.sqrt_pos.2 (hw i hi)
  have hab (i : α) (hi : i ∈ S) : a i * b i = ‖U i‖ := by
    dsimp [b]
    field_simp [(ha i hi).ne']
  have ha₂ (i : α) (hi : i ∈ S) : a i ^ 2 = w i := Real.sq_sqrt (hw i hi).le
  have hb₂ (i : α) (hi : i ∈ S) : b i ^ 2 = ‖U i‖ ^ 2 / w i := by
    dsimp only [b]
    rw [div_pow, ha₂ i hi]
  calc
    _ ≤ (∑ i ∈ S, ‖U i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ i ∈ S, a i * b i) ^ 2 := by rw [Finset.sum_congr rfl fun i hi => (hab i hi).symm]
    _ ≤ (∑ i ∈ S, a i ^ 2) * ∑ i ∈ S, b i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq S a b
    _ = _ := by rw [Finset.sum_congr rfl ha₂, Finset.sum_congr rfl hb₂]

/-- Weighted Cauchy–Schwarz for conditional inverse norms and finite exterior measures. -/
theorem inverse_sum (hn : 2 ≤ n) {β r : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (X : Finset (Site t w)) (μ : Measure (Config (Site t w) n)) [IsFiniteMeasure μ]
    {α : Type*} (S : Finset α) (V : α → Source n t w p) (a : α → ℂ)
    (hV : ∀ i I, Continuous (fun q => V i q I))
    (wgt : α → ℝ) (hw : ∀ i ∈ S, 0 < wgt i) :
    (∫ η, screenBoxInverse β r X (fun q I => ∑ i ∈ S, a i * V i q I) η ∂μ) ≤
      (∑ i ∈ S, wgt i) *
        ∑ i ∈ S, ‖a i‖ ^ 2 / wgt i * ∫ η, screenBoxInverse β r X (V i) η ∂μ := by
  classical
  let F : Source n t w p := fun q I => ∑ i ∈ S, a i * V i q I
  have hF I : Continuous (fun q => F q I) :=
    continuous_finsetSum S fun i _ => continuous_const.mul (hV i I)
  have intV i : Integrable (screenBoxInverse β r X (V i)) μ := by
    obtain ⟨hm, ⟨C, hC⟩, _⟩ := ScreenInverseMeasurable.proof n t w p hn β r hβ hr X
      (V i) (hV i)
    apply Integrable.of_bound (C := C) hm.aestronglyMeasurable
    filter_upwards [] with η
    rw [Real.norm_of_nonneg (show 0 ≤ screenBoxInverse β r X (V i) η from sq_nonneg _)]
    exact hC η
  have point η : screenBoxInverse β r X F η ≤
      (∑ i ∈ S, wgt i) * ∑ i ∈ S, ‖a i‖ ^ 2 / wgt i * screenBoxInverse β r X (V i) η := by
    let T := trial (p := p) X η β r (by omega : 0 < n)
    have harray : continuousArray X η F hF = ∑ i ∈ S, a i • continuousArray X η (V i) (hV i) := by
      ext q I
      simp [continuousArray, arr, boxArr, F, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [trial_eq X η β r (by omega) F hF, harray]
    change ‖T (∑ i ∈ S, a i • continuousArray X η (V i) (hV i))‖ ^ 2 ≤ _
    rw [map_sum]
    refine (weighted_norm S _ wgt hw).trans_eq ?_
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, norm_smul, mul_pow, trial_eq X η β r (by omega) (V i) (hV i)]
    change _ = ‖a i‖ ^ 2 / wgt i * ‖T (continuousArray X η (V i) (hV i))‖ ^ 2
    ring
  calc
    _ ≤ ∫ η, (∑ i ∈ S, wgt i) *
        ∑ i ∈ S, ‖a i‖ ^ 2 / wgt i * screenBoxInverse β r X (V i) η ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((integrable_finsetSum S fun i _ => (intV i).const_mul _).const_mul _)
        (Filter.Eventually.of_forall point)
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum S fun i _ => (intV i).const_mul _]
      simp only [integral_const_mul]

end

end SigmaModel.ScreenCommTwo

