module

public import SigmaModel.Statements.Screen.Pair
public import SigmaModel.Proofs.Cost.TraceLow.Conditional
public import SigmaModel.Proofs.Cost.TraceLow.Norms
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSub
public import SigmaModel.Proofs.Screen.HoleLabel.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The conditional trace estimates for the separated rotations, L5939–L5945. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ScreenPairWedge

open FormCalc Bg

variable {n t w : ℕ}

/-- Invariance under the conditional update on every subregion of a Gibbs box. -/
theorem subregion_invariant (hn : 0 < n) (β : ℝ) {X Y : Finset (Site t w)}
    (hYX : Y ⊆ X) (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ) :
    μ.bind (condUpdate β Y) = μ := by
  obtain ⟨κ, hκ, he⟩ := CondUpdateKernel.proof n t w hn β X
  obtain ⟨κ', hκ', he'⟩ := CondUpdateKernel.proof n t w hn β Y
  have hκeq : (⇑κ) = condUpdate β X := funext he
  have hκ'eq : (⇑κ') = condUpdate β Y := funext he'
  calc
    μ.bind (condUpdate β Y) = (μ.bind (condUpdate β X)).bind (condUpdate β Y) := by
      rw [hμ]
    _ = μ.bind (fun η => (condUpdate β X η).bind (condUpdate β Y)) := by
      rw [← hκeq, ← hκ'eq]
      exact Measure.bind_bind κ.measurable.aemeasurable κ'.measurable.aemeasurable
    _ = μ.bind (condUpdate β X) := by
      congr 1
      funext η
      exact (CondTower.proof n t w hn β Y X hYX η).1
    _ = μ := hμ

/-- Averaging over a Gibbs subregion contracts the second moment. -/
theorem conditional_L2 (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β Q) = μ)
    (f : Config (Site t w) n → ℝ) (hf : Measurable f) (hfLp : MemLp f 2 μ) :
    let F := fun η => ∫ q, f (glue Q q η) ∂condLaw β Q η
    Measurable F ∧ eLpNorm F 2 μ ≤ eLpNorm f 2 μ := by
  obtain ⟨κ, hκ, he⟩ := CondUpdateKernel.proof n t w hn β Q
  have heq : (⇑κ) = condUpdate β Q := funext he
  have hinv : μ.bind κ = μ := by rw [heq, hμ]
  have hmem : MemLp f (ENNReal.ofReal 2) (μ.bind κ) := by
    rw [hinv]
    simpa using hfLp
  have hj := LpTools.proof.2.2.2.2.1 _ _ ℝ μ κ 2 f (by norm_num) hmem
  rw [hinv] at hj
  have hnorm : eLpNorm (fun η => ∫ q, f q ∂κ η) 2 μ ≤ eLpNorm f 2 μ := by
    have hfin := hj.2.1.eLpNorm_ne_top
    rw [ENNReal.ofReal_ofNat] at hfin
    exact (ENNReal.toReal_le_toReal hfin hfLp.eLpNorm_ne_top).1
      (by simpa only [toReal_eLpNorm, ENNReal.ofReal_ofNat] using hj.2.2)
  have hEq (η : Config (Site t w) n) :
      (∫ q, f q ∂κ η) = ∫ q, f (glue Q q η) ∂condLaw β Q η := by
    rw [he η]
    exact integral_map (continuous_glue Q η).measurable.aemeasurable hf.aestronglyMeasurable
  simp_rw [hEq] at hnorm
  exact ⟨by simpa only [← hEq] using
    hf.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable, hnorm⟩

theorem trace_L2 (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β) {L J i : ℕ} (hL : 2 ≤ L)
    (hi : i ≤ J) (B : ℕ → ℝ) (hB : 1 ≤ B i)
    (X : Finset (Site t w)) (a : Site t w) (ha : square a (L ^ i) ⊆ X)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hM : screenTraceBound L (L ^ J) J β B X μ < ⊤) :
    let f := traceRatio (n := n) β ((L : ℝ) ^ i / B i) a (L ^ i)
    MemLp f 2 μ ∧ eLpNorm f 2 μ ≤ ENNReal.ofReal
      (√(screenTraceBound L (L ^ J) J β B X μ).toReal *
        screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) / β) := by
  intro f
  let b := screenLog (L ^ J : ℕ) ((L : ℝ) ^ i)
  let M := screenTraceBound L (L ^ J) J β B X μ
  obtain ⟨hw, hw2⟩ := ScreenHoleLabelEnergy.trace_moment TraceRatioBounds.proof hn hβ
    hL hi hB X a ha μ hM
  have he : f = fun q => β⁻¹ * ScreenHoleLabelEnergy.traceWeight L i β (B i) a q := by
    funext q
    dsimp [f, ScreenHoleLabelEnergy.traceWeight]
    field_simp
  have hf : MemLp f 2 μ := he ▸ hw.const_mul _
  refine ⟨hf, ?_⟩
  have hLp := hf.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hb : 0 ≤ b := zero_le_one.trans (ScreenHoleLabelEnergy.log_pos ..)
  have hf0 (q) : 0 ≤ f q :=
    ((TraceRatioBounds.proof n t w (by omega) β hβ a (L ^ i)
      (pow_pos (by omega : 0 < L) i)).1 ((L : ℝ) ^ i / B i) (by positivity)).2.1 q |>.1
  rw [hLp]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_nonneg (hf0 _),
    Real.rpow_two, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  apply ENNReal.ofReal_le_ofReal
  have hI : (∫ q, f q ^ 2 ∂μ) ≤ M.toReal * b ^ 2 / β ^ 2 := by
    simp_rw [he, mul_pow, integral_const_mul]
    change β⁻¹ ^ 2 * (∫ q, ScreenHoleLabelEnergy.traceWeight L i β (B i) a q ^ 2 ∂μ)
      ≤ _
    calc
      _ ≤ β⁻¹ ^ 2 * (M.toReal * b ^ 2) :=
        mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)
      _ = _ := by ring
  refine (Real.sqrt_le_sqrt hI).trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq hb,
    Real.sqrt_sq hβ.le]

private theorem rotCost_nonneg {β r : ℝ} (hβ : 0 ≤ β) (E : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site t w) n) :
    0 ≤ rotCost (condLaw β E η) (β / r ^ 2) A := by
  apply Real.sInf_nonneg
  rintro c ⟨V, W, _, rfl⟩
  have hV : 0 ≤ twoFormSq (condLaw β E η) V := by
    exact integral_nonneg fun _ => div_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  exact div_nonneg (add_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (div_nonneg hβ (sq_nonneg _)) hV)) (Nat.cast_nonneg _)

theorem plane_skew (A : Fin n × Fin n) :
    (planeGen A.1 A.2).transpose = -planeGen A.1 A.2 := by
  simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

private theorem plane_le_ratio (hn : 3 ≤ n) {β r : ℝ} (hβ : 0 < β)
    (b : Site t w) (s : ℕ) (A : Fin n × Fin n) (hA : A ∈ planes n)
    (η : Config (Site t w) n) :
    rotCost (condLaw β (square b s) η) (β / r ^ 2) (planeGen A.1 A.2) ≤
      ((n : ℝ) - 1) * traceRatio β r b s η := by
  unfold traceRatio
  rw [mul_div_cancel₀ _ (by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith : (n : ℝ) - 1 ≠ 0)]
  let f (p : Fin n × Fin n) :=
    rotCost (condLaw β (square b s) η) (β / r ^ 2) (planeGen p.1 p.2)
  change f A ≤ ∑ p ∈ planes n, f p
  exact Finset.single_le_sum (f := f) (fun p _ => rotCost_nonneg hβ.le _ _ η) hA

/-- A supported rotation is controlled pointwise by the conditional child traces. -/
theorem subdivision_cost {β h r : ℝ} (hn : 3 ≤ n) (hβ : 0 < β)
    (hr : 0 < r) (hrh : r ≤ h) (Y D : Finset (Site t w))
    (s : ℕ) (hs : 0 < s) (I : Type) [Fintype I]
    (b : I → Site t w) (E : I → Finset (Site t w))
    (hE : ∀ i, E i = square (b i) s ∧ b i ∈ E i ∧ E i ⊆ D)
    (hdis : ∀ i j, i ≠ j → Disjoint (E i) (E j))
    (hcover : ∀ x ∈ D, ∃ i, x ∈ E i) (hDY : D ⊆ Y)
    (A : Fin n × Fin n) (hA : A ∈ planes n) (η : Config (Site t w) n) :
    ‖boxPair (𝕜 := ℝ) β h Y (rotArr (fun x => if x ∈ D then 1 else 0)
      fun _ => planeGen A.1 A.2) η‖ ^ 2 ≤
      ∑ i, ((E i).card : ℝ) * (((n : ℝ) - 1) *
        ∫ q, traceRatio β r (b i) s (glue Y q η) ∂condLaw β Y η) := by
  classical
  have hC := CostSub.proof n t w (by omega) β h hβ (hr.trans_le hrh) Y η I E hdis
    (fun i => ⟨(hE i).2.2.trans hDY, ⟨b i, (hE i).2.1⟩⟩)
    (fun _ => r) (fun _ => 1) (fun _ => ⟨hr, hrh⟩)
    (fun x => if x ∈ D then 1 else 0)
    (fun i x hx => ite_eq_left ((hE i).2.2 hx))
    (fun x hx => ite_eq_right fun hd => (hcover x hd).elim fun i hi => hx i hi)
    (planeGen A.1 A.2) (plane_skew A)
  simp only [one_pow, one_mul] at hC
  refine hC.2.trans (Finset.sum_le_sum fun i _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← integral_const_mul]
  have := isProbabilityMeasure_condLaw (by omega : 0 < n) β Y η
  have hb := (TraceRatioBounds.proof n t w (by omega) β hβ (b i) s hs).1 r hr
  have hInt : Integrable (fun q => traceRatio β r (b i) s (glue Y q η))
      (condLaw β Y η) := Integrable.of_bound
    (hb.1.comp (continuous_glue Y η).measurable).aestronglyMeasurable 1
    (.of_forall fun q => by rw [Real.norm_of_nonneg (hb.2.1 _).1]; exact (hb.2.1 _).2)
  apply integral_mono (hC.1 i) (hInt.const_mul _)
  intro q
  change rotCost (condLaw β (E i) (glue Y q η)) (β / r ^ 2) _ ≤
    ((n : ℝ) - 1) * traceRatio β r (b i) s (glue Y q η)
  rw [(hE i).1]
  exact plane_le_ratio hn hβ (b i) s A hA (glue Y q η)

/-- The second moment of the minimum after subdivision, uniform in the exterior. -/
theorem rotation_L2 (hn : 3 ≤ n) {L J i : ℕ} (hL : 2 ≤ L) (hi : i ≤ J)
    {β : ℝ} (hβ : 0 < β) (B : ℕ → ℝ) (hB : 1 ≤ B i)
    (X Y D : Finset (Site t w)) (hYX : Y ⊆ X) (hDY : D ⊆ Y)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ]
    (hμ : μ.bind (condUpdate β X) = μ)
    (hM : screenTraceBound L (L ^ J) J β B X μ < ⊤)
    (I : Type) [Fintype I] (b : I → Site t w) (E : I → Finset (Site t w))
    (hE : ∀ i', E i' = square (b i') (L ^ i) ∧ b i' ∈ E i' ∧ E i' ⊆ D)
    (hdis : ∀ i' j, i' ≠ j → Disjoint (E i') (E j))
    (hcover : ∀ x ∈ D, ∃ i', x ∈ E i') (hcard : ∑ i', (E i').card = D.card)
    (A : Fin n × Fin n) (hA : A ∈ planes n) :
    let f := fun η => ‖boxPair (𝕜 := ℝ) β ((L : ℝ) ^ i) Y
      (rotArr (fun x => if x ∈ D then 1 else 0) fun _ => planeGen A.1 A.2) η‖ ^ 2
    MemLp f 2 μ ∧ eLpNorm f 2 μ ≤ ENNReal.ofReal
      (((n : ℝ) - 1) * D.card * √(screenTraceBound L (L ^ J) J β B X μ).toReal *
        screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) / β) := by
  intro f
  classical
  let r := (L : ℝ) ^ i / B i
  let c := √(screenTraceBound L (L ^ J) J β B X μ).toReal *
    screenLog (L ^ J : ℕ) ((L : ℝ) ^ i) / β
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (zero_le_one.trans (ScreenHoleLabelEnergy.log_pos ..))) hβ.le
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hr : 0 < r := by dsimp [r]; positivity
  have hYi := subregion_invariant (by omega : 0 < n) β hYX μ hμ
  let g (j : I) (η : Config (Site t w) n) :=
    ∫ q, traceRatio β r (b j) (L ^ i) (glue Y q η) ∂condLaw β Y η
  have htrace (j : I) := trace_L2 hn hβ hL hi B hB X (b j)
    (by rw [← (hE j).1]; exact (hE j).2.2.trans (hDY.trans hYX)) μ hM
  have hgm (j : I) : Measurable (g j) ∧ eLpNorm (g j) 2 μ ≤ ENNReal.ofReal c := by
    have h := conditional_L2 (by omega : 0 < n) β Y μ hYi _
      (((TraceRatioBounds.proof n t w (by omega) β hβ (b j) (L ^ i)
          (pow_pos (by omega) i)).1 r hr).1) (htrace j).1
    exact ⟨h.1, h.2.trans (htrace j).2⟩
  let d (j : I) : ℝ := (E j).card * ((n : ℝ) - 1)
  let P (η : Config (Site t w) n) := ∑ j, d j * g j η
  have hd (j : I) : 0 ≤ d j := by dsimp [d]; positivity
  have hP := CostTraceLow.finite_moment (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    Finset.univ (fun j η => d j * g j η) (fun j => d j * c)
    (fun j _ => mul_nonneg (hd j) hc)
    (fun j _ => CostTraceLow.scaled_moment (hd j) (hgm j).2)
  have hP' : eLpNorm P 2 μ ≤ ENNReal.ofReal (((n : ℝ) - 1) * D.card * c) := by
    refine hP.trans_eq ?_
    congr 1
    simp only [d, mul_assoc, ← Finset.sum_mul]
    rw [← Nat.cast_sum, hcard]
    ring
  have hfmeas : Measurable f := by
    apply Measurable.pow_const _ 2
    apply (CostTraceLow.boxPair_measurable (by omega : 0 < n) β _ Y _ ?_).1
    apply Measurable.of_eval
    intro I'
    simp only [rotArr, oneArr, RCLike.ofReal_real_eq_id]
    have hc : Continuous fun q : Config (Site t w) n =>
        (Matrix.toEuclideanLin (planeGen A.1 A.2) (q (I' 0).1 : Amb n)) (I' 0).2 :=
      (PiLp.continuous_apply 2 _ (I' 0).2).comp
        ((planeGen A.1 A.2).toEuclideanLin.continuous_of_finiteDimensional.comp
          (continuous_subtype_val.comp (continuous_apply _)))
    exact measurable_const.mul hc.measurable
  have hdom (η) : ‖f η‖ ≤ ‖P η‖ := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (subdivision_cost hn hβ hr (div_le_self (by positivity) hB) Y D _
      (pow_pos (by omega) i) I b E hE hdis hcover hDY A hA η).trans ?_
    simpa only [P, d, g, mul_assoc, Real.norm_eq_abs] using le_abs_self (P η)
  have hnorm := (eLpNorm_mono hfmeas.aestronglyMeasurable hdom).trans hP'
  have hf : MemLp f 2 μ := hnorm.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf, ?_⟩
  simpa only [c, mul_assoc, mul_div_assoc] using hnorm

end SigmaModel.ScreenPairWedge

