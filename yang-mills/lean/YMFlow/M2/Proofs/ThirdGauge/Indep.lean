module

public import YMFlow.M2.Proofs.ThirdGauge.Pair
import YMFlow.Lib.Misc.Misc09

/-!
# x.thirdgauge: independence of `X_{k+1}` and `Z_k` (10:273)

"Then `X_m = B` and `X_k = J_kX_{k+1} + Z_k`, where `Z_k` is independent of `X_{k+1}`." The fields
`X_k` are measurable functions of the family, `X_{k+1}` is a function of `Z_{k+1}, …`, hence independent
of `Z_k`, and an expectation of a bounded function of the pair is an iterated expectation.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdGauge

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- For independent `U`, `V` and a bounded measurable `F`, `E[F(U,V)] = E_ω E_ω' F(U ω, V ω')`. -/
theorem integral_indep {Ω α γ : Type} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α} {V : Ω → γ} (hU : Measurable U)
    (hV : Measurable V) (hUV : IndepFun U V P) {F : α → γ → ℝ} (hF : Measurable (Function.uncurry F))
    {c : ℝ} (hc : ∀ x y, |F x y| ≤ c) :
    Integrable (fun ω => ∫ ω', F (U ω) (V ω') ∂P) P ∧
      ∫ ω, F (U ω) (V ω) ∂P = ∫ ω, ∫ ω', F (U ω) (V ω') ∂P ∂P := by
  haveI : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  haveI : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hUV
  have hint : Integrable (Function.uncurry F) ((P.map U).prod (P.map V)) :=
    Integrable.of_bound hF.aestronglyMeasurable c (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact hc _ _)
  have hinner : ∀ x, ∫ y, F x y ∂(P.map V) = ∫ ω', F x (V ω') ∂P := fun x =>
    integral_map hV.aemeasurable (hF.comp measurable_prodMk_left).aestronglyMeasurable
  have hsm : StronglyMeasurable fun x => ∫ y, F x y ∂(P.map V) :=
    hF.stronglyMeasurable.integral_prod_right
  have hout := hint.integral_prod_left
  simp only [Function.uncurry_apply_pair] at hout
  refine ⟨?_, ?_⟩
  · have h := (integrable_map_measure hsm.aestronglyMeasurable hU.aemeasurable).1 hout
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, hinner]
  · have h1 : ∫ ω, F (U ω) (V ω) ∂P = ∫ z, Function.uncurry F z ∂(P.map fun ω => (U ω, V ω)) :=
      (integral_map (hU.prodMk hV).aemeasurable hF.aestronglyMeasurable).symm
    rw [h1, hmap, integral_prod _ hint]
    simp only [Function.uncurry_apply_pair]
    rw [integral_map hU.aemeasurable hsm.aestronglyMeasurable]
    simp only [hinner]

variable {p : BlockParams} {m' n : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀}
  {Z : ℕ → Ω₀ → Field ℤ (Lie N)}

/-- The measurable function of the family `Z_{k+1}, …` which is `X_{k+1}`. -/
def phiOf (p : BlockParams) (m' n : ℕ) (B : Field ℤ (Lie N)) (k : ℕ)
    (S : Finset (Fin n)) (hS : ∀ i : Fin n, k < i.val → i ∈ S) (w : S → Field ℤ (Lie N)) :
    Field ℤ (Lie N) :=
  (Jmulti p (m' + (k + 1)) (n - (k + 1))).act B + fun e =>
    ∑ i ∈ Finset.range (n - (k + 1)),
      if h : k + 1 + i < n then (Jmulti p (m' + (k + 1)) i).act (w ⟨⟨k + 1 + i, h⟩, hS _ (by
        show k < k + 1 + i; omega)⟩) e else 0

theorem measurable_phiOf (B : Field ℤ (Lie N)) (k : ℕ) (S : Finset (Fin n))
    (hS : ∀ i : Fin n, k < i.val → i ∈ S) : Measurable (phiOf (N := N) p m' n B k S hS) := by
  unfold phiOf
  refine measurable_const.add (measurable_pi_lambda _ fun e => ?_)
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases h : k + 1 + i < n
  · simp only [h, dite_true]
    exact (measurable_pi_apply e).comp ((Lib.Misc.measurable_act' _).comp (measurable_pi_apply _))
  · simp only [h, dite_false]
    exact measurable_const

theorem measurable_telescopeField (hZm : ∀ i < n, Measurable (Z i)) (B : Field ℤ (Lie N)) (k : ℕ) :
    Measurable fun ω => telescopeField p m' n B Z k ω := by
  unfold telescopeField
  refine measurable_const.add (measurable_pi_lambda _ fun e => ?_)
  exact Finset.measurable_sum _ fun i hi =>
    (measurable_pi_apply e).comp ((Lib.Misc.measurable_act' _).comp (hZm _ (by
      have := Finset.mem_range.1 hi; omega)))

theorem measurable_X (hZ : IsLevelFamily p m' n P Z) (B : Field ℤ (Lie N)) (k : ℕ) :
    Measurable fun ω => telescopeField p m' n B Z k ω :=
  measurable_telescopeField (fun i hi => (hZ.2.2 ⟨i, hi⟩).1) B k

/-- `X_{k+1}` and `Z_k` are independent. -/
theorem indep_X_Z (hZ : IsLevelFamily p m' n P Z) (B : Field ℤ (Lie N)) {k : ℕ} (hk : k < n) :
    IndepFun (fun ω => telescopeField p m' n B Z (k + 1) ω) (Z k) P := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter fun i => k < i.val
  set T : Finset (Fin n) := {⟨k, hk⟩}
  have hS : ∀ i : Fin n, k < i.val → i ∈ S := fun i hi => by simp [S, hi]
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp [S]
  have hmeas : ∀ i : Fin n, Measurable (Z i) := fun i => (hZ.2.2 i).1
  have hind := hZ.2.1.indepFun_finset S T hST hmeas
  have hT : (⟨k, hk⟩ : Fin n) ∈ T := Finset.mem_singleton_self _
  have h := hind.comp (measurable_phiOf (p := p) (m' := m') B k S hS)
    (measurable_pi_apply (⟨⟨k, hk⟩, hT⟩ : T))
  refine h.congr ?_ ?_
  · refine Filter.Eventually.of_forall fun ω => ?_
    simp only [Function.comp_apply]
    unfold phiOf telescopeField
    congr 1
    funext e
    refine Finset.sum_congr rfl fun i hi => ?_
    have h' : k + 1 + i < n := by have := Finset.mem_range.1 hi; omega
    simp only [h', dite_true]
  · exact Filter.Eventually.of_forall fun ω => rfl

end YMFlow.M2.Proofs.ThirdGauge
