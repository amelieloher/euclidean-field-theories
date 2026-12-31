module

public import SigmaModel.Statements.Entropy.Analytic
import SigmaModel.Proofs.Entropy.Cumulant.Independent
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! Independent comparison of the two band restrictions for `TiltCumulantDiameter`, P2:L5251. -/

public section

open Finset MeasureTheory

namespace SigmaModel.TiltCumulantDiameter

private def splitTest {p : ℕ} {S T : Type*} (I : Finset (Fin p))
    (f : Fin p → S → ℂ) (g : Fin p → T → ℂ) (i : Fin p) (y : S × T) : ℂ :=
  if i ∈ I then f i y.1 else g i y.2

private theorem continuous_splitTest {p : ℕ} {S T : Type*} [TopologicalSpace S]
    [TopologicalSpace T] {I : Finset (Fin p)} {f : Fin p → S → ℂ} {g : Fin p → T → ℂ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) (i : Fin p) :
    Continuous (splitTest I f g i) := by
  by_cases hi : i ∈ I
  · have h : splitTest I f g i = fun z => f i z.1 := funext fun _ => ite_eq_left hi
    rw [h]
    exact (hf i).comp continuous_fst
  · have h : splitTest I f g i = fun z => g i z.2 := funext fun _ => ite_eq_right hi
    rw [h]
    exact (hg i).comp continuous_snd

private theorem subset_products {p : ℕ} {S T : Type*} (I B : Finset (Fin p))
    (f : Fin p → S → ℂ) (g : Fin p → T → ℂ) (y : S × T) :
    (∏ i ∈ B, splitTest I f g i y) =
      (∏ i ∈ B ∩ I, f i y.1) * ∏ i ∈ B \ I, g i y.2 := by
  rw [← prod_inter_mul_prod_sdiff B I]
  congr 1
  · exact prod_congr rfl fun i hi => ite_eq_left (mem_inter.mp hi).2
  · exact prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2

private theorem split_cumulant_zero {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [CompactSpace S] [CompactSpace T]
    [SecondCountableTopology S] [SecondCountableTopology T]
    [MeasurableSpace S] [MeasurableSpace T]
    [OpensMeasurableSpace S] [OpensMeasurableSpace T]
    (μ : Measure S) (ν : Measure T) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℕ} (I : Finset (Fin p)) (hI : I.Nonempty) (hIc : I ≠ univ)
    (f : Fin p → S → ℂ) (g : Fin p → T → ℂ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    Bg.jointCumulant (μ.prod ν) (splitTest I f g) = 0 := by
  have hc := continuous_splitTest (I := I) hf hg
  apply EntropyCumulantIndependent.proof (S × T) (μ.prod ν) p (splitTest I f g) I hI hIc
    (fun i => (hc i).measurable)
  · have h := isCompact_univ.exists_bound_of_continuousOn
      (continuous_finsetSum (univ : Finset (Fin p)) fun i _ => (hc i).norm).continuousOn
    obtain ⟨M, hM⟩ := h
    refine ⟨M, fun i y => ?_⟩
    exact (single_le_sum (fun j _ => norm_nonneg (splitTest I f g j y)) (mem_univ i)).trans
      ((le_abs_self _).trans (hM y (Set.mem_univ _)))
  intro B
  simp_rw [subset_products]
  let F := fun x => ∏ i ∈ B ∩ I, f i x
  let G := fun y => ∏ i ∈ B \ I, g i y
  have h₁ : (B ∩ I) \ I = ∅ := by simp [inter_sdiff_assoc]
  have h₂ : (B \ I) \ I = B \ I := by ext i; simp
  rw [h₁, h₂, sdiff_inter_self, inter_assoc, inter_self]
  simp only [prod_empty, mul_one, one_mul]
  change (∫ z, F z.1 * G z.2 ∂μ.prod ν) =
    (∫ z, F z.1 ∂μ.prod ν) * ∫ z, G z.2 ∂μ.prod ν
  rw [integral_prod_mul F G, integral_fun_fst F, integral_fun_snd G]
  simp

/-- The joint pushforward preserves the cumulant. Its product comparison has zero
mixed cumulant and preserves each test's one-variable moments. -/
theorem exists_split_laws {Ω S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    [CompactSpace S] [CompactSpace T]
    [SecondCountableTopology S] [SecondCountableTopology T]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    [OpensMeasurableSpace S] [OpensMeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (r : Ω → S) (s : Ω → T)
    (hr : Measurable r) (hs : Measurable s) {p : ℕ} (I : Finset (Fin p))
    (hI : I.Nonempty) (hIc : I ≠ univ) (Y : Fin p → Ω → ℂ)
    (f : Fin p → S → ℂ) (g : Fin p → T → ℂ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hY : ∀ i q, Y i q = if i ∈ I then f i (r q) else g i (s q)) :
    ∃ (Z : Fin p → S × T → ℂ) (μ ν : ProbabilityMeasure (S × T)),
      (μ : Measure (S × T)) = P.map (fun q => (r q, s q)) ∧
      (ν : Measure (S × T)) = (P.map r).prod (P.map s) ∧
      (∀ i, Continuous (Z i)) ∧
      Bg.jointCumulant P Y = Bg.jointCumulant (μ : Measure (S × T)) Z ∧
      Bg.jointCumulant (ν : Measure (S × T)) Z = 0 ∧
      ∀ i k, let M := ∫ q, ‖Y i q‖ ^ k ∂P
        (∫ z, ‖Z i z‖ ^ k ∂(μ : Measure (S × T))) = M ∧
        (∫ z, ‖Z i z‖ ^ k ∂(ν : Measure (S × T))) = M := by
  let R := fun q => (r q, s q)
  have hR : Measurable R := hr.prodMk hs
  let μ := P.map R
  let ν₁ := P.map r
  let ν₂ := P.map s
  let ν := ν₁.prod ν₂
  let : IsProbabilityMeasure μ := inferInstance
  let : IsProbabilityMeasure ν₁ := inferInstance
  let : IsProbabilityMeasure ν₂ := inferInstance
  let : IsProbabilityMeasure ν := inferInstance
  let Z := splitTest I f g
  have hZ := continuous_splitTest (I := I) hf hg
  refine ⟨Z, ⟨μ, inferInstance⟩, ⟨ν, inferInstance⟩, rfl, rfl, hZ, ?_,
    split_cumulant_zero ν₁ ν₂ I hI hIc f g hf hg, ?_⟩
  · unfold Bg.jointCumulant
    apply sum_congr rfl
    intro a _
    congr 1
    apply prod_congr rfl
    intro B _
    change _ = ∫ z, ∏ i ∈ B, Z i z ∂P.map R
    rw [integral_map hR.aemeasurable
      (continuous_finsetProd _ fun i _ => hZ i).aestronglyMeasurable]
    simp only [splitTest, R, hY]
  · intro i k
    constructor
    · change (∫ z, ‖Z i z‖ ^ k ∂P.map R) = _
      rw [integral_map (f := fun z => ‖Z i z‖ ^ k)
        hR.aemeasurable ((hZ i).norm.pow k).aestronglyMeasurable]
      simp only [Z, splitTest, R, hY]
    · change (∫ z, ‖Z i z‖ ^ k ∂ν) = _
      by_cases hi : i ∈ I
      · simp only [Z, splitTest, hY, ite_eq_left hi]
        rw [integral_fun_fst (fun z => ‖f i z‖ ^ k)]
        simp only [probReal_univ, one_smul]
        exact integral_map hr.aemeasurable ((hf i).norm.pow k).aestronglyMeasurable
      · simp only [Z, splitTest, hY, ite_eq_right hi]
        rw [integral_fun_snd (fun z => ‖g i z‖ ^ k)]
        simp only [probReal_univ, one_smul]
        exact integral_map hs.aemeasurable ((hg i).norm.pow k).aestronglyMeasurable

end SigmaModel.TiltCumulantDiameter
