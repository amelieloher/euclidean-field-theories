module

public import Phi44Eps.Proofs.S10.Calculus.JoinPoints
public import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The form of a join

Paper `paper/phi44eps.tex`, line 3557: `𝒥_B(μ,μ')[q₁,…,q'₁,…] = ∫ μ[q₁,…,k^c] μ'[q'₁,…,k^c] dc`, here as an inequality for the absolute values (`configForm_join_le`).
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelNorm

/-! ### The heat law -/

public theorem isFiniteMeasure_heatLaw : IsFiniteMeasure heatLaw := by
  unfold heatLaw
  exact isFiniteMeasure_withDensity_ofReal integrable_heatKernel.2

private theorem integral_heatLaw (f : Space → ℝ) : ∫ v, f v ∂heatLaw = ∫ v, spaceHeatKernel 1 v * f v := by
  unfold heatLaw
  rw [integral_withDensity_eq_integral_toReal_smul continuous_heatKernel.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (heatKernel_pos v).le, smul_eq_mul]

private theorem heatKernel_neg (v : Space) : spaceHeatKernel 1 (-v) = spaceHeatKernel 1 v := by simp only [spaceHeatKernel, norm_neg]

/-- The displacement `v` with the law `K` between the two points that are removed, as an integral over the positions of both points. -/
private theorem integral_displace {U U' : Space → ℝ} (hU : Continuous U) (hU' : Continuous U') (iU : Integrable U) (iU' : Integrable U') (bU' : ∀ a, |U' a| ≤ 1) (l l' : Space) :
    ∫ v, (∫ a, U (a - l) * U' (a + v - l')) ∂heatLaw = ∫ p : Space × Space, U p.1 * U' p.2 * spaceHeatKernel 1 ((p.1 + l) - (p.2 + l')) := by
  have h1 : Integrable (fun p : Space × Space => U p.1 * U' p.2 * spaceHeatKernel 1 ((p.1 + l) - (p.2 + l'))) (volume.prod volume) := by
    refine (iU.mul_prod iU').mono ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (((hU.comp continuous_fst).mul (hU'.comp continuous_snd)).mul (continuous_heatKernel.comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_pos (heatKernel_pos _)]
      exact heatKernel_le_one _
  have h2 : Integrable (fun p : Space × Space => U p.1 * U' (p.1 + l + p.2 - l') * spaceHeatKernel 1 p.2) (volume.prod volume) := by
    refine (iU.mul_prod integrable_heatKernel).mono ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (((hU.comp continuous_fst).mul (hU'.comp (by fun_prop))).mul (continuous_heatKernel.comp continuous_snd)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_of_le_one_right (norm_nonneg _) (bU' _)
  rw [integral_heatLaw, Measure.volume_eq_prod, integral_prod _ h1]
  have h3 (a : Space) : ∫ y, U a * U' y * spaceHeatKernel 1 ((a + l) - (y + l')) = ∫ v, U a * U' (a + l + v - l') * spaceHeatKernel 1 v := by
    rw [← integral_add_left_eq_self _ (a + l - l')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    have e1 : a + l - l' + v = a + l + v - l' := by abel
    have e2 : a + l - (a + l + v - l' + l') = -v := by abel
    rw [e1, e2, heatKernel_neg]
  simp only [h3]
  rw [integral_integral_swap h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [← integral_const_mul, ← integral_add_right_eq_self _ l]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [add_sub_cancel_right]
  ring

/-! ### Products of signed measures -/

section Prod

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem mul_flip_eq : (ContinuousLinearMap.mul ℝ ℝ).flip = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
  ext
  simp

/-- Fubini's theorem for the product of two signed measures. -/
private theorem integral_prod_signed (μ : SignedMeasure X) (μ' : SignedMeasure Y) {g : X × Y → ℝ} (hg : Integrable g (μ.variation.prod μ'.variation)) :
    ∫ᵛ p, g p ∂•(μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)) = ∫ᵛ x, (∫ᵛ y, g (x, y) ∂•μ') ∂•μ := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation μ'
  rw [VectorMeasure.integral_prod_smul hg, mul_flip_eq]

/-- The integral against a product in terms of the Jordan decompositions. -/
private theorem integral_prod_jordan (μ : SignedMeasure X) (μ' : SignedMeasure Y) {g : X × Y → ℝ} (hg : StronglyMeasurable g) {B : ℝ} (hB : ∀ p, |g p| ≤ B) :
    ∫ᵛ p, g p ∂•(μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)) =
      (∫ p, g p ∂(μ.toJordanDecomposition.posPart.prod μ'.toJordanDecomposition.posPart) + ∫ p, g p ∂(μ.toJordanDecomposition.negPart.prod μ'.toJordanDecomposition.negPart)) -
      (∫ p, g p ∂(μ.toJordanDecomposition.posPart.prod μ'.toJordanDecomposition.negPart) + ∫ p, g p ∂(μ.toJordanDecomposition.negPart.prod μ'.toJordanDecomposition.posPart)) := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation μ'
  have hi (α : Measure (X × Y)) [IsFiniteMeasure α] : Integrable g α := Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  have hx (x : X) : Integrable (fun y => g (x, y)) μ'.variation :=
    Integrable.of_bound (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable B (Filter.Eventually.of_forall fun y => hB _)
  have hj (β : Measure Y) [IsFiniteMeasure β] : Integrable (fun x => ∫ y, g (x, y) ∂β) μ.variation := (hi (μ.variation.prod β)).integral_prod_left
  rw [integral_prod_signed μ μ' (hi _)]
  simp only [fun x => integral_jordan μ' (hx x)]
  rw [VectorMeasure.integral_fun_sub (hj _) (hj _), integral_jordan μ (hj _), integral_jordan μ (hj _), integral_prod _ (hi _), integral_prod _ (hi _),
    integral_prod _ (hi _), integral_prod _ (hi _)]
  ring

end Prod

/-! ### The form of a join -/

section Join

variable {n : ℕ} {B : Finset (Fin n)} {q : Fin n → Space → ℝ} {a : Fin n → Space}

private theorem isTuple_side {S : Finset (Fin n)} (hS : S.Nonempty) (hq : ∀ i, IsUnitTest (a i) (q i)) :
    IsTuple (fun k : Fin #S => q (S.orderEmbOfFin rfl k)) ⟨0, hS.card_pos⟩ 1 := isTuple_unitTest (fun k => hq (S.orderEmbOfFin rfl k)) _

private theorem continuous_sideProd (S : Finset (Fin n)) (hq : ∀ i, IsUnitTest (a i) (q i)) :
    Continuous fun p : (Fin (#S + 1) → Space) × Space => sideProd S q p.1 p.2 :=
  continuous_finsetProd _ fun i _ => (hq _).contDiff.continuous.comp (by fun_prop)

private theorem abs_sideProd_le (S : Finset (Fin n)) (hq : ∀ i, IsUnitTest (a i) (q i)) (z : Fin (#S + 1) → Space) (x : Space) : |sideProd S q z x| ≤ 1 := by
  rw [sideProd, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => unitTest_abs_le (hq _) _

private theorem integrable_sideProd {S : Finset (Fin n)} (hS : S.Nonempty) (hq : ∀ i, IsUnitTest (a i) (q i)) (z : Fin (#S + 1) → Space) : Integrable (sideProd S q z) :=
  (isTuple_side hS hq).integrable_point fun k => z k.castSucc

private theorem exists_integral_sideProd_le {S : Finset (Fin n)} (hS : S.Nonempty) (hq : ∀ i, IsUnitTest (a i) (q i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin (#S + 1) → Space, ∫ x, |sideProd S q z x| ≤ C :=
  ⟨1 ^ #S * ∫ x, |q (S.orderEmbOfFin rfl ⟨0, hS.card_pos⟩) x|, mul_nonneg (by simp) (integral_nonneg fun _ => abs_nonneg _),
    fun z => (isTuple_side hS hq).integral_abs_le fun k => z k.castSucc⟩

public theorem isTuple_joinTests {S : Finset (Fin n)} (hS : S.Nonempty) (hq : ∀ i, IsUnitTest (a i) (q i)) (c : Space) :
    IsTuple (joinTests S q c) (Fin.castSucc ⟨0, hS.card_pos⟩) 1 := by
  have ht := isTuple_side hS hq
  refine ⟨Fin.lastCases ?_ fun k => ?_, le_rfl, Fin.lastCases ?_ fun k => ?_, ?_⟩
  · rw [joinTests_castSucc]; exact ht.integrable
  · rw [joinTests_last]; exact (contDiff_halfKernel c).continuous
  · rw [joinTests_castSucc]; exact ht.continuous k
  · rw [joinTests_last]; exact fun z => (abs_of_nonneg (halfKernel_nonneg c z)).trans_le (halfKernel_le_one c z)
  · rw [joinTests_castSucc]; exact ht.bound k

/-- The integral of the tests over the displacement `v` in the join. -/
private def joinInner (B : Finset (Fin n)) (q : Fin n → Space → ℝ) (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) : ℝ :=
  ∫ v, tupleInt q (joinPoints B p.1 p.2 v) ∂heatLaw

private theorem joinInner_eq (hB : B.Nonempty) (hB' : Bᶜ.Nonempty) (hq : ∀ i, IsUnitTest (a i) (q i)) (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) :
    joinInner B q p = ∫ x : Space × Space, sideProd B q p.1 x.1 * sideProd Bᶜ q p.2 x.2 * spaceHeatKernel 1 ((x.1 + p.1 (Fin.last _)) - (x.2 + p.2 (Fin.last _))) := by
  simp only [joinInner, tupleInt, prod_joinPoints]
  exact integral_displace ((continuous_sideProd B hq).comp (Continuous.prodMk_right p.1)) ((continuous_sideProd Bᶜ hq).comp (Continuous.prodMk_right p.2))
    (integrable_sideProd hB hq p.1) (integrable_sideProd hB' hq p.2) (abs_sideProd_le Bᶜ hq p.2) _ _

private theorem configForm_join_eq (hB : B.Nonempty) (hq : ∀ i, IsUnitTest (a i) (q i)) (μ : SignedMeasure (Fin (#B + 1) → Space)) (μ' : SignedMeasure (Fin (#Bᶜ + 1) → Space)) :
    configForm (signedJoin heatLaw B μ μ') q = ∫ᵛ p, joinInner B q p ∂•(μ.prod μ' (ContinuousLinearMap.mul ℝ ℝ)) := by
  have := isFiniteMeasure_heatLaw
  obtain ⟨j, hj⟩ := hB
  have ht := isTuple_unitTest hq j
  have hJ := measurable_joinPoints (m := #B + 1) (m' := #Bᶜ + 1) B
  have hs : StronglyMeasurable fun p : ((Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) × Space => tupleInt q (joinPoints B p.1.1 p.1.2 p.2) :=
    (ht.continuous_tupleInt.measurable.comp hJ).stronglyMeasurable
  have hG : StronglyMeasurable (joinInner B q) := hs.integral_prod_right'
  have hb (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) : |joinInner B q p| ≤ (1 ^ n * ∫ x, |q j x|) * heatLaw.real Set.univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun v => ht.abs_tupleInt_le _)
  have hfin (α : Measure (Fin (#B + 1) → Space)) (β : Measure (Fin (#Bᶜ + 1) → Space)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      IsFiniteMeasure (measureJoin heatLaw B α β) := by unfold measureJoin; infer_instance
  have hint (α : Measure (Fin (#B + 1) → Space)) (β : Measure (Fin (#Bᶜ + 1) → Space)) [IsFiniteMeasure α] [IsFiniteMeasure β] :
      ∫ z, tupleInt q z ∂measureJoin heatLaw B α β = ∫ p, joinInner B q p ∂(α.prod β) := by
    rw [measureJoin, integral_map hJ.aemeasurable ht.continuous_tupleInt.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound hs.aestronglyMeasurable _ (Filter.Eventually.of_forall fun p => ht.abs_tupleInt_le _))
  have i1 (α : Measure (Fin n → Space)) [IsFiniteMeasure α] : Integrable (tupleInt q) α := ht.integrable_tupleInt α
  rw [configForm_eq, signedJoin, integral_signedDiff _ _ (i1 _) (i1 _), integral_add_measure (i1 _) (i1 _), integral_add_measure (i1 _) (i1 _), hint, hint, hint, hint,
    integral_prod_jordan μ μ' hG hb]

/-- **The form of a join** (line 3557). -/
public theorem configForm_join_le (hB : B.Nonempty) (hB' : Bᶜ.Nonempty) (hq : ∀ i, IsUnitTest (a i) (q i)) (μ : SignedMeasure (Fin (#B + 1) → Space))
    (μ' : SignedMeasure (Fin (#Bᶜ + 1) → Space)) :
    ‖configForm (signedJoin heatLaw B μ μ') q‖ₑ ≤ ∫⁻ c, ‖configForm μ (joinTests B q c)‖ₑ * ‖configForm μ' (joinTests Bᶜ q c)‖ₑ := by
  have := isFiniteMeasure_variation μ
  have := isFiniteMeasure_variation μ'
  obtain ⟨C, hC, hCle⟩ := exists_integral_sideProd_le hB hq
  obtain ⟨C', hC', hCle'⟩ := exists_integral_sideProd_le hB' hq
  let F : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space) → Space → Space × Space → ℝ := fun p c x =>
    (∏ k, joinTests B q c k (x.1 + p.1 k)) * ∏ k, joinTests Bᶜ q c k (x.2 + p.2 k)
  have hF (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) (c : Space) (x : Space × Space) : F p c x =
      sideProd B q p.1 x.1 * sideProd Bᶜ q p.2 x.2 * (halfKernel c (x.1 + p.1 (Fin.last _)) * halfKernel c (x.2 + p.2 (Fin.last _))) := by
    simp only [F, prod_joinTests]
    ring
  have hFn (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) (x : Space × Space) : ∫ c, ‖F p c x‖ =
      |sideProd B q p.1 x.1| * |sideProd Bᶜ q p.2 x.2| * spaceHeatKernel 1 ((x.1 + p.1 (Fin.last _)) - (x.2 + p.2 (Fin.last _))) := by
    rw [← integral_halfKernel_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    rw [hF, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (halfKernel_nonneg _ _) (halfKernel_nonneg _ _))]
  have c1 := continuous_sideProd B hq
  have c2 := continuous_sideProd Bᶜ hq
  have hdom (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) :
      Integrable fun x : Space × Space => |sideProd B q p.1 x.1| * |sideProd Bᶜ q p.2 x.2| := (integrable_sideProd hB hq p.1).abs.mul_prod (integrable_sideProd hB' hq p.2).abs
  have hle (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) (x : Space × Space) : ∫ c, ‖F p c x‖ ≤ |sideProd B q p.1 x.1| * |sideProd Bᶜ q p.2 x.2| := by
    rw [hFn]
    exact mul_le_of_le_one_right (by positivity) (heatKernel_le_one _)
  have hI (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) : Integrable fun x : Space × Space => ∫ c, ‖F p c x‖ := by
    refine (hdom p).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · simp only [hFn]
      exact ((((c1.comp (Continuous.prodMk_right p.1)).comp continuous_fst).abs.mul ((c2.comp (Continuous.prodMk_right p.2)).comp continuous_snd).abs).mul
        (continuous_heatKernel.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hle p x
  have h1 (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) : joinInner B q p = ∫ x, ∫ c, F p c x := by
    rw [joinInner_eq hB hB' hq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hF]
    rw [integral_const_mul, integral_halfKernel_mul]
  rw [configForm_join_eq hB hq]
  simp only [h1]
  refine (enorm_integral_triple_le _ volume volume (B := C * C') ?_ (fun p x => ?_) hI fun p => ?_).trans (lintegral_mono fun c => ?_)
  · simp only [hF]
    refine Continuous.stronglyMeasurable (Continuous.mul (Continuous.mul ?_ ?_) (Continuous.mul ?_ ?_))
    · exact c1.comp (f := fun p : ((Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) × (Space × (Space × Space)) => (p.1.1, p.2.2.1)) (by fun_prop)
    · exact c2.comp (f := fun p : ((Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) × (Space × (Space × Space)) => (p.1.2, p.2.2.2)) (by fun_prop)
    · exact continuous_halfKernel.comp
        (f := fun p : ((Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) × (Space × (Space × Space)) => (p.2.1, p.2.2.1 + p.1.1 (Fin.last _))) (by fun_prop)
    · exact continuous_halfKernel.comp
        (f := fun p : ((Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) × (Space × (Space × Space)) => (p.2.1, p.2.2.2 + p.1.2 (Fin.last _))) (by fun_prop)
  · simp only [hF]
    exact (integrable_halfKernel_mul _ _).const_mul _
  · refine (integral_mono (hI p) (hdom p) (hle p)).trans ?_
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x => |sideProd B q p.1 x|) fun x => |sideProd Bᶜ q p.2 x|]
    exact mul_le_mul (hCle _) (hCle' _) (integral_nonneg fun _ => abs_nonneg _) hC
  · have h2 (p : (Fin (#B + 1) → Space) × (Fin (#Bᶜ + 1) → Space)) : ∫ x, F p c x = tupleInt (joinTests B q c) p.1 * tupleInt (joinTests Bᶜ q c) p.2 := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_mul (fun x => ∏ k, joinTests B q c k (x + p.1 k)) fun x => ∏ k, joinTests Bᶜ q c k (x + p.2 k)
    simp only [h2]
    rw [integral_prod_signed μ μ' (((isTuple_joinTests hB hq c).integrable_tupleInt _).mul_prod ((isTuple_joinTests hB' hq c).integrable_tupleInt _)), ← enorm_mul]
    refine le_of_eq (congrArg _ ?_)
    have h3 (z : Fin (#B + 1) → Space) : ∫ᵛ y, tupleInt (joinTests B q c) z * tupleInt (joinTests Bᶜ q c) y ∂•μ' =
        configForm μ' (joinTests Bᶜ q c) • tupleInt (joinTests B q c) z := by
      rw [smul_eq_mul, mul_comm, configForm_eq]
      exact VectorMeasure.integral_fun_smul _ _ _ _
    simp only [h3]
    rw [VectorMeasure.integral_fun_smul, smul_eq_mul, mul_comm, configForm_eq μ]

end Join

end Phi44Eps.Proofs.KernelNorm
