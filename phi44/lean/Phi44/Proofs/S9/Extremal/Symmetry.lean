module

public import Phi44.Defs.S9.FiniteVolume
import Phi44.Proofs.Foundations.GPPS.Limit.FreeShift
import Phi44.Proofs.Foundations.GPPS.Limit.Kernel
import Phi44.Proofs.Foundations.GPPS.Limit.Plus
import Mathlib.MeasureTheory.Constructions.Pi

/-! Covariance of the specification and the extremal states at zero field, phi44.tex line 2783. -/

open MeasureTheory Filter Finset
open scoped ENNReal

namespace Phi44.Proofs.Extremal

open GPPSLimit

private theorem measurable_weight (g m : ℝ) (U : Finset Site) (η : Field) :
    Measurable (boltzmannWeight g m 0 U η) := by
  have he : Measurable (localEnergy g m 0 U) := by
    unfold localEnergy latticeGrad
    refine Finset.measurable_sum _ fun x _ => ?_
    have hgrad (y : Site) (k : Fin 4) :
        Measurable (fun φ : Field => (φ (y + unitVec k) - φ y) ^ 2 / 2) := by fun_prop
    have hs : Measurable (fun φ : Field => ∑ k : Fin 4,
        ((φ (x + unitVec k) - φ x) ^ 2 / 2 + if x - unitVec k ∈ U then 0
          else (φ (x - unitVec k + unitVec k) - φ (x - unitVec k)) ^ 2 / 2)) := by
      refine Finset.measurable_sum _ fun k _ => (hgrad x k).add ?_
      by_cases hk : x - unitVec k ∈ U
      · simp only [ite_eq_left hk]; exact measurable_const
      · simpa only [ite_eq_right hk] using hgrad (x - unitVec k) k
    exact ((hs.add (by fun_prop)).add (by fun_prop)).sub (by fun_prop)
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (he.comp (measurable_glue U η)).neg)

private theorem lintegral_spec (g m : ℝ) (U : Finset Site) (η : Field)
    {F : Field → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ φ, F φ ∂specification g m 0 U η) =
      (∫⁻ z, boltzmannWeight g m 0 U η z)⁻¹ *
        ∫⁻ z, boltzmannWeight g m 0 U η z * F (glue U z η) := by
  rw [specification, lintegral_smul_measure, lintegral_map hF (measurable_glue U η)]
  apply congrArg ((∫⁻ z, boltzmannWeight g m 0 U η z)⁻¹ * ·)
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_weight g m U η) (hF.comp (measurable_glue U η))

private theorem specification_covariant {g m : ℝ} {U V : Finset Site} {η : Field}
    {T : Field → Field} (hT : Measurable T) (E : (V → ℝ) ≃ᵐ (U → ℝ))
    (hE : MeasurePreserving E volume volume)
    (hglue : ∀ z, T (glue V z η) = glue U (E z) (T η))
    (henergy : ∀ z, boltzmannWeight g m 0 V η z = boltzmannWeight g m 0 U (T η) (E z)) :
    (specification g m 0 V η).map T = specification g m 0 U (T η) := by
  ext A hA
  let F : Field → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  suffices hh : (∫⁻ φ, F φ ∂(specification g m 0 V η).map T) =
      ∫⁻ φ, F φ ∂specification g m 0 U (T η) by
    simpa only [F, lintegral_indicator hA, lintegral_const, one_mul, Measure.restrict_apply_univ]
      using hh
  rw [lintegral_map hF hT, lintegral_spec _ _ _ _
    (show Measurable (fun φ => F (T φ)) from hF.comp hT), lintegral_spec _ _ _ _ hF]
  simp only [hglue, henergy]
  congr 1
  · exact congrArg Inv.inv (hE.lintegral_comp_emb E.measurableEmbedding _)
  · exact hE.lintegral_comp_emb E.measurableEmbedding
      (fun z => boltzmannWeight g m 0 U (T η) z * F (glue U z (T η)))

private theorem measurable_shift (a : Site) : Measurable (shiftField a) := by
  unfold shiftField
  fun_prop

private theorem shift_specification (g m : ℝ) (U : Finset Site) (a : Site) (η : Field) :
    (specification g m 0 (translateSites U a) η).map (shiftField a) =
      specification g m 0 U (shiftField a η) := by
  let e : U ≃ translateSites U a :=
    { toFun := fun x => ⟨x.val + a, mem_translateSites.mpr x.property⟩
      invFun := fun y => ⟨y.val - a,
        (mem_translateSites (a := a)).mp (by simpa only [sub_add_cancel] using y.property)⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val a)
      right_inv := fun y => Subtype.ext (sub_add_cancel y.val a) }
  let E := MeasurableEquiv.piCongrLeft (fun _ : U => ℝ) e.symm
  have hE : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : U => ℝ) e.symm
  have hglue (z : translateSites U a → ℝ) :
      shiftField a (glue (translateSites U a) z η) = glue U (E z) (shiftField a η) := by
    funext x
    by_cases hx : x ∈ U
    · simp [shiftField, glue, hx, mem_translateSites.mpr hx, E, e,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    · simp only [shiftField, glue, dite_eq_right hx, dite_eq_right (mt mem_translateSites.mp hx)]
  refine specification_covariant (measurable_shift a) E hE hglue fun z => ?_
  unfold boltzmannWeight
  rw [← hglue z]
  have he (φ : Field) : localEnergy g m 0 (translateSites U a) φ =
      localEnergy g m 0 U (shiftField a φ) := by
    unfold localEnergy
    rw [show (∑ x ∈ translateSites U a, _) =
      ∑ x ∈ U.map (Equiv.addRight a).toEmbedding, _ from rfl, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hgrad (x : Site) (k : Fin 4) :
        latticeGrad k (shiftField a φ) x = latticeGrad k φ (x + a) := by
      simp only [latticeGrad, shiftField, add_right_comm x (unitVec k) a]
    simp only [show ((Equiv.addRight a).toEmbedding) x = x + a from rfl, hgrad, shiftField,
      add_sub_right_comm, mem_translateSites]
  rw [he]

private theorem flip_specification (g m : ℝ) (U : Finset Site) (η : Field) :
    (specification g m 0 U η).map (fun φ => -φ) = specification g m 0 U (-η) := by
  let E := (Homeomorph.neg (U → ℝ)).toMeasurableEquiv
  have hE : MeasurePreserving E volume volume := Measure.measurePreserving_neg _
  have hglue (z : U → ℝ) : -glue U z η = glue U (E z) (-η) := by
    funext x
    by_cases hx : x ∈ U <;> simp [E, glue, hx]
  refine specification_covariant (by fun_prop) E hE hglue fun z => ?_
  unfold boltzmannWeight
  rw [← hglue z]
  have he (φ : Field) : localEnergy g m 0 U (-φ) = localEnergy g m 0 U φ := by
    unfold localEnergy
    refine Finset.sum_congr rfl fun x _ => ?_
    have hgrad (y : Site) (k : Fin 4) :
        latticeGrad k (-φ) y ^ 2 = latticeGrad k φ y ^ 2 := by
      simp only [latticeGrad, Pi.neg_apply]
      ring
    simp only [hgrad, Pi.neg_apply, zero_mul, sub_zero]
    ring
  rw [he]

private theorem map_gibbs {g m : ℝ} {μ : Measure Field} (hμ : IsGibbs g m 0 μ)
    {T : Field → Field} (hT : Measurable T) (V : Finset Site → Finset Site)
    (hV : ∀ U η, (specification g m 0 (V U) η).map T = specification g m 0 U (T η)) :
    IsGibbs g m 0 (μ.map T) := by
  let : IsProbabilityMeasure μ := hμ.1
  refine ⟨inferInstance, fun U A hA => ?_⟩
  rw [Measure.map_apply hT hA, hμ.2 (V U) _ (hT hA)]
  have he : Measurable (fun η => specification g m 0 U η A) :=
    (Measure.measurable_coe hA).comp (specification_measurable g m 0 U)
  rw [lintegral_map he hT]
  congr 1
  funext η
  rw [← hV, Measure.map_apply hT hA]

private theorem measurable_temperedSet :
    MeasurableSet {φ : Field | ∃ C : ℝ, ∀ r : ℕ,
      ∑ x ∈ siteBall r, φ x ^ 2 ≤ C * (siteBall r).card} := by
  have he : {φ : Field | ∃ C : ℝ, ∀ r : ℕ,
      ∑ x ∈ siteBall r, φ x ^ 2 ≤ C * (siteBall r).card} =
      ⋃ n : ℕ, ⋂ r : ℕ, {φ : Field | ∑ x ∈ siteBall r, φ x ^ 2 ≤ (n : ℝ) * (siteBall r).card} := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨C, hC⟩
      obtain ⟨n, hn⟩ := exists_nat_ge C
      exact ⟨n, fun r => (hC r).trans (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _))⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun r =>
    measurableSet_le (by fun_prop) measurable_const


/-- At zero field spin flip sends tempered Gibbs measures to tempered Gibbs measures. -/
public theorem flip_tempered {g m : ℝ} {μ : Measure Field} (hμ : IsTemperedGibbs g m 0 μ) :
    IsTemperedGibbs g m 0 (μ.map (fun φ => -φ)) := by
  have hn : Measurable (fun φ : Field => -φ) := by fun_prop
  refine ⟨map_gibbs hμ.1 hn id (flip_specification g m), ?_⟩
  unfold IsTempered
  apply (ae_map_iff hn.aemeasurable measurable_temperedSet).2
  filter_upwards [hμ.2] with φ hφ
  simpa only [Pi.neg_apply, neg_sq] using hφ

/-- Spin flip reverses stochastic order. -/
public theorem flip_order {μ ν : Measure Field} (h : StochasticLE μ ν) :
    StochasticLE (ν.map (fun φ => -φ)) (μ.map (fun φ => -φ)) := by
  intro s F hF hm hb
  have hn : Measurable (fun φ : Field => -φ) := by fun_prop
  have hme : Measurable (fun φ => F (restrictTo s φ)) :=
    hF.measurable.comp (Measurable.of_eval fun x => measurable_pi_apply x.val)
  rw [integral_map hn.aemeasurable hme.aestronglyMeasurable,
    integral_map hn.aemeasurable hme.aestronglyMeasurable]
  obtain ⟨C, hC⟩ := hb
  have ho := h s (fun z => -F (-z)) (hF.comp continuous_neg).neg
    (fun _ _ hxy => neg_le_neg (hm (fun i => neg_le_neg (hxy i))))
    ⟨C, fun z => (abs_neg _).trans_le (hC (-z))⟩
  simp only [integral_neg] at ho
  exact neg_le_neg_iff.mp ho

/-- Double spin flip is the identity on laws. -/
public theorem flip_twice (μ : Measure Field) :
    (μ.map (fun φ => -φ)).map (fun φ => -φ) = μ := by
  have hn : Measurable (fun φ : Field => -φ) := by fun_prop
  rw [Measure.map_map hn hn, show (fun φ : Field => -φ) ∘ (fun φ => -φ) = id by
    funext φ; exact neg_neg φ, Measure.map_id]

private theorem abs_le_of_mem_box {r : ℕ} {x : Site} (hx : x ∈ box r) (k : Fin 4) :
    |x k| ≤ (r : ℤ) := abs_le.mpr (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) k))

private theorem box_mem_siteBall {r : ℕ} {x : Site} (hx : x ∈ box r) :
    x ∈ siteBall (2 * r) := by
  have hab (i : Fin 4) := abs_le_of_mem_box hx i
  rw [siteBall, mem_filter]
  constructor
  · rw [box, Fintype.mem_piFinset]
    intro i
    refine Finset.mem_Icc.mpr (abs_le.mp ((hab i).trans ?_))
    push_cast
    omega
  · dsimp only [siteNorm]
    have h (i : Fin 4) : (x i : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
      have hh : |(x i : ℝ)| ≤ r := by
        rw [← Int.cast_abs]
        exact (Int.cast_le (R := ℝ)).mpr (hab i)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg (α := ℝ) r)).2 hh
    have hs : (∑ i, (x i : ℝ) ^ 2) ≤ 4 * (r : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ _ : Fin 4, (r : ℝ) ^ 2 := sum_le_sum fun i _ => h i
        _ = _ := by simp
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_le_left (by positivity)]
    nlinarith only [hs]

private theorem box_card (r : ℕ) : (box r).card = (2 * r + 1) ^ 4 := by
  have h : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
  simp only [box, Fintype.card_piFinset, h, prod_const, card_univ, Fintype.card_fin]

private theorem balls_mono {r t : ℕ} (h : r ≤ t) : siteBall r ⊆ siteBall t := by
  intro x hx
  obtain ⟨hb, hn⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨?_, hn.trans (Nat.cast_le.mpr h)⟩
  rw [box, Fintype.mem_piFinset]
  exact fun k => Finset.mem_Icc.mpr
    (abs_le.mp ((abs_le_of_mem_box hb k).trans (Int.ofNat_le.mpr h)))

private theorem translate_ball_subset (a : Site) {K : ℕ} (hK : a ∈ box K) (r : ℕ) :
    translateSites (siteBall r) a ⊆ siteBall (2 * (r + K)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  apply box_mem_siteBall
  rw [box, Fintype.mem_piFinset]
  intro k
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  change |y k + a k| ≤ ((r + K : ℕ) : ℤ)
  rw [Nat.cast_add]
  exact (abs_add_le ..).trans (add_le_add
    (abs_le_of_mem_box (Finset.mem_filter.mp hy).1 k) (abs_le_of_mem_box hK k))

private theorem ball_card_ratio (K r : ℕ) :
    ((siteBall (2 * (r + K))).card : ℝ) ≤ (4 * (K : ℝ) + 5) ^ 4 * (siteBall r).card := by
  have hlo : (box (r / 2)).card ≤ (siteBall r).card :=
    Finset.card_le_card fun _ hx => balls_mono (by omega) (box_mem_siteBall hx)
  have hhi : (siteBall (2 * (r + K))).card ≤ (box (2 * (r + K))).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hb : 4 * (r + K) + 1 ≤ (4 * K + 5) * (2 * (r / 2) + 1) := by
    have hh : r ≤ 2 * (r / 2) + 1 := by omega
    calc
      _ ≤ 8 * (r / 2) + (4 * K + 5) := by omega
      _ ≤ 8 * (r / 2) + (4 * K + 5) + (8 * K + 2) * (r / 2) := Nat.le_add_right _ _
      _ = _ := by ring
  have hh : (box (2 * (r + K))).card ≤ (4 * K + 5)^4 * (box (r / 2)).card := by
    rw [box_card, box_card, ← mul_pow]
    convert Nat.pow_le_pow_left hb 4 using 2
    omega
  have H := hhi.trans (hh.trans (Nat.mul_le_mul_left _ hlo))
  exact_mod_cast H

/-- Translates of a tempered Gibbs law are tempered Gibbs laws. -/
public theorem shift_tempered {g m : ℝ} {μ : Measure Field} (hμ : IsTemperedGibbs g m 0 μ)
    (a : Site) : IsTemperedGibbs g m 0 (μ.map (shiftField a)) := by
  refine ⟨map_gibbs hμ.1 (measurable_shift a) (fun U => translateSites U a)
    (fun U => shift_specification g m U a), ?_⟩
  obtain ⟨K, hK⟩ := (eventually_mem_box a).exists
  apply (ae_map_iff (measurable_shift a).aemeasurable measurable_temperedSet).2
  filter_upwards [hμ.2] with φ hφ
  obtain ⟨C, hC⟩ := hφ
  refine ⟨max C 0 * (4 * (K : ℝ) + 5) ^ 4, fun r => ?_⟩
  calc
    (∑ x ∈ siteBall r, shiftField a φ x ^ 2) =
        ∑ x ∈ translateSites (siteBall r) a, φ x ^ 2 := by rw [translateSites, Finset.sum_map]; rfl
    _ ≤ ∑ x ∈ siteBall (2 * (r + K)), φ x ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (translate_ball_subset a hK r) (fun x _ _ => sq_nonneg _)
    _ ≤ C * (siteBall (2 * (r + K))).card := hC _
    _ ≤ max C 0 * (siteBall (2 * (r + K))).card :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    _ ≤ (max C 0 * (4 * (K : ℝ) + 5) ^ 4) * (siteBall r).card := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ball_card_ratio K r) (le_max_right _ _)

private theorem shift_order {μ ν : Measure Field} (h : StochasticLE μ ν) (a : Site) :
    StochasticLE (μ.map (shiftField a)) (ν.map (shiftField a)) := by
  intro U F hF hm hb
  have hme : Measurable (fun φ => F (restrictTo U φ)) :=
    hF.measurable.comp (Measurable.of_eval fun x => measurable_pi_apply x.val)
  rw [integral_map (measurable_shift a).aemeasurable hme.aestronglyMeasurable,
    integral_map (measurable_shift a).aemeasurable hme.aestronglyMeasurable]
  let J (z : translateSites U a → ℝ) := F (fun x : U => z ⟨x.val + a, mem_translateSites.mpr x.property⟩)
  obtain ⟨C, hC⟩ := hb
  exact h _ J (hF.comp (continuous_pi fun x => continuous_apply _))
    (fun _ _ hxy => hm fun x => hxy _) ⟨C, fun _ => hC _⟩

private theorem shift_inverse (μ : Measure Field) (a : Site) :
    (μ.map (shiftField (-a))).map (shiftField a) = μ := by
  rw [Measure.map_map (measurable_shift a) (measurable_shift (-a)),
    show shiftField a ∘ shiftField (-a) = id by
      funext φ x
      simp only [Function.comp_apply, shiftField, add_neg_cancel_right, id_eq],
    Measure.map_id]

/-- Every largest tempered Gibbs law is translation invariant. -/
public theorem largest_invariant {g m : ℝ} {μ : Measure Field}
    (hμ : IsLargestTemperedGibbs g m μ) : IsTranslationInvariant μ := by
  intro a
  let : IsProbabilityMeasure μ := hμ.1.1.1
  apply stochastic_order_antisymm (hμ.2 _ (shift_tempered hμ.1 a))
  have h := shift_order (hμ.2 _ (shift_tempered hμ.1 (-a))) a
  rwa [shift_inverse] at h

/-- Every smallest tempered Gibbs law is translation invariant. -/
public theorem smallest_invariant {g m : ℝ} {μ : Measure Field}
    (hμ : IsSmallestTemperedGibbs g m μ) : IsTranslationInvariant μ := by
  intro a
  let : IsProbabilityMeasure μ := hμ.1.1.1
  apply stochastic_order_antisymm _ (hμ.2 _ (shift_tempered hμ.1 a))
  have h := shift_order (hμ.2 _ (shift_tempered hμ.1 (-a))) a
  rwa [shift_inverse] at h

/-- Spin flip maps largest laws to smallest laws. -/
public theorem largest_flip {g m : ℝ} {μ : Measure Field} (hμ : IsLargestTemperedGibbs g m μ) :
    IsSmallestTemperedGibbs g m (μ.map (fun φ => -φ)) := by
  refine ⟨flip_tempered hμ.1, fun ν hν => ?_⟩
  have h := flip_order (hμ.2 _ (flip_tempered hν))
  rwa [flip_twice] at h

/-- Spin flip maps smallest laws to largest laws. -/
public theorem smallest_flip {g m : ℝ} {μ : Measure Field} (hμ : IsSmallestTemperedGibbs g m μ) :
    IsLargestTemperedGibbs g m (μ.map (fun φ => -φ)) := by
  refine ⟨flip_tempered hμ.1, fun ν hν => ?_⟩
  have h := flip_order (hμ.2 _ (flip_tempered hν))
  rwa [flip_twice] at h

/-- Translation invariance makes every coordinate mean the origin mean. -/
public theorem invariant_coordinate_mean {μ : Measure Field} (hμ : IsTranslationInvariant μ)
    (x : Site) : (∫ φ, φ x ∂μ) = ∫ φ, φ 0 ∂μ := by
  have h := integral_map (measurable_shift x).aemeasurable
    (measurable_pi_apply (0 : Site)).aestronglyMeasurable (μ := μ)
  rw [hμ x] at h
  simpa only [shiftField, zero_add] using h.symm

end Phi44.Proofs.Extremal
