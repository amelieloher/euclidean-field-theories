module

public import Phi44Eps.Proofs.S1112.Bounds.Pinned
public import Phi44Eps.Proofs.S1112.Bounds.Mixing
import Phi44Eps.Proofs.S1112.Bounds.KernelMeasurable
import Phi44Eps.Proofs.S1112.Bounds.Dilation
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The finite-interval Duhamel estimate in total variation

Paper lines 4473–4480. Integrate the displaced positive and negative parts
on a finite interval, identify the resulting signed measure by its
zero-sum frequency transforms, and apply the bound on the variation.
-/

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.Bounds

private theorem signedDiff_smul_real {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {c : ℝ} (hc : 0 ≤ c) : signedDiff (ENNReal.ofReal c • P) (ENNReal.ofReal c • Q) = c • signedDiff P Q := by
  simpa only [Measure.map_id, VectorMeasure.map_id] using signedDiff_scale P Q id measurable_id hc

private theorem displaceMeasure_smul {m : ℕ} [NeZero m] (N : Measure Space) [IsFiniteMeasure N] (P : Measure (Fin m → Space)) [IsFiniteMeasure P] (c : ℝ≥0∞) :
    displaceMeasure N (c • P) = c • displaceMeasure N P := by
  unfold displaceMeasure
  rw [Measure.prod_smul_right, Measure.map_smul _ (by unfold pinConfig; fun_prop)]

private theorem displaceMeasure_mass {m : ℕ} [NeZero m] (N : Measure Space) [IsFiniteMeasure N] (P : Measure (Fin m → Space)) [IsFiniteMeasure P] :
    displaceMeasure N P univ = N univ ^ m * P univ := by
  rw [displaceMeasure, Measure.map_apply (by unfold pinConfig; fun_prop) MeasurableSet.univ, preimage_univ,
    ← univ_prod_univ, Measure.prod_prod, Measure.pi_univ, Fin.prod_const]

private theorem signed_add_fourier {m : ℕ} (μ ν : SignedMeasure (Fin m → Space)) (q : Fin m → Space) :
    signedConfigFourier (μ + ν) q = signedConfigFourier μ q + signedConfigFourier ν q := by
  have hi (ρ : SignedMeasure (Fin m → Space)) : Integrable (fun z => Real.cos (∑ i, ⟪q i, z i⟫)) ρ.variation := by
    have := KernelNorm.isFiniteMeasure_variation ρ
    exact .of_bound ((Real.continuous_cos.comp (continuous_config_phase q)).aestronglyMeasurable) 1 (.of_forall fun _ => Real.abs_cos_le_one _)
  exact VectorMeasure.integral_add_vectorMeasure (hi _) (hi _)

/-- The measure estimate for the Duhamel integral on `(s,r)`, including the
initial measure propagated to `r`. -/
public theorem duhamel_variation {s r a p : ℝ} (hs : 0 < s) (hsr : s < r) (ha : 0 ≤ a) (hp : 1 ≤ p)
    (N : ℝ → Measure Space) (R S : ℝ → SignedMeasure (Fin 4 → Space))
    (hNmass : ∀ t ∈ Ioo (0 : ℝ) r, N t univ = ENNReal.ofReal ((r / t) ^ a))
    (hNmeas : Measurable (fun t : Ioo (0 : ℝ) r => N t))
    (hSscale : ∀ t > 0, S t = t ^ p • (S 1).map (fun z i => t • z i))
    (hReven : (R r).map (fun z => -z) = R r) (hRpin : ∀ᵐ z ∂(R r).variation, z 0 = 0)
    (hF : ∀ q : Fin 4 → Space, ∑ i, q i = 0 → signedConfigFourier (R r) q = signedConfigFourier (displaceAll (N s) (R s)) q +
      ∫ t in Ioo s r, signedConfigFourier (displaceAll (N t) (S t)) q / t)
    (B : ℝ → ℝ) (hBint : IntegrableOn B (Ioo s r)) (hB0 : ∀ t ∈ Ioo s r, 0 ≤ B t)
    (hB : ∀ t ∈ Ioo s r, (t⁻¹ • displaceAll (N t) (S t)).variation univ ≤ ENNReal.ofReal (B t)) :
    (R r).variation univ ≤ (displaceAll (N s) (R s)).variation univ + ENNReal.ofReal (2 * ∫ t in Ioo s r, B t) := by
  let P := (S 1).toJordanDecomposition.posPart
  let Q := (S 1).toJordanDecomposition.negPart
  let I := Ioo s r
  let κ : Measure I := (volume : Measure ℝ).comap Subtype.val
  have hκ : IsFiniteMeasure κ := by
    refine ⟨?_⟩
    have he := map_comap_subtype_coe (μ := (volume : Measure ℝ)) (s := I) measurableSet_Ioo
    change κ.map Subtype.val = volume.restrict I at he
    have hh : κ univ = (κ.map Subtype.val) univ := by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ]
    rw [hh, he, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have ht0 (t : I) : 0 < (t : ℝ) := hs.trans t.property.1
  have hNfinite (t : I) : IsFiniteMeasure (N t) := ⟨by rw [hNmass t ⟨ht0 t, t.property.2⟩]; exact ENNReal.ofReal_lt_top⟩
  let U : I → Ioo (0 : ℝ) r := fun t => ⟨t, ht0 t, t.property.2⟩
  have hU : Measurable U := measurable_subtype_coe.subtype_mk
  have hN : Measurable (fun t : I => N t) := hNmeas.comp hU
  let dil (t : I) : (Fin 4 → Space) → (Fin 4 → Space) := fun z i => (t : ℝ) • z i
  let K (M : Measure (Fin 4 → Space)) : I → Measure (Fin 4 → Space) := fun t =>
    ENNReal.ofReal ((t : ℝ) ^ (p - 1)) • displaceMeasure (N t) (M.map (dil t))
  have hK (M : Measure (Fin 4 → Space)) [IsFiniteMeasure M] : Measurable (K M) := by
    have hdil : Measurable (fun w : I × (Fin 4 → Space) => dil w.1 w.2) := by dsimp [dil]; fun_prop
    have hd := measurable_map_family M hdil
    have hfin (t : I) : IsFiniteMeasure (M.map (dil t)) := inferInstance
    exact measurable_smul_family (by fun_prop) (measurable_displaceMeasure hN hd)
  let kp : Kernel I (Fin 4 → Space) := ⟨K P, hK P⟩
  let kn : Kernel I (Fin 4 → Space) := ⟨K Q, hK Q⟩
  have hKbound (M : Measure (Fin 4 → Space)) [IsFiniteMeasure M] (t : I) : K M t univ ≤ ENNReal.ofReal (r ^ (p - 1)) * ENNReal.ofReal ((r / s) ^ a) ^ 4 * M univ := by
    have hfin : IsFiniteMeasure (M.map (dil t)) := inferInstance
    have hdil : Measurable (dil t) := by dsimp [dil]; fun_prop
    dsimp [K]
    rw [displaceMeasure_mass, Measure.map_apply hdil MeasurableSet.univ, preimage_univ,
      hNmass t ⟨ht0 t, t.property.2⟩, mul_assoc]
    apply mul_le_mul' _ (mul_le_mul' _ le_rfl)
    · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (ht0 t).le t.property.2.le (sub_nonneg.mpr hp))
    · exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (div_nonneg (hs.trans hsr).le (ht0 t).le)
          (div_le_div_of_nonneg_left (hs.trans hsr).le hs t.property.1.le) ha)) 4
  have hkp : IsFiniteKernel kp := ⟨⟨_, ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (measure_lt_top P _), hKbound P⟩⟩
  have hkn : IsFiniteKernel kn := ⟨⟨_, ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (measure_lt_top Q _), hKbound Q⟩⟩
  have hS1 : S 1 = signedDiff P Q := by
    rw [signedDiff, dite_eq_left ⟨inferInstance, inferInstance⟩]
    exact (S 1).toSignedMeasure_toJordanDecomposition.symm
  have hrel (t : I) : signedDiff (kp t) (kn t) = (t : ℝ)⁻¹ • displaceAll (N t) (S t) := by
    have hdil : Measurable (dil t) := by dsimp [dil]; fun_prop
    have hscale : S t = signedDiff (ENNReal.ofReal ((t : ℝ) ^ p) • P.map (dil t)) (ENNReal.ofReal ((t : ℝ) ^ p) • Q.map (dil t)) := by
      rw [hSscale t (ht0 t), hS1, signedDiff_scale P Q (dil t) hdil (Real.rpow_nonneg (ht0 t).le _)]
    have hfP : IsFiniteMeasure (ENNReal.ofReal ((t : ℝ) ^ p) • P.map (dil t)) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hfQ : IsFiniteMeasure (ENNReal.ofReal ((t : ℝ) ^ p) • Q.map (dil t)) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have := displaceMeasure_finite (N t) (P.map (dil t))
    have := displaceMeasure_finite (N t) (Q.map (dil t))
    change signedDiff (K P t) (K Q t) = _
    dsimp [K]
    rw [hscale, displaceAll_eq, displaceMeasure_smul, displaceMeasure_smul, signedDiff_smul_real _ _ (Real.rpow_nonneg (ht0 t).le _),
      signedDiff_smul_real _ _ (Real.rpow_nonneg (ht0 t).le _), smul_smul, Real.rpow_sub_one (ht0 t).ne', div_eq_mul_inv, mul_comm]
  let D := signedDiff (kp ∘ₘ κ) (kn ∘ₘ κ)
  have hD (q : Fin 4 → Space) : signedConfigFourier D q = ∫ t in Ioo s r, signedConfigFourier (displaceAll (N t) (S t)) q / t := by
    have hc : Continuous (fun z : Fin 4 → Space => Real.cos (∑ i, ⟪q i, z i⟫)) := Real.continuous_cos.comp (continuous_config_phase q)
    have hh := (signed_mix_integral κ kp kn hc.measurable 1 (fun _ => Real.abs_cos_le_one _)).2
    change signedConfigFourier D q = ∫ t, signedConfigFourier (signedDiff (kp t) (kn t)) q ∂κ at hh
    rw [hh]
    simp_rw [hrel]
    have he (t : I) : signedConfigFourier ((t : ℝ)⁻¹ • displaceAll (N t) (S t)) q = signedConfigFourier (displaceAll (N t) (S t)) q / (t : ℝ) := by
      rw [signedConfigFourier, VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul, div_eq_mul_inv]
      exact mul_comm _ _
    simp_rw [he]
    exact integral_subtype_comap (μ := (volume : Measure ℝ)) (s := I) measurableSet_Ioo (fun t => signedConfigFourier (displaceAll (N t) (S t)) q / t)
  have hDvar : D.variation univ ≤ ENNReal.ofReal (2 * ∫ t in Ioo s r, B t) := by
    have hBi : Integrable (fun t : I => B t) κ := (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp hBint
    have hBm : ∀ᵐ t : I ∂κ, (signedDiff (kp t) (kn t)).variation univ ≤ ENNReal.ofReal (B t) := .of_forall fun t => by rw [hrel]; exact hB t t.property
    have hB0' : ∀ᵐ t : I ∂κ, 0 ≤ B t := .of_forall fun t => hB0 t t.property
    have hh := signed_mix_variation κ kp kn hBi hBm hB0'
    rw [integral_subtype_comap measurableSet_Ioo] at hh
    exact hh
  let M := displaceAll (N s) (R s) + D
  have hEq : R r = pinEven M := by
    refine config_fourier_unique _ _ hReven (pinEven_even M) hRpin (pinEven_pinned M) (fun q hq => ?_)
    rw [pinEven_fourier M q hq, show M = displaceAll (N s) (R s) + D from rfl, signed_add_fourier, hD]
    exact hF q hq
  rw [hEq]
  exact (pinEven_variation M).trans ((VectorMeasure.variation_add_le univ).trans (by rw [Measure.add_apply]; exact add_le_add le_rfl hDvar))

end Phi44Eps.Proofs.Bounds
