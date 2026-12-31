module

public import Phi44Eps.Statements.S10.Calculus
import Phi44Eps.Proofs.S10.Calculus.Gauss
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Weights
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Lemma 10.6 (i): the contact

Paper `paper/phi44eps.tex`, line 3571 (statement), 3556 and 3598–3602 (proof): `(𝒞μ)[q₁,…] = ∫ μ[q₁,…,k^c,k^c] dc`, and `‖𝒞μ‖ ≤ C‖μ‖`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

open KernelNorm

variable {m : ℕ}

/-- The first `m` points of a configuration of `m + 2` points. -/
private def firstPoints (z : Fin (m + 2) → Space) : Fin m → Space := fun i => z (Fin.castAdd 2 i)

/-- The density of the contact. -/
private def lastKernel (z : Fin (m + 2) → Space) : ℝ := spaceHeatKernel 1 (z (Fin.natAdd m 0) - z (Fin.natAdd m 1))

private theorem measurable_firstPoints : Measurable (firstPoints : (Fin (m + 2) → Space) → _) := by unfold firstPoints; fun_prop

private theorem continuous_lastKernel : Continuous (lastKernel : (Fin (m + 2) → Space) → ℝ) := continuous_heatKernel.comp (by fun_prop)

private theorem lastKernel_pos (z : Fin (m + 2) → Space) : 0 < lastKernel z := heatKernel_pos _

private theorem integral_configTrace (ν : Measure (Fin (m + 2) → Space)) [IsFiniteMeasure ν] {f : (Fin m → Space) → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    IsFiniteMeasure (configTrace (spaceHeatKernel 1) ν) ∧ Integrable f (configTrace (spaceHeatKernel 1) ν) ∧
      ∫ z, f z ∂configTrace (spaceHeatKernel 1) ν = ∫ z, lastKernel z * f (firstPoints z) ∂ν := by
  have hd : Measurable fun z : Fin (m + 2) → Space => ENNReal.ofReal (lastKernel z) := continuous_lastKernel.measurable.ennreal_ofReal
  have h1 : IsFiniteMeasure (ν.withDensity fun z => ENNReal.ofReal (lastKernel z)) := by
    refine isFiniteMeasure_withDensity ?_
    refine ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal (heatKernel_le_one _)).trans_lt ?_).ne
    simp [measure_lt_top]
  have h2 : configTrace (spaceHeatKernel 1) ν = (ν.withDensity fun z => ENNReal.ofReal (lastKernel z)).map firstPoints := rfl
  have h3 : IsFiniteMeasure (configTrace (spaceHeatKernel 1) ν) := by rw [h2]; infer_instance
  refine ⟨h3, Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall hB), ?_⟩
  rw [h2, integral_map measurable_firstPoints.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (lastKernel_pos z).le, smul_eq_mul]

/-- The tests `q₁,…,q_m,k^c,k^c`. -/
private def contactTests (q : Fin m → Space → ℝ) (c : Space) : Fin (m + 2) → Space → ℝ := Fin.append q fun _ => halfKernel c

private theorem prod_contactTests (q : Fin m → Space → ℝ) (c : Space) (x : Fin (m + 2) → Space) :
    ∏ i, contactTests q c i (x i) = (∏ i, q i (firstPoints x i)) * (halfKernel c (x (Fin.natAdd m 0)) * halfKernel c (x (Fin.natAdd m 1))) := by
  rw [Fin.prod_univ_add, Fin.prod_univ_two]
  simp only [contactTests, Fin.append_left, Fin.append_right, firstPoints]

/-- `(𝒞μ)[q₁,…,q_m] = ∫ μ[q₁,…,q_m,k^c,k^c] dc` (line 3556), as an inequality. -/
private theorem configForm_contact_le (μ : SignedMeasure (Fin (m + 2) → Space)) {q : Fin m → Space → ℝ} {j : Fin m} (hq : IsTuple q j 1) :
    ‖configForm (signedConfigTrace (spaceHeatKernel 1) μ) q‖ₑ ≤ ∫⁻ c, ‖configForm μ (contactTests q c)‖ₑ := by
  have := isFiniteMeasure_variation μ
  have hb := hq.abs_tupleInt_le
  obtain ⟨p1, p2, p3⟩ := integral_configTrace μ.toJordanDecomposition.posPart hq.continuous_tupleInt hb
  obtain ⟨n1, n2, n3⟩ := integral_configTrace μ.toJordanDecomposition.negPart hq.continuous_tupleInt hb
  have hi : Integrable (fun z => lastKernel z * tupleInt q (firstPoints z)) μ.variation := by
    refine Integrable.of_bound (continuous_lastKernel.mul (hq.continuous_tupleInt.comp (by unfold firstPoints; fun_prop))).aestronglyMeasurable (1 * (1 ^ m * ∫ a, |q j a|))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lastKernel_pos z)]
    exact mul_le_mul (heatKernel_le_one _) (hb _) (abs_nonneg _) zero_le_one
  have h1 : configForm (signedConfigTrace (spaceHeatKernel 1) μ) q = ∫ᵛ z, lastKernel z * tupleInt q (firstPoints z) ∂•μ := by
    rw [configForm_eq, signedConfigTrace, integral_signedDiff _ _ p2 n2, p3, n3, integral_jordan μ hi]
  have hc (z : Fin (m + 2) → Space) (a : Space) (f : ℝ) :
      ∫ c, f * (halfKernel c (a + z (Fin.natAdd m 0)) * halfKernel c (a + z (Fin.natAdd m 1))) = f * lastKernel z := by
    rw [integral_const_mul, integral_halfKernel_mul, add_sub_add_left_eq_sub, lastKernel]
  have hp (z : Fin (m + 2) → Space) (a c : Space) : ∏ i, contactTests q c i (a + z i) =
      (∏ i, q i (a + firstPoints z i)) * (halfKernel c (a + z (Fin.natAdd m 0)) * halfKernel c (a + z (Fin.natAdd m 1))) := prod_contactTests q c fun i => a + z i
  have hn (z : Fin (m + 2) → Space) (a : Space) : ∫ c, ‖∏ i, contactTests q c i (a + z i)‖ = |∏ i, q i (a + firstPoints z i)| * lastKernel z := by
    rw [← hc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    rw [hp, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (halfKernel_nonneg _ _) (halfKernel_nonneg _ _))]
  have h2 (z : Fin (m + 2) → Space) : lastKernel z * tupleInt q (firstPoints z) = ∫ a : Space, ∫ c : Space, ∏ i, contactTests q c i (a + z i) := by
    simp only [hp, hc, tupleInt]
    rw [integral_mul_const, mul_comm]
  rw [h1]
  simp only [h2]
  refine enorm_integral_triple_le μ volume volume (B := (1 ^ m * ∫ a, |q j a|) * 1) ?_ (fun z a => ?_) (fun z => ?_) fun z => ?_
  · simp only [hp]
    refine Continuous.stronglyMeasurable ((continuous_finsetProd _ fun i _ => (hq.continuous i).comp (by unfold firstPoints; fun_prop)).mul
      ((continuous_halfKernel.comp (f := fun p : (Fin (m + 2) → Space) × (Space × Space) => (p.2.1, p.2.2 + p.1 (Fin.natAdd m 0))) (by fun_prop)).mul
        (continuous_halfKernel.comp (f := fun p : (Fin (m + 2) → Space) × (Space × Space) => (p.2.1, p.2.2 + p.1 (Fin.natAdd m 1))) (by fun_prop))))
  · simp only [hp]
    exact (integrable_halfKernel_mul _ _).const_mul _
  · simp only [hn]
    exact (hq.integrable_point (firstPoints z)).abs.mul_const _
  · simp only [hn]
    rw [integral_mul_const]
    exact mul_le_mul (hq.integral_abs_le _) (heatKernel_le_one _) (heatKernel_pos _).le (mul_nonneg (by simp) (integral_nonneg fun _ => abs_nonneg _))

/-- **Lemma 10.6 (i)**, the contact (line 3571). -/
public theorem kernelCalculusContact : KernelCalculus.partContact.Stmt := by
  intro m hm
  obtain ⟨ψ, P, hψ⟩ := exists_locProfile
  obtain ⟨A, hA, hloc⟩ := exists_isLoc_halfKernel hψ
  obtain ⟨D, hD, hweight⟩ := exists_weight_near
  let j : Fin m := ⟨0, hm⟩
  let E : ℝ≥0∞ := ENNReal.ofReal (4 * 9 * P) ^ m * (ENNReal.ofReal A * ENNReal.ofReal A) * tailMass
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
    tailMass_ne_top
  have hC : E * (D * ballVol ^ m) ≠ ⊤ := ENNReal.mul_ne_top hE (ENNReal.mul_ne_top hD (ENNReal.pow_ne_top ballVol_ne_top))
  refine ⟨(E * (D * ballVol ^ m)).toReal, fun μ => ?_⟩
  rw [ofReal_toReal_mul hC]
  have := sigmaFinite_pinnedVolume (m + 2)
  have hS := measurable_testSup (by omega) μ
  have hnear : Measurable fun p : (Fin m → Space) × (Fin (m + 2) → Space) => near (firstPoints p.2) p.1 :=
    measurable_near.comp ((measurable_firstPoints.comp measurable_snd).prodMk measurable_fst)
  let K : (Fin m → Space) → ℝ≥0∞ := fun a => E * ∫⁻ b, near (firstPoints b) a * testSup μ b
  have hKinv (a : Fin m → Space) (x : Space) : K (fun i => a i + x) = K a := by
    simp only [K]
    congr 1
    rw [← lintegral_add_right_eq_self _ fun _ => x]
    refine lintegral_congr fun b => ?_
    exact congrArg₂ _ (near_add (firstPoints b) a x) (testSup_add μ b x)
  have hK : ∀ a, testSup (signedConfigTrace (spaceHeatKernel 1) μ) a ≤ K a := by
    refine testSup_le hKinv fun a q hq => ?_
    have ht := isTuple_unitTest hq j
    refine (configForm_contact_le μ ht).trans ?_
    let w : Space → Fin (m + 2) → Space → ℝ := fun c => Fin.append (fun i b => 4 * (9 * nearOne (a i) b) * P) fun _ b => A * decay (b - c)
    have hbound (c : Space) : ‖configForm μ (contactTests q c)‖ₑ ≤
        ∫⁻ b, ENNReal.ofReal (4 * 9 * P) ^ m * (ENNReal.ofReal A * ENNReal.ofReal A) * (tail (b (Fin.natAdd m 0) - c) * (near (firstPoints b) a * testSup μ b)) := by
      have hw : ∀ i, IsLoc ψ (w c i) (contactTests q c i) := by
        refine Fin.addCases (fun i => ?_) fun i => ?_
        · simp only [w, contactTests, Fin.append_left]
          exact isLoc_unitTest hψ (hq i)
        · simp only [w, contactTests, Fin.append_right]
          exact hloc c
      have hQ : IsTuple (contactTests q c) (Fin.castAdd 2 j) 1 := by
        have c1 : ∀ i, Continuous (contactTests q c i) := by
          refine Fin.addCases (fun i => ?_) fun i => ?_
          · simpa only [contactTests, Fin.append_left] using ht.continuous i
          · simpa only [contactTests, Fin.append_right] using (contDiff_halfKernel c).continuous
        have c2 : ∀ i z, |contactTests q c i z| ≤ 1 := by
          refine Fin.addCases (fun i => ?_) fun i => ?_
          · simpa only [contactTests, Fin.append_left] using ht.bound i
          · simp only [contactTests, Fin.append_right]
            exact fun z => (abs_of_nonneg (halfKernel_nonneg c z)).trans_le (halfKernel_le_one c z)
        exact ⟨c1, le_rfl, c2, by simpa only [contactTests, Fin.append_left] using ht.integrable⟩
      refine (localize μ hψ hQ hw).trans (lintegral_mono fun b => ?_)
      have h1 : ∏ i, ENNReal.ofReal (w c i (b i)) = ENNReal.ofReal (4 * 9 * P) ^ m * near (firstPoints b) a *
          ((ENNReal.ofReal A * ENNReal.ofReal (decay (b (Fin.natAdd m 0) - c))) * (ENNReal.ofReal A * ENNReal.ofReal (decay (b (Fin.natAdd m 1) - c)))) := by
        rw [Fin.prod_univ_add, Fin.prod_univ_two, ← prod_nearOne]
        simp only [w, Fin.append_left, Fin.append_right, ENNReal.ofReal_mul hA, firstPoints]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1
        ring
      dsimp only
      rw [h1]
      calc _ ≤ ENNReal.ofReal (4 * 9 * P) ^ m * near (firstPoints b) a *
            ((ENNReal.ofReal A * tail (b (Fin.natAdd m 0) - c)) * (ENNReal.ofReal A * 1)) * testSup μ b := by
            gcongr
            · exact decay_le_tail _
            · exact decay_le_one _
        _ = _ := by ring
    have ht1 : Measurable fun p : Space × (Fin (m + 2) → Space) => tail (p.2 (Fin.natAdd m 0) - p.1) := measurable_tail.comp (by fun_prop)
    have hns : Measurable fun b => near (firstPoints b) a * testSup μ b := (hnear.comp (measurable_prodMk_left (x := a))).mul hS
    refine (lintegral_mono hbound).trans ?_
    rw [lintegral_lintegral_swap (((ht1.mul (hns.comp measurable_snd)).const_mul _).aemeasurable)]
    simp only [K, E]
    rw [← lintegral_const_mul _ hns]
    refine lintegral_mono fun b => ?_
    dsimp only
    have ht2 : Measurable fun c => tail (b (Fin.natAdd m 0) - c) := ht1.comp (measurable_prodMk_right (y := b))
    rw [lintegral_const_mul _ (ht2.mul_const _), lintegral_mul_const _ ht2, lintegral_tail_sub_left, mul_assoc _ tailMass]
  have hH : Measurable fun p : (Fin m → Space) × (Fin (m + 2) → Space) => weight p.1 * (near (firstPoints p.2) p.1 * testSup μ p.2) :=
    (measurable_weight.comp measurable_fst).mul (hnear.mul (hS.comp measurable_snd))
  have hws : Measurable fun b => weight b * testSup μ b := measurable_weight.mul hS
  have hW (b : Fin (m + 2) → Space) : weight (firstPoints b) ≤ weight b := by
    rw [weight_eq, weight_eq]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith only [configDiam_nonneg (firstPoints b)]) ?_ _)
    linarith only [configDiam_le (a := firstPoints b) (configDiam_nonneg b) fun i k => dist_le_configDiam b _ _]
  calc configNorm (signedConfigTrace (spaceHeatKernel 1) μ)
      ≤ ∫⁻ a, E * (∫⁻ b, weight a * (near (firstPoints b) a * testSup μ b)) ∂pinnedVolume m := by
        rw [configNorm_eq]
        refine lintegral_mono fun a => (mul_le_mul_right (hK a) _).trans_eq ?_
        have hns : Measurable fun b => near (firstPoints b) a * testSup μ b := (hnear.comp (measurable_prodMk_left (x := a))).mul hS
        dsimp only [K]
        rw [lintegral_const_mul _ hns]
        ring
    _ = E * ∫⁻ b, (∫⁻ a, weight a * (near (firstPoints b) a * testSup μ b)) ∂pinnedVolume (m + 2) := by
        rw [lintegral_const_mul _ hH.lintegral_prod_right']
        congr 1
        exact transport hm (by omega) (H := fun a b => weight a * (near (firstPoints b) a * testSup μ b)) hH fun a b c => by
          rw [weight_add, testSup_add]
          exact congrArg (fun t => weight a * (t * testSup μ b)) (near_add (firstPoints b) a c)
    _ ≤ E * ∫⁻ b, D * ballVol ^ m * (weight b * testSup μ b) ∂pinnedVolume (m + 2) := by
        gcongr with b
        have hn : Measurable fun a => weight a * near (firstPoints b) a := measurable_weight.mul (measurable_near_left _)
        simp only [← mul_assoc (weight _) (near _ _)]
        rw [lintegral_mul_const _ hn]
        calc _ ≤ D * weight (firstPoints b) * ballVol ^ m * testSup μ b :=
              mul_le_mul_left (lintegral_weight_near_le _ fun a h => hweight m _ a h) _
          _ ≤ D * weight b * ballVol ^ m * testSup μ b := by gcongr; exact hW b
          _ = _ := by ring
    _ = E * (D * ballVol ^ m) * configNorm μ := by rw [lintegral_const_mul _ hws, ← configNorm_eq]; exact (mul_assoc E _ _).symm

end Phi44Eps.Proofs
