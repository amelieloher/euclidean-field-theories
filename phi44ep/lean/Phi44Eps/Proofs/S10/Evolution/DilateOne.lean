module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Phi44Eps.Proofs.S10.Evolution.Kernel
public import Phi44Eps.Proofs.S10.Evolution.Jets
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Weights
import Phi44Eps.Proofs.S10.Evolution.Close
import Phi44Eps.Proofs.S10.Evolution.CloseOne
import Phi44Eps.Proofs.S10.Evolution.Local
import Phi44Eps.Proofs.S10.Evolution.Scaling
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The contraction by a dilation, for `s = 0` and `s = 1` (paper, e.fix.dilation, lines 3626–3638)

For `s = 1` the first test is localised at a point `c`, and the constant `∏_{i ≠ j} q_i(u c)` is subtracted from the product of the others. The difference is expanded in the products in which the tests with
`i ∈ S` are replaced by `q_i(u ·) - q_i(u c)`, for the nonempty sets `S`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ} {ψ : Space → ℝ} {P u : ℝ} {a : Fin m → Space} {q : Fin m → Space → ℝ}

public theorem isTuple_scaled (hq : ∀ i, IsUnitTest (a i) (q i)) (hu : 0 < u) (j : Fin m) : IsTuple (fun i y => q i (u • y)) j 1 where
  continuous i := (hq i).contDiff.continuous.comp (continuous_const_smul u)
  one_le := le_rfl
  bound i _ := unitTest_abs_le (hq i) _
  integrable := ((hq j).contDiff.continuous.integrable_of_hasCompactSupport (unitTest_compact (hq j))).comp_smul hu.ne'

public theorem hasJet_profile (hψ : IsLocProfile ψ P) {b z : Space} (c : Space) (hz : ‖z - b‖ ≤ 1) : HasJet (P * flag (‖b - c‖ ≤ 2)) (fun y => ψ (y - c)) z := by
  by_cases h : ‖b - c‖ ≤ 2
  · rw [flag_pos h, mul_one]
    exact (hψ.jet (z - c)).comp_sub
  · rw [flag_neg h, mul_zero]
    have h1 : 1 < ‖z - c‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub b z c
      rw [norm_sub_rev b z] at this
      linarith only [this, hz, lt_of_not_ge h]
    refine HasJet.of_eventually_zero ?_
    have : ∀ᶠ y in nhds z, 1 < ‖y - c‖ := (show Continuous fun y : Space => ‖y - c‖ by fun_prop).continuousAt.eventually (eventually_gt_nhds h1)
    filter_upwards [this] with y hy using hψ.eq_zero _ hy

/-- Integration over the point `c` of the localisation. -/
public theorem lintegral_centre (j : Fin m) {G : (Fin m → Space) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ c : Space, (∫⁻ b : Fin m → Space, ENNReal.ofReal (flag (‖b j - c‖ ≤ 2)) * G b) = ballVol * ∫⁻ b, G b := by
  have h1 (y c : Space) : flag (‖y - c‖ ≤ 2) = nearOne 0 (y + -c) := by
    unfold nearOne
    by_cases h : ‖y - c‖ ≤ 2
    · rw [flag_pos h, ite_eq_left (by simpa [sub_eq_add_neg] using h)]
    · rw [flag_neg h, ite_eq_right (by simpa [sub_eq_add_neg] using h)]
  have hm : Measurable fun p : Space × (Fin m → Space) => ENNReal.ofReal (nearOne 0 (p.2 j + -p.1)) * G p.2 :=
    ((measurable_nearOne 0).comp (by fun_prop)).ennreal_ofReal.mul (hG.comp measurable_snd)
  simp only [h1]
  rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_const_mul _ hG]
  refine lintegral_congr fun b => ?_
  have h2 : Measurable fun c : Space => ENNReal.ofReal (nearOne 0 (b j + -c)) := ((measurable_nearOne 0).comp (by fun_prop)).ennreal_ofReal
  rw [lintegral_mul_const _ h2, lintegral_neg_eq_self fun c : Space => ENNReal.ofReal (nearOne 0 (b j + c)), lintegral_nearOne]

/-- The case `s = 0` (line 3628). -/
public theorem dilate_zero (hm : 1 ≤ m) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (μ : SignedMeasure (Fin m → Space)) (u : ℝ), 0 < u → u ≤ 1 →
    configNorm (μ.map fun z i => u • z i) ≤ D * configNorm μ := by
  obtain ⟨ψ, P, hψ⟩ := exists_locProfile
  let j : Fin m := ⟨0, hm⟩
  refine ⟨ENNReal.ofReal ((36 * P) ^ m * cap) * closeVol ^ m, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top closeVol_ne_top), fun μ u hu hu1 => ?_⟩
  rw [mul_assoc]
  refine configNorm_dilate_le hm j μ _ hu ENNReal.ofReal_ne_top fun a q hq => ?_
  rw [configForm_dilate hm μ hu hq, enorm_mul, Real.enorm_of_nonneg (pow_nonneg hu.le 3)]
  refine mul_le_mul_right ?_ _
  have hw (i : Fin m) : IsLoc ψ (fun b => 4 * (9 * flag (‖u • b - a i‖ ≤ 2)) * P) fun y => q i (u • y) :=
    isLoc_of_hasJet hψ (contDiff_scaled (hq i).contDiff u) fun _ _ hz => hasJet_scaled (hq i) hu.le hu1 hz
  refine (localize μ hψ (isTuple_scaled hq hu j) hw).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun b => ?_
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_left (prod_zero_le hu.le hu1 hψ.pos j b a) _

/-! ### The case `s = 1` -/

/-- The test at `j` localised at `c`, differences for `i ∈ S`, and the values at `c` for the other `i`. -/
private def diffTests (ψ : Space → ℝ) (j : Fin m) (c : Space) (q : Fin m → Space → ℝ) (S : Finset (Fin m)) : Fin m → Space → ℝ := fun i y =>
  if i = j then q i y * ψ (y - c) else if i ∈ S then q i y - q i c else q i c

private theorem diffTests_first (j : Fin m) (c : Space) (S : Finset (Fin m)) (y : Space) : diffTests ψ j c q S j y = q j y * ψ (y - c) := by
  unfold diffTests
  exact ite_eq_left rfl

private theorem diffTests_mem {i j : Fin m} (c : Space) {S : Finset (Fin m)} (hij : i ≠ j) (hi : i ∈ S) (y : Space) : diffTests ψ j c q S i y = q i y - q i c := by
  unfold diffTests
  exact (ite_eq_right hij).trans (ite_eq_left hi)

private theorem diffTests_notMem {i j : Fin m} (c : Space) {S : Finset (Fin m)} (hij : i ≠ j) (hi : i ∉ S) (y : Space) : diffTests ψ j c q S i y = q i c := by
  unfold diffTests
  exact (ite_eq_right hij).trans (ite_eq_right hi)

private theorem prod_expand (j : Fin m) (c : Space) (x : Fin m → Space) :
    ∏ i, pointTests ψ j c q i (x i) = ∑ S ∈ (Finset.univ.erase j).powerset, ∏ i, diffTests ψ j c q S i (x i) := by
  have h1 : ∏ i, pointTests ψ j c q i (x i) = q j (x j) * ψ (x j - c) * ∏ i ∈ Finset.univ.erase j, ((q i (x i) - q i c) + q i c) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · unfold pointTests
      exact ite_eq_left rfl
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [sub_add_cancel]
      unfold pointTests
      exact ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [h1, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finset.mem_powerset.1 hS
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), diffTests_first, ← Finset.prod_sdiff hS', mul_comm (∏ i ∈ S, _)]
  congr 2
  · refine Finset.prod_congr rfl fun i hi => ?_
    exact (diffTests_notMem c (Finset.ne_of_mem_erase (Finset.mem_sdiff.1 hi).1) (Finset.mem_sdiff.1 hi).2 _).symm
  · refine Finset.prod_congr rfl fun i hi => ?_
    exact (diffTests_mem c (Finset.ne_of_mem_erase (hS' hi)) hi _).symm

private theorem isTuple_diffTests (hψ : IsLocProfile ψ P) {j : Fin m} (hq : IsTuple q j 1) (c : Space) (S : Finset (Fin m)) : IsTuple (diffTests ψ j c q S) j (2 + P) := by
  have hP := hψ.pos
  have hc : Continuous fun y => ψ (y - c) := hψ.contDiff.continuous.comp (by fun_prop)
  refine ⟨fun i => ?_, by linarith only [hP], fun i z => ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp only [funext (diffTests_first (ψ := ψ) (q := q) i c S)]
      exact (hq.continuous i).mul hc
    · by_cases hi : i ∈ S
      · simp only [funext (diffTests_mem (ψ := ψ) (q := q) c hij hi)]
        exact (hq.continuous i).sub continuous_const
      · simp only [funext (diffTests_notMem (ψ := ψ) (q := q) c hij hi)]
        exact continuous_const
  · by_cases hij : i = j
    · subst hij
      rw [diffTests_first, abs_mul]
      have := mul_le_mul (hq.bound i z) (hψ.jet (z - c)).abs_le (abs_nonneg _) zero_le_one
      linarith only [this]
    · by_cases hi : i ∈ S
      · rw [diffTests_mem c hij hi]
        linarith only [abs_sub (q i z) (q i c), hq.bound i z, hq.bound i c, hP]
      · rw [diffTests_notMem c hij hi]
        linarith only [hq.bound i c, hP]
  · simp only [funext (diffTests_first (ψ := ψ) (q := q) j c S)]
    refine hq.integrable.mul_bdd (c := P) hc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    exact (hψ.jet (y - c)).abs_le

/-- For total mass zero the constant may be subtracted (line 3630). -/
private theorem form_expand (μ : SignedMeasure (Fin m → Space)) (hμ : μ Set.univ = 0) (hψ : IsLocProfile ψ P) {j : Fin m} (hq : IsTuple q j 1) (c : Space) :
    configForm μ (pointTests ψ j c q) = ∑ S ∈ (Finset.univ.erase j).powerset.erase ∅, configForm μ (diffTests ψ j c q S) := by
  have := isFiniteMeasure_variation μ
  have h1 (z : Fin m → Space) : tupleInt (pointTests ψ j c q) z = ∑ S ∈ (Finset.univ.erase j).powerset, tupleInt (diffTests ψ j c q S) z := by
    unfold tupleInt
    rw [← integral_finsetSum _ fun S _ => (isTuple_diffTests hψ hq c S).integrable_point z]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => prod_expand j c fun i => a + z i)
  have h2 : configForm μ (diffTests ψ j c q ∅) = 0 := by
    have h (z : Fin m → Space) : tupleInt (diffTests ψ j c q ∅) z = ∫ a, q j a * ψ (a - c) * ∏ i ∈ Finset.univ.erase j, q i c := by
      rw [← integral_add_right_eq_self _ (z j)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      dsimp only
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), diffTests_first]
      congr 1
      exact Finset.prod_congr rfl fun i hi => diffTests_notMem c (Finset.ne_of_mem_erase hi) (Finset.notMem_empty i) _
    simp only [configForm_eq, h]
    rw [VectorMeasure.integral_const, hμ]
    simp
  have h3 : configForm μ (pointTests ψ j c q) = ∑ S ∈ (Finset.univ.erase j).powerset, configForm μ (diffTests ψ j c q S) := by
    simp only [configForm_eq, h1]
    refine VectorMeasure.integral_finsetSum _ fun S _ => ?_
    simpa [VectorMeasure.Integrable] using (isTuple_diffTests hψ hq c S).integrable_tupleInt μ.variation
  rw [h3, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _), h2, zero_add]

private theorem isLoc_diffTests (hψ : IsLocProfile ψ P) (hq : ∀ i, IsUnitTest (a i) (q i)) (hu : 0 ≤ u) (hu1 : u ≤ 1) (j : Fin m) (c : Space) (S : Finset (Fin m)) (i : Fin m) :
    IsLoc ψ (fun b => 4 * smallJet u P j S a c i b * P) (diffTests ψ j c (fun i y => q i (u • y)) S i) := by
  have hs := contDiff_scaled (hq i).contDiff u
  have hc : ContDiff ℝ 2 fun y => ψ (y - c) := hψ.contDiff.comp (contDiff_id.sub contDiff_const)
  unfold diffTests smallJet
  by_cases hij : i = j
  · simp only [hij, ite_true]
    rw [hij] at hs
    exact isLoc_of_hasJet hψ (hs.mul hc) fun b z hz => (hasJet_scaled (hq j) hu hu1 hz).mul hs hc (hasJet_profile hψ c hz)
  · by_cases hi : i ∈ S
    · simp only [hij, hi, ite_true, ite_false]
      exact isLoc_of_hasJet hψ (hs.sub contDiff_const) fun b z hz => hasJet_scaled_sub (hq i) hu hu1 c hz
    · simp only [hij, hi, ite_false]
      exact isLoc_of_hasJet hψ contDiff_const fun b z _ => hasJet_value (hq i) c z

/-- The case `s = 1` (lines 3630–3638). -/
public theorem dilate_one (hm : 1 ≤ m) : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (μ : SignedMeasure (Fin m → Space)) (u : ℝ), 0 < u → u ≤ 1 → μ Set.univ = 0 →
    configNorm (μ.map fun z i => u • z i) ≤ D * ENNReal.ofReal u * configNorm μ := by
  obtain ⟨ψ, P, hψ⟩ := exists_locProfile
  have hP := hψ.pos
  have hcap := cap_pos
  let j : Fin m := ⟨0, hm⟩
  let A : ℝ := (4 * P * (36 * (1 + P))) ^ m * (3 * cap)
  have hA : 0 ≤ A := by positivity
  let N : ℝ≥0∞ := ((Finset.univ.erase j).powerset.erase ∅).card
  refine ⟨N * ballVol * ENNReal.ofReal A * closeVol ^ m, ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ballVol_ne_top)
    ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top closeVol_ne_top), fun μ u hu hu1 hμ => ?_⟩
  have hS := measurable_testSup hm μ
  have hB : N * ballVol * ENNReal.ofReal (A * u) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ballVol_ne_top) ENNReal.ofReal_ne_top
  refine (configNorm_dilate_le hm j μ _ hu hB fun a q hq => ?_).trans_eq ?_
  · rw [configForm_dilate hm μ hu hq, enorm_mul, Real.enorm_of_nonneg (pow_nonneg hu.le 3)]
    refine mul_le_mul_right ?_ _
    have hQ := isTuple_scaled hq hu j
    let G : (Fin m → Space) → ℝ≥0∞ := fun b => ENNReal.ofReal (A * u) * dilationKernel u j b a * testSup μ b
    have hG : Measurable G := ((measurable_dilationKernel u j a).const_mul _).mul hS
    have h1 (c : Space) : ‖configForm μ (pointTests ψ j c fun i y => q i (u • y))‖ₑ ≤ N * ∫⁻ b : Fin m → Space, ENNReal.ofReal (flag (‖b j - c‖ ≤ 2)) * G b := by
      rw [form_expand μ hμ hψ hQ c]
      refine (enorm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun S hS' => ?_).trans_eq (nsmul_eq_mul _ _))
      have hS1 := Finset.mem_erase.1 hS'
      refine (localize μ hψ (isTuple_diffTests hψ hQ c S) (isLoc_diffTests hψ hq hu.le hu1 j c S)).trans (lintegral_mono fun b => ?_)
      have h2 := prod_one_le hu hu1 hP j (Finset.nonempty_iff_ne_empty.2 hS1.1) (fun h => Finset.notMem_erase j _ (Finset.mem_powerset.1 hS1.2 h)) b a c
      dsimp only [G]
      rw [← mul_assoc]
      exact mul_le_mul_left h2 _
    refine (localize_point μ hψ hQ).trans ((lintegral_mono h1).trans_eq ?_)
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_centre j hG]
    have h3 : ∫⁻ b, G b = ENNReal.ofReal (A * u) * ∫⁻ b, dilationKernel u j b a * testSup μ b := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun b => mul_assoc _ _ _
    rw [h3, mul_assoc N, mul_assoc N, mul_assoc ballVol]
  · rw [ENNReal.ofReal_mul hA]
    ring

end Phi44Eps.Proofs.KernelEvolution
