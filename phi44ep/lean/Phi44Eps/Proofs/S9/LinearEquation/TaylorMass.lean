module

public import Phi44Eps.Proofs.S9.LinearEquation.Taylor
public import Phi44Eps.Proofs.S9.LinearEquation.Contract
import Phi44Eps.Proofs.S10.Calculus.Transport

/-!
# The integral of the remainder in Taylor's formula

Paper `paper/phi44eps.tex`, line 3306: "As `1 + 40(ℓ+1) ≤ 201 < 400`, its integral over the centres `a` is at most `C_w ‖T_{ℓ+1,R}‖`." So in the region of small amplitudes and small diameters the values of `T_{ℓ,R}` are bounded by a function
of the centres whose integral is at most `C_w (‖T_{ℓ,R}‖₀ + ‖T_{ℓ+1,R}‖)` (`exists_near_bound`).
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm

variable {l : ℕ}

private theorem measurable_kernel {G : (Fin (l + 1) → Space) → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun q : (Fin l → Space) × (Fin (l + 1) → Space) => near (fun i : Fin l => q.2 i.castSucc) q.1 * (ENNReal.ofReal ((1 + ‖q.2 (Fin.last l) - q.2 0‖) ^ (1 + 40 * (l + 1))) * G q.2) := by
  have h1 : Measurable fun q : (Fin l → Space) × (Fin (l + 1) → Space) => near (fun i : Fin l => q.2 i.castSucc) q.1 :=
    Measurable.comp (g := fun p : (Fin l → Space) × (Fin l → Space) => near p.1 p.2) (f := fun q : (Fin l → Space) × (Fin (l + 1) → Space) => (fun i : Fin l => q.2 i.castSucc, q.1)) measurable_near (by fun_prop)
  exact h1.mul (Measurable.mul (by fun_prop) (hG.comp measurable_snd))

private theorem measurable_taylorInt {G : (Fin (l + 1) → Space) → ℝ≥0∞} (hG : Measurable G) : Measurable (taylorInt G : (Fin l → Space) → ℝ≥0∞) := (measurable_kernel hG).lintegral_prod_right'

private theorem taylorInt_shift {G : (Fin (l + 1) → Space) → ℝ≥0∞} (hi : Invariant G) : Invariant (taylorInt G : (Fin l → Space) → ℝ≥0∞) := by
  intro p x
  rw [taylorInt, ← lintegral_add_right_eq_self _ fun _ => x]
  refine lintegral_congr fun b => ?_
  simp only [Pi.add_apply]
  rw [near_add, add_sub_add_right_eq_sub, show (b + fun _ => x) = fun i => b i + x from rfl, hi]

private theorem lintegral_taylorInt_le (hl : 1 ≤ l) (hl9 : l + 1 ≤ 9) {G : (Fin (l + 1) → Space) → ℝ≥0∞} (hG : Measurable G) (hi : Invariant G) : ∫⁻ p, taylorInt G p ∂pinnedVolume l ≤ ballVol ^ l * mass G := by
  have h := transport (m := l) (n := l + 1) (H := fun p b => near (fun i : Fin l => b i.castSucc) p * (ENNReal.ofReal ((1 + ‖b (Fin.last l) - b 0‖) ^ (1 + 40 * (l + 1))) * G b)) hl (Nat.le_add_left 1 l) (measurable_kernel hG)
    fun a b x => by rw [near_add, add_sub_add_right_eq_sub, hi]
  simp only [taylorInt]
  rw [h, mass, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ballVol_ne_top)]
  refine lintegral_mono fun b => ?_
  rw [lintegral_mul_const _ (measurable_near_left _), lintegral_near]
  refine mul_le_mul_right (mul_le_mul_left ?_ _) _
  rw [weight_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := dist_le_configDiam b (Fin.last l) 0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 400 := ⟨_, rfl⟩
  rw [← hn]
  exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith [configDiam_nonneg b]) (by omega))

/-- The configurations with a bounded diameter have a finite volume, if the first point is fixed. -/
private theorem pinnedVolume_diam_lt_top (hl : 1 ≤ l) (w : ℝ) : pinnedVolume l {a | configDiam a ≤ w} < ⊤ := by
  let S : Set (Fin l → Space) := {a | configDiam a ≤ w}
  have hS : MeasurableSet S := (isClosed_le continuous_configDiam continuous_const).measurableSet
  let j : Fin l := ⟨0, hl⟩
  let η : Space → ℝ≥0∞ := (Metric.closedBall 0 1).indicator 1
  have hη : Measurable η := measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  have hG : Measurable (S.indicator (1 : (Fin l → Space) → ℝ≥0∞)) := measurable_one.indicator hS
  have hi : Invariant (S.indicator (1 : (Fin l → Space) → ℝ≥0∞)) := fun a x => by
    simp only [S, Set.indicator_apply, Set.mem_ofPred_eq, configDiam_add, Pi.one_apply]
  have h1 := lintegral_pin j hη hG hi
  have h2 : ∫⁻ x, η x = volume (Metric.closedBall (0 : Space) 1) := by rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
  rw [h2, lintegral_indicator_one hS] at h1
  have h3 : ∫⁻ a : Fin l → Space, η (a j) * S.indicator 1 a ≤ volume (Set.univ.pi fun _ : Fin l => Metric.closedBall (0 : Space) (1 + w)) := by
    rw [← lintegral_indicator_one (MeasurableSet.univ_pi fun _ => measurableSet_closedBall)]
    refine lintegral_mono fun a => ?_
    by_cases h4 : a j ∈ Metric.closedBall 0 1 ∧ a ∈ S
    · rw [Set.indicator_of_mem h4.2]
      simp only [η]
      rw [Set.indicator_of_mem h4.1, Set.indicator_of_mem]
      · exact (one_mul (1 : ℝ≥0∞)).le
      refine Set.mem_univ_pi.2 fun i => ?_
      have h5 := dist_le_configDiam a i j
      have h6 : ‖a j‖ ≤ 1 := by simpa using h4.1
      have h7 : configDiam a ≤ w := h4.2
      rw [mem_closedBall_zero_iff]
      have := norm_add_le (a i - a j) (a j)
      rw [sub_add_cancel] at this
      linarith
    · have : η (a j) * S.indicator 1 a = 0 := by
        rcases not_and_or.1 h4 with h5 | h5
        · simp only [η, Set.indicator_of_notMem h5, zero_mul]
        · rw [Set.indicator_of_notMem h5, mul_zero]
      rw [this]
      exact zero_le
  have h4 : volume (Set.univ.pi fun _ : Fin l => Metric.closedBall (0 : Space) (1 + w)) < ⊤ := by
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => measure_closedBall_lt_top
  have h5 : volume (Metric.closedBall (0 : Space) 1) ≠ 0 := (Metric.measure_closedBall_pos volume _ one_pos).ne'
  by_contra h6
  rw [not_lt, top_le_iff] at h6
  change pinnedVolume l S = ⊤ at h6
  rw [h6, ENNReal.mul_top h5] at h1
  rw [h1] at h3
  exact absurd (h3.trans_lt h4) (lt_irrefl _)

/-- **The region of small amplitudes and small diameters.** -/
theorem exists_near_bound (hl : 1 ≤ l) (hl9 : l + 1 ≤ 9) {w : ℝ} (hw : 1 ≤ w) : ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {O : Fin 2 → Space ≃ₗᵢ[ℝ] Space} {R : ℝ}, JetSeriesIntegral.Stmt →
    ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodLength ε N g lam R → ∃ J : (Fin l → Space) → ℝ≥0∞, Measurable J ∧
      ∫⁻ a, J a ∂pinnedVolume l ≤ ENNReal.ofReal C * (formNormZero (twoLawForm ε N g lam O l R) + formNorm (twoLawForm ε N g lam O (l + 1) R)) ∧
      ∀ (f : Space → ℝ) (x : Space) (a : Fin l → Space) (t : Fin l → Space → ℝ), IsC2Source f → (∀ i, IsUnitTest (x + a i) (t i)) → (maxAmp f fun i => x + a i) ≤ w → configDiam a ≤ w →
        weight a * ENNReal.ofReal |twoLawForm ε N g lam O l R f t| ≤ (amp f fun i => x + a i) * J a := by
  obtain ⟨C₁, hC₁, h1⟩ := value_le_taylor hl hl9
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 400 := ⟨_, rfl⟩
  have hwt (a : Fin l → Space) : weight a = ENNReal.ofReal ((1 + configDiam a) ^ n) := by rw [hn, weight_eq]
  set M : ℝ≥0∞ := ENNReal.ofReal ((1 + w) ^ n) with hM
  set A : ℝ≥0∞ := ENNReal.ofReal (C₁ * (1 + w) ^ (1 + 40 * (l + 1))) with hA
  set S : Set (Fin l → Space) := {a | configDiam a ≤ w} with hSdef
  have hS : MeasurableSet S := (isClosed_le continuous_configDiam continuous_const).measurableSet
  set K : ℝ≥0∞ := M * pinnedVolume l S + M * A * ballVol ^ l with hK
  have hK1 : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pinnedVolume_diam_lt_top hl w).ne, ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ballVol_ne_top)⟩
  refine ⟨K.toReal + 1, by positivity, ?_⟩
  intro ε N g lam O R HJ hε H
  set G := formSup (twoLawForm ε N g lam O (l + 1) R) with hG
  have hGm : Measurable G := measurable_formSup O H (Nat.le_add_left 1 l)
  set Z := formNormZero (twoLawForm ε N g lam O l R) with hZ
  have hm1 : Measurable fun a => S.indicator (fun _ => M * Z) a := measurable_const.indicator hS
  refine ⟨fun a => S.indicator (fun _ => M * Z) a + M * A * taylorInt G a, hm1.add ((measurable_taylorInt hGm).const_mul _), ?_, ?_⟩
  · rw [lintegral_add_left hm1, lintegral_indicator_const hS, lintegral_const_mul _ (measurable_taylorInt hGm)]
    have h2 : K ≤ ENNReal.ofReal (K.toReal + 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hK1]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine le_trans ?_ (mul_le_mul_left h2 _)
    rw [formNorm_eq_mass, mul_add]
    refine add_le_add ?_ ?_
    · calc _ = M * pinnedVolume l S * Z := by ring
        _ ≤ _ := mul_le_mul_left le_self_add _
    · calc _ ≤ M * A * (ballVol ^ l * mass G) := mul_le_mul_right (lintegral_taylorInt_le hl hl9 hGm (formSup_shift _)) _
        _ = M * A * ballVol ^ l * mass G := by ring
        _ ≤ _ := mul_le_mul_left le_add_self _
  · intro f x a t hf ht hv ha
    have h2 := h1 (O := O) HJ hε H hf ht (W := 1 + w) (by linarith) fun i => by linarith [le_maxAmp f (fun i => x + a i) i]
    have h3 : taylorInt G (fun i => x + a i) = taylorInt G a := by
      simp only [add_comm x]
      exact taylorInt_shift (formSup_shift _) a x
    rw [← hG, h3, ← hA, ← hZ] at h2
    have h4 : weight a ≤ M := by
      rw [hwt]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith [configDiam_nonneg a]) (by linarith) _)
    have h5 : 1 ≤ amp f fun i => x + a i := by
      rw [amp, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [maxAmp_nonneg f fun i => x + a i]))
    refine le_trans ((mul_le_mul' h4 h2).trans_eq ?_) (le_mul_of_one_le_left zero_le h5)
    have h6 : S.indicator (fun _ => M * Z) a = M * Z := Set.indicator_of_mem (show a ∈ S from ha) _
    dsimp only
    rw [h6]
    ring

end Phi44Eps.Proofs.LinearEq
