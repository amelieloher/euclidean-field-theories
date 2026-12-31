module

public import Phi44.Proofs.P1.OU.TorusHeatItoSum
public import Phi44.Proofs.P1.OU.HeatTimeRescaling
import Phi44.Proofs.P1.OU.TorusTimeError
import Phi44.Proofs.P1.OU.SmoothHeatContinuity
import Phi44.Proofs.P1.OU.CharacteristicError

/-!
# Characteristic estimate on a finite stationary torus

The uniform Gibbs bounds for the backward heat derivative and bracket
give explicit errors in the characteristic function of the finite
sum of observations in lines 4993–5004.
-/

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

private theorem ou_sum_time_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K : ℕ) (u : ℕ → Ω → ℝ) (b : ℕ → ℝ)
    (hi : ∀ k ∈ range K, Integrable (u k) P)
    (hb : ∀ k ∈ range K, (∫ w, |u k w| ∂P) ≤ b k) :
    Integrable (fun w => ∑ k ∈ range K, u k w) P ∧
      (∫ w, |∑ k ∈ range K, u k w| ∂P) ≤ ∑ k ∈ range K, b k := by
  have hI := integrable_finsetSum _ hi
  refine ⟨hI, ?_⟩
  have hJ := integrable_finsetSum (range K) (fun k hk => (hi k hk).abs)
  refine (integral_mono hI.abs hJ (fun w => ?_)).trans ?_
  · simpa only [Real.norm_eq_abs] using norm_sum_le (range K) (fun k => u k w)
  · rw [integral_finsetSum _ (fun k hk => (hi k hk).abs)]
    exact sum_le_sum hb

/-- A finite-torus heat observation sum is Gaussian up to the
initial term, the uniform drift error, and the uniform bracket error. -/
public theorem ou_torus_heat_char_from_gibbs
    (hRev : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hφ : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    (hH : ContDiff ℝ ∞ (gibbsEnergy L m g))
    (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ≥0) (ht : Monotone t)
    {A : ℝ≥0} (hA : 0 < A) (d : TorusSite L → ℝ)
    (c : ℕ → TorusSite L → ℂ) (F : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, ContDiff ℝ ∞ (F j))
    (E : ℕ → ℝ → ℝ) (hE : ∀ k, Continuous (E k))
    (hE₀ : ∀ k, ∀ s, 0 ≤ E k s) (δD δB : ℝ) :
    let τ := fun k => (t k : ℝ)
    let T := fun k => A * t k
    let μ := torusGibbs L m g
    let H := gibbsEnergy L m g
    let S := ouTorusHeatObservable J K τ d c F
    let V := ouTorusHeatObservable J K (fun k => (T k : ℝ)) (fun j => d j / A) c F
    let drift := fun k (p : ℝ × TorusField L) =>
      (deriv (fun u => S k (u, p.2)) p.1 + (A : ℝ) *
        generator H (fun z => S k (p.1, z)) p.2).re
    let bracket := fun k (p : ℝ × TorusField L) =>
      (A : ℝ) * ∑ i, (partialAt (fun z => S k (p.1, z)) i p.2).re ^ 2
    let Obs := fun w => (∑ k ∈ range K, ∑ j ∈ J, c k j * F j (φ (T (k + 1)) w)).re
    let Ini := fun w => (S 0 (t 0, φ (T 0) w)).re
    let v := 2 * ∑ k ∈ range K, ∫ s in τ k..τ (k + 1), E k s
    (∀ k ∈ range K, ∃ B : TorusRev.TorusE L → ℝ, Integrable B (μ.map (WithLp.toLp 2)) ∧
      ∀ u ∈ Icc (T k : ℝ) (T (k + 1)), ∀ᵐ x ∂μ.map (WithLp.toLp 2),
        ‖ouItoNoiseVector ouTorusItoNoise (ouRealTorusObservable (V k)) (u, x)‖ ^ 2 ≤ B x) →
    (∀ k ∈ range K, ∀ s ∈ Icc (τ k) (τ (k + 1)),
      Integrable (fun z => drift k (s, z)) μ ∧ (∫ z, |drift k (s, z)| ∂μ) ≤ δD) →
    (∀ k ∈ range K, ∀ s ∈ Icc (τ k) (τ (k + 1)),
      Integrable (fun z => bracket k (s, z) - E k s) μ ∧
        (∫ z, |bracket k (s, z) - E k s| ∂μ) ≤ δB) →
    Integrable Ini P →
    ‖(∫ w, Complex.exp ((Obs w : ℂ) * Complex.I) ∂P) - (Real.exp (-v / 2) : ℂ)‖ ≤
      (∫ w, |Ini w| ∂P) + (τ K - τ 0) * δD +
        (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) * (2 * ((τ K - τ 0) * δB)) := by
  intro τ T μ H S V drift bracket Obs Ini v hEnv hD hB hIni
  let U := fun s : ℝ => (A * s).toNNReal
  have hA₀ : 0 < (A : ℝ) := hA
  have ht' : Monotone τ := fun i j hij => NNReal.coe_le_coe.mpr (ht hij)
  have hT : Monotone T := fun i j hij => mul_le_mul_of_nonneg_left (ht hij) (show 0 ≤ A from zero_le)
  have hU : Measurable U := (continuous_real_toNNReal.comp (continuous_id.const_mul (A : ℝ))).measurable
  let X := fun s : ℝ => φ (U s)
  let Y := fun s : ℝ => φ s.toNNReal
  have hD' (k : ℕ) : Continuous (drift k) :=
    ou_heat_drift_continuous H hH J K τ d c F hF k A
  have hB' (k : ℕ) : Continuous (fun p : ℝ × TorusField L => bracket k p - E k p.1) :=
    ((ou_heat_bracket_continuous J K τ d c F hF k).const_mul (A : ℝ)).sub ((hE k).comp continuous_fst)
  let Dtime := fun k w => ∫ s in τ k..τ (k + 1), drift k (s, X s w)
  let Btime := fun k w => ∫ s in τ k..τ (k + 1), (bracket k (s, X s w) - E k s)
  have hDtime (k : ℕ) (hk : k ∈ range K) :
      Integrable (Dtime k) P ∧ (∫ w, |Dtime k w| ∂P) ≤ (τ (k + 1) - τ k) * δD :=
    ou_torus_time_error_le hRev hg hφ (ht' (Nat.le_succ k)) U hU (drift k) (hD' k)
      (fun s hs => (hD k hk s hs).1) (fun s hs => (hD k hk s hs).2)
  have hBtime (k : ℕ) (hk : k ∈ range K) :
      Integrable (Btime k) P ∧ (∫ w, |Btime k w| ∂P) ≤ (τ (k + 1) - τ k) * δB :=
    ou_torus_time_error_le hRev hg hφ (ht' (Nat.le_succ k)) U hU
      (fun p => bracket k p - E k p.1) (hB' k)
      (fun s hs => (hB k hk s hs).1) (fun s hs => (hB k hk s hs).2)
  have hDsum := ou_sum_time_error K Dtime _ (fun k hk => (hDtime k hk).1) (fun k hk => (hDtime k hk).2)
  have hBsum := ou_sum_time_error K Btime _ (fun k hk => (hBtime k hk).1) (fun k hk => (hBtime k hk).2)
  have htel (δ : ℝ) : (∑ k ∈ range K, (τ (k + 1) - τ k) * δ) = (τ K - τ 0) * δ := by
    rw [← sum_mul, sum_range_sub]
  rw [htel] at hDsum hBsum
  have hv : 0 ≤ v := by
    apply mul_nonneg (by norm_num)
    exact sum_nonneg fun k _ => intervalIntegral.integral_nonneg (ht' (Nat.le_succ k)) (fun s _ => hE₀ k s)
  let DR := fun w => ∑ k ∈ range K, ∫ u in (T k : ℝ)..(T (k + 1) : ℝ),
    (deriv (fun s => V k (s, Y u w)) u + generator H (fun z => V k (u, z)) (Y u w)).re
  let BR := fun w => 2 * ∑ k ∈ range K, ∫ u in (T k : ℝ)..(T (k + 1) : ℝ),
    ∑ i, (partialAt (fun z => V k (u, z)) i (Y u w)).re ^ 2
  have hDR (w : Ω) : DR w = ∑ k ∈ range K, Dtime k w := by
    apply sum_congr rfl
    intro k _
    exact ou_torus_heat_drift_rescale_time Y w H J K τ hA₀.ne' d c F k
  have hBR (w : Ω) : BR w = 2 * ∑ k ∈ range K, ∫ s in τ k..τ (k + 1),
      bracket k (s, X s w) := by
    apply congrArg (fun r : ℝ => 2 * r)
    apply sum_congr rfl
    intro k _
    exact ou_torus_heat_bracket_rescale_time Y w J K τ hA₀.ne' d c F k
  have hBerr : (fun w => BR w - v) =ᵐ[P] fun w => 2 * ∑ k ∈ range K, Btime k w := by
    filter_upwards [hφ.continuous] with w hw
    have hc : Continuous (fun s => X s w) := (continuousOn_pi.mpr hw).comp_continuous
      (continuous_subtype_val.comp (continuous_real_toNNReal.comp (continuous_id.const_mul _)))
      (fun _ => NNReal.coe_nonneg _)
    rw [hBR]
    change 2 * (∑ k ∈ range K, ∫ s in τ k..τ (k + 1), bracket k (s, X s w)) -
      2 * (∑ k ∈ range K, ∫ s in τ k..τ (k + 1), E k s) = _
    rw [← mul_sub, ← sum_sub_distrib]
    apply congrArg (fun r : ℝ => 2 * r)
    refine sum_congr rfl fun k _ => ?_
    have hb : Continuous (fun s => bracket k (s, X s w)) :=
      (((ou_heat_bracket_continuous J K τ d c F hF k).const_mul (A : ℝ)).comp (continuous_id.prodMk hc))
    exact (intervalIntegral.integral_sub (hb.intervalIntegrable _ _) ((hE k).intervalIntegrable _ _)).symm
  have hBerr' : (∫ w, |BR w - v| ∂P) ≤ 2 * ((τ K - τ 0) * δB) := by
    rw [integral_congr_ae (hBerr.mono fun _ hw => congrArg abs hw)]
    simp only [abs_mul, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), integral_const_mul]
    exact mul_le_mul_of_nonneg_left hBsum.2 (by norm_num)
  have hIto := ou_torus_heat_ito_characteristic hRev hg hφ J K T hT
    (fun j => d j / A) c F hF hEnv v hv
  simp only [Real.toNNReal_coe] at hIto
  change ‖(∫ w, Complex.exp (((Obs w - (V 0 (T 0, φ (T 0) w)).re - DR w : ℝ) : ℂ) * Complex.I) ∂P) -
    (Real.exp (-v / 2) : ℂ)‖ ≤ _ * ∫ w, |BR w - v| ∂P at hIto
  have heIni' (w : Ω) : (V 0 (T 0, φ (T 0) w)).re = Ini w := by
    exact congrArg Complex.re (ou_torus_heat_observable_rescale_time J K τ hA₀.ne' d c F 0 _ _)
  simp_rw [heIni', hDR] at hIto
  have hObs : AEStronglyMeasurable Obs P := by
    have hLaw (k : ℕ) := ((hRev L m g hg Ω P ξ φ hφ).1 (T (k + 1)) (NNReal.coe_nonneg _)).aemeasurable
    have hh : AEMeasurable (fun w => ∑ k ∈ range K, ∑ j ∈ J,
        c k j * F j (φ (T (k + 1)) w)) P := by
      apply Finset.aemeasurable_fun_sum
      intro k _
      apply Finset.aemeasurable_fun_sum
      intro j hj
      exact ((hF j hj).continuous.measurable.comp_aemeasurable (hLaw k)).const_mul (c k j)
    exact (Complex.continuous_re.measurable.comp_aemeasurable hh).aestronglyMeasurable
  let Rem := fun w => Obs w - Ini w - ∑ k ∈ range K, Dtime k w
  have hRem : AEStronglyMeasurable Rem P :=
    (hObs.sub hIni.aestronglyMeasurable).sub hDsum.1.aestronglyMeasurable
  have hDiff (w : Ω) : Obs w - Rem w = Ini w + ∑ k ∈ range K, Dtime k w := by
    unfold Rem
    ring
  have hInt : Integrable (fun w => Obs w - Rem w) P := by
    simp_rw [hDiff]
    exact hIni.add hDsum.1
  have hReplace := ou_characteristic_replacement_le hObs hRem hInt
  have hL : (∫ w, |Obs w - Rem w| ∂P) ≤
      (∫ w, |Ini w| ∂P) + (τ K - τ 0) * δD := by
    simp_rw [hDiff]
    refine (integral_mono (hIni.add hDsum.1).abs (hIni.abs.add hDsum.1.abs) (fun w => abs_add_le _ _)).trans ?_
    change (∫ w, |Ini w| + |∑ k ∈ range K, Dtime k w| ∂P) ≤ _
    rw [integral_add hIni.abs hDsum.1.abs]
    exact add_le_add_right hDsum.2 _
  have hFac : 0 ≤ 2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1) := by positivity
  rw [← dist_eq_norm]
  refine (dist_triangle _ (∫ w, Complex.exp ((Rem w : ℂ) * Complex.I) ∂P) _).trans ?_
  simp only [dist_eq_norm]
  exact
    (add_le_add (hReplace.trans hL) (hIto.trans (mul_le_mul_of_nonneg_left hBerr' hFac)))

end Phi44.Proofs
