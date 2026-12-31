module

public import Phi44.Proofs.P1.OU.HeatCharacteristic
public import Phi44.Proofs.P1.OU.SmoothHeatBracket
public import Phi44.Proofs.P1.OU.HeatObservableErrors
import Phi44.Proofs.P1.DynExist.Moments
import Phi44.Proofs.S12.OneForm.Quartic

/-!
# The joined Itô estimate for the actual sampled modes

At fixed scale and volume, substitute the smooth representatives of
the responses and their weak gradients into the joined Itô estimate.
-/

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped NNReal ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- At fixed scale and volume, Gibbs estimates of the sampled
responses bound the characteristic error of the sampled wave sum. -/
public theorem ou_sampled_heat_characteristic
    (hRev : TorusLangevinStationaryReversible.Stmt)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m g : ℝ} (hg : 0 < g) {ξ : (ℝ × TorusSite L → ℝ) → Ω → ℝ}
    {φ : ℝ → Ω → TorusField L}
    (hφ : IsTorusLangevinSolution L m g (torusGibbs L m g) ξ φ P)
    {R : ℝ} (hR : 0 < R) (K : ℕ) (t : ℕ → ℝ≥0) (ht : Monotone t)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ)
    (F Z : TorusSite L → TorusField L → ℂ) (G : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (E : ℕ → ℝ → ℝ) (hE : ∀ k, Continuous (E k)) (hE₀ : ∀ k s, 0 ≤ E k s)
    (δD δB δW δI : ℝ) :
    let τ := fun k => (t k : ℝ)
    let A : ℝ≥0 := ⟨R ^ 2, sq_nonneg R⟩
    let T : ℕ → ℝ≥0 := fun k => A * t k
    let μ := torusGibbs L m g
    let H := gibbsEnergy L m g
    let S := ouTorusHeatObservable Finset.univ K τ d c F
    let α := fun j => responseCoeff μ (wave j) (Z j)
    let v := 2 * ∑ k ∈ range K, ∫ s in τ k..τ (k + 1), E k s
    let Wave := fun w => (∑ k ∈ range K, ∑ j, c k j * wave j (φ (T (k + 1)) w)).re
    let Ini := fun w => (S 0 (t 0, φ (T 0) w)).re
    (∀ j, F j =ᵐ[μ] fun z => Z j z / (α j : ℂ)) →
    (∀ j x, partialAt (F j) x =ᵐ[μ] fun z => G j z x / (α j : ℂ)) →
    (∀ j x, MemLp (fun z => G j z x) 2 μ) →
    (∀ j, MemLp (Z j) 2 μ ∧ MemLp (wave j) 2 μ) →
    (∀ k ∈ range K, lpNorm (fun z => (∑ j, c k j / (α j : ℂ) * Z j z) -
      ∑ j, c k j * wave j z) 2 μ ≤ δW) →
    (∀ k ∈ range K, ∀ s ∈ Icc (τ k) (τ (k + 1)),
      let D := fun z => deriv (fun u => S k (u, z)) s +
        ((R ^ 2 : ℝ) : ℂ) * generator H (fun y => S k (s, y)) z
      MemLp D 2 μ ∧ lpNorm D 2 μ ≤ δD) →
    (∀ k ∈ range K, ∀ s ∈ Icc (τ k) (τ (k + 1)),
      let W := ouScaledSlowGrad μ (fun j => ouHeatPiece τ K (d j) (fun l => c l j) k s) R Z G
      (∫ z, |(∑ x, (W z x).re ^ 2) - E k s| ∂μ) ≤ δB) →
    Integrable Ini P → (∫ w, |Ini w| ∂P) ≤ δI →
    ‖(∫ w, Complex.exp ((Wave w : ℂ) * Complex.I) ∂P) - (Real.exp (-v / 2) : ℂ)‖ ≤
      K * δW + (δI + (τ K - τ 0) * δD +
        (2 + Real.exp ((v + 1) / 2) / 2 * (2 * v + 1)) * (2 * ((τ K - τ 0) * δB))) := by
  intro τ A T μ H S α v Wave Ini hUZ hGrad hG hZ hW hD hB hIni hI
  let _ : IsProbabilityMeasure μ := DynExist.isProbabilityMeasure_torusGibbs _ _ _ hg
  have hLaw (k : ℕ) : HasLaw (φ (T k)) μ P := (hRev L m g hg Ω P ξ φ hφ).1 _ (NNReal.coe_nonneg _)
  have hA : 0 < A := pow_pos hR 2
  have hH : ContDiff ℝ ∞ H := OneForm.smoothGibbsEnergy m g
  have hD' (k : ℕ) (hk : k ∈ range K) (s : ℝ) (hs : s ∈ Icc (τ k) (τ (k + 1))) :=
    let DD := fun z => deriv (fun u => S k (u, z)) s +
      ((R ^ 2 : ℝ) : ℂ) * generator H (fun y => S k (s, y)) z
    show Integrable (fun z => (DD z).re) μ ∧ (∫ z, |(DD z).re| ∂μ) ≤ δD from
      ⟨(ou_integral_abs_re_le (hD k hk s hs).1).1,
        (ou_integral_abs_re_le (hD k hk s hs).1).2.trans (hD k hk s hs).2⟩
  have hB' (k : ℕ) (hk : k ∈ range K) (s : ℝ) (hs : s ∈ Icc (τ k) (τ (k + 1))) :
      let U := fun z => R ^ 2 * ∑ i, (partialAt (fun y => S k (s, y)) i z).re ^ 2 - E k s
      Integrable U μ ∧ (∫ z, |U z| ∂μ) ≤ δB := by
    intro U
    let a := fun j => ouHeatPiece τ K (d j) (fun l => c l j) k s
    let W := ouScaledSlowGrad μ a R Z G
    have hWm (i : TorusSite L) : MemLp (fun z => (W z i).re) 2 μ :=
      Complex.reCLM.comp_memLp' (ou_scaled_slow_grad_memLp μ a R Z G hG i)
    have hInt : Integrable (fun z => (∑ i, (W z i).re ^ 2) - E k s) μ :=
      (integrable_finsetSum _ fun i _ =>
        (memLp_two_iff_integrable_sq (hWm i).aestronglyMeasurable).mp (hWm i)).sub (integrable_const _)
    have he : U =ᵐ[μ] fun z => (∑ i, (W z i).re ^ 2) - E k s :=
      (ou_smooth_heat_bracket_ae μ R K τ d c F Z G hF hGrad k s).mono fun _ hz =>
        congrArg (· - E k s) hz
    refine ⟨hInt.congr he.symm, ?_⟩
    rw [integral_congr_ae (he.mono fun _ hz => congrArg abs hz)]
    exact hB k hk s hs
  have hIto := ou_torus_heat_char_from_gibbs hRev hg hφ hH Finset.univ K t ht hA d c F
    (fun j _ => hF j) E hE hE₀ δD δB
    (fun k _ => ou_smooth_heat_bracket_envelope μ K (fun j => (T j : ℝ)) (fun j => d j / A)
      c F Z G hF hG hGrad k) hD' hB' hIni
  let X := fun k w => (∑ j, c k j * wave j (φ (T (k + 1)) w)).re
  let Y := fun k w => (∑ j, c k j * F j (φ (T (k + 1)) w)).re
  have hxm (k : ℕ) : AEStronglyMeasurable (X k) P := by
    have hh : AEStronglyMeasurable (fun z => ∑ j, c k j * wave j z) μ :=
      (memLp_finsetSum _ (fun j _ => (hZ j).2.const_mul (c k j))).aestronglyMeasurable
    rw [← (hLaw (k + 1)).map_eq] at hh
    exact Complex.continuous_re.comp_aestronglyMeasurable (hh.comp_aemeasurable (hLaw (k + 1)).aemeasurable)
  have hym (k : ℕ) : AEStronglyMeasurable (Y k) P :=
    (Complex.continuous_re.comp (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hF j).continuous)).measurable.comp_aemeasurable (hLaw (k + 1)).aemeasurable
      |>.aestronglyMeasurable
  have hxy (k : ℕ) (hk : k ∈ range K) : Integrable (fun w => X k w - Y k w) P ∧
      (∫ w, |X k w - Y k w| ∂P) ≤ δW := by
    let N := fun z => (∑ j, c k j * F j z) - ∑ j, c k j * wave j z
    have he := ou_normalized_smooth_sum_ae μ Finset.univ (c k) F Z (fun j _ => hUZ j)
    have he' : N =ᵐ[μ] fun z => (∑ j, c k j / (α j : ℂ) * Z j z) - ∑ j, c k j * wave j z :=
      he.mono fun _ hz => congrArg (· - _) hz
    have hi : MemLp N 2 μ := ((memLp_finsetSum _ fun j _ => (hZ j).1.const_mul _).sub
      (memLp_finsetSum _ fun j _ => (hZ j).2.const_mul _)).ae_eq he'.symm
    obtain ⟨hM, hM'⟩ := ou_observation_abs_re_le (hLaw (k + 1)) hi
    have hN (w : Ω) : (N (φ (T (k + 1)) w)).re = -(X k w - Y k w) := by
      simp only [N, X, Y, Complex.sub_re, neg_sub]
    simp_rw [hN] at hM hM'
    refine ⟨hM.neg.congr (Eventually.of_forall fun w => neg_neg _), ?_⟩
    simp only [abs_neg] at hM'
    refine hM'.trans ?_
    rw [← toReal_eLpNorm, eLpNorm_congr_ae he', toReal_eLpNorm]
    exact hW k hk
  have hχ := ou_characteristic_sum_le (range K) X Y (fun k _ => hxm k) (fun k _ => hym k)
    (fun k hk => (hxy k hk).1) (fun _ => δW) (fun k hk => (hxy k hk).2)
  simp only [sum_const, card_range, nsmul_eq_mul] at hχ
  have hXeq (w : Ω) : Wave w = ∑ k ∈ range K, X k w := by
    simp only [Wave, X, Complex.re_sum]
  simp_rw [hXeq]
  rw [← dist_eq_norm]
  refine (dist_triangle _ (∫ w, Complex.exp (((∑ k ∈ range K, Y k w : ℝ) : ℂ) *
    Complex.I) ∂P) _).trans ?_
  simp only [dist_eq_norm]
  apply add_le_add hχ
  have hYeq (w : Ω) : (∑ k ∈ range K, Y k w) =
      (∑ k ∈ range K, ∑ j, c k j * F j (φ (T (k + 1)) w)).re := by
    simp only [Y, Complex.re_sum]
  simp_rw [hYeq]
  exact hIto.trans (add_le_add_left (add_le_add_left hI _) _)

end Phi44.Proofs
