module

public import KPZ.Statements.Foundations.Interpolation
public import KPZ.Proofs.Foundations.Flow.Killing.PathTest
import KPZ.Proofs.Foundations.Flow.Killing.Power
import KPZ.Proofs.Foundations.Flow.Adapted.PathFunctionalMoments
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# Interpolation with a power and a killing

A scalar power (m^p) cancels the last two terms of the interpolation drift
when the killing rate is (p(p-1)/2). The path test cancels the internal
pair term. This leaves only the cross term from the proof of Lemma 5.8.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Killing

variable {l : ℝ≥0∞} {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω]
variable {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

public theorem interpolate_tail [IsProbabilityMeasure P] (hI : Interpolation.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hξ : IsWhiteNoise l ξ P)
    (μ : Measure Path) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 ≤ T)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ X, |f X| ≤ M) (p : ℝ) :
    let F := tailTest η d v l T f
    let Λ := Measure.pi fun _ : Fin n => μ
    let E := fun ω => killing η d v ξ (fun _ : Fin 1 => μ) (fun _ => p*(p-1)/2) T ω
    let A := fun ω => E ω * (massAt η d v ξ T μ ω ^ p) * testAt η d v ξ T Λ (F T) ω
    Integrable A P ∧
      ((p = 0 ∨ n = 0) → (∫ ω, A ω ∂P) = ∫ X, F 0 X ∂Λ) ∧
      ((p ≤ 0) → (∀ X, 0 ≤ f X) → (∫ ω, A ω ∂P) ≤ ∫ X, F 0 X ∂Λ) := by
  let F := tailTest η d v l T f
  let B := tailSource η d v l T f
  let V := pairSumPotential η d v l (n := n)
  let Λ := Measure.pi fun _ : Fin n => μ
  let m := fun t ω => massAt η d v ξ t μ ω
  let J := fun t ω => pairAt η d v ξ t μ μ ω
  let Φ (x : Fin 1 → ℝ) := x 0 ^ p
  let θ (_ : Fin 1) := p * (p-1)/2
  let E := fun t ω => killing η d v ξ (fun _ : Fin 1 => μ) θ t ω
  let A := fun t ω => testAt η d v ξ t Λ (F t) ω
  let C := fun t ω => crossAt η d v ξ t Λ μ (F t) ω
  let D (t : ℝ) (ω : Ω) :=
    fderiv ℝ Φ (fun _ => m t ω) (Pi.single 0 1) * C t ω +
      (iteratedFDeriv ℝ 2 Φ (fun _ => m t ω) ![Pi.single 0 1, Pi.single 0 1] *
        J t ω) / 2 * A t ω - (θ 0 * J t ω / (m t ω)^2) * ((m t ω)^p * A t ω)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨hF,hB,hFB,hprim⟩ := tail_admissible η hd hv hl hdl hf hM (T := T)
  obtain ⟨hΦ,hΦbd⟩ := power_admissible p
  have H := hI η d v l hd hv hdl Ω P ξ hξ 1 n (fun _ => μ)
    (fun _ => inferInstance) Λ T hT F B hF hB hFB hprim Φ hΦ hΦbd θ
  have hcancel (t : ℝ) : (fun X : Fin n → Path =>
      -B t X + (∑ i, ∑ j ∈ Finset.Ioi i, torusPotential η d v l (X i t - X j t)) * F t X) =
      fun _ => 0 := by
    funext X
    change -(V (fun i => X i t) * F t X) + V (fun i => X i t) * F t X = 0
    exact neg_add_cancel _
  simp only [Fin.sum_univ_one, Φ, Pi.one_apply, Real.one_rpow, one_mul] at H
  simp_rw [hcancel] at H
  simp only [testAt, zero_mul, integral_zero, mul_zero, zero_add] at H
  have hH : Integrable (fun ω => E T ω * (m T ω)^p * A T ω) P ∧
      Integrable (fun z : ℝ × Ω => E z.1 z.2 * D z.1 z.2)
        ((volume.restrict (Icc 0 T)).prod P) ∧
      (∫ ω, E T ω * (m T ω)^p * A T ω ∂P) =
        (∫ X, F 0 X ∂Λ) + ∫ t in (0 : ℝ)..T, ∫ ω, E t ω * D t ω ∂P := H
  obtain ⟨hfin, hdi, hEq⟩ := hH
  obtain ⟨_, hMom⟩ := pathFunctionalMoments η d v l hd hv hdl n 1 T le_rfl hT
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ᵐ ω ∂P, 0 < m t ω :=
    ((hMom Ω P ξ hξ 0 t le_rfl ht.1 ht.2).2 μ inferInstance).1
  have hd_eq (t : ℝ) (ω : Ω) (hpos : 0 < m t ω) :
      D t ω = (p * (m t ω) ^ (p-1)) * C t ω := by
    have hpow : (m t ω)^ (p-2) * (m t ω)^2 = (m t ω)^p := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
      norm_num
    have hratio : (m t ω)^ (p-2) = (m t ω)^p / (m t ω)^2 :=
      (eq_div_iff (pow_ne_zero _ hpos.ne')).2 hpow
    dsimp only [D, Φ, θ]
    rw [power_fderiv p hpos, power_fderiv_two p hpos, hratio]
    ring
  have hnon (t : ℝ) (ω : Ω) (hf₀ : ∀ X, 0 ≤ f X) : 0 ≤ C t ω := by
    refine integral_nonneg fun X' => mul_nonneg (integral_nonneg fun X => ?_) (Real.exp_nonneg _)
    refine mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => ?_)
      (mul_nonneg (hf₀ _) (Real.exp_nonneg _))) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
    exact (moments_periodized_pairPotential_bounds η hd hv hl hdl _).1
  have hzero (hn : n = 0) (t : ℝ) (ω : Ω) : C t ω = 0 := by
    subst n
    simp [C, crossAt, testAt]
  have hie : IntervalIntegrable (fun t => ∫ ω, E t ω * D t ω ∂P) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact hdi.integral_prod_left.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  refine ⟨hfin, ?_, ?_⟩
  · intro hp
    rw [hEq, intervalIntegral.integral_of_le hT]
    have he : (∫ t in Ioc (0 : ℝ) T, ∫ ω, E t ω * D t ω ∂P) = 0 := by
      calc
        _ = ∫ _ : ℝ, (0 : ℝ) ∂volume.restrict (Ioc 0 T) := ?_
        _ = 0 := integral_zero _ _
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      calc
        _ = ∫ _ : Ω, (0 : ℝ) ∂P := ?_
        _ = 0 := integral_zero _ _
      apply integral_congr_ae
      filter_upwards [hm t ⟨ht.1.le, ht.2⟩] with ω hω
      rw [hd_eq _ _ hω]
      rcases hp with hp | hn
      · rw [hp, zero_mul, zero_mul, mul_zero]
      · rw [hzero hn, mul_zero, mul_zero]
    rw [he, add_zero]
  · intro hp hf₀
    rw [hEq, add_le_iff_nonpos_right, intervalIntegral.integral_of_le hT]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    apply integral_nonpos_of_ae
    filter_upwards [hm t ⟨ht.1.le, ht.2⟩] with ω hω
    rw [hd_eq _ _ hω]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hp (Real.rpow_nonneg hω.le _)) (hnon _ _ hf₀))

end KPZ.Foundations.Killing
