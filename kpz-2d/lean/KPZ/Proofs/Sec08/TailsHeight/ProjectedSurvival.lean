module

public import KPZ.Proofs.Sec08.TailsHeight.GaussianWeights
public import Mathlib.Analysis.Convex.Function
import KPZ.Proofs.Sec08.TailsHeight.Projection
import KPZ.Proofs.Sec08.TailsHeight.FiniteSurvival
import KPZ.Proofs.Foundations.Profile.Gaussian
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Applying the finite-coordinate marginal to projected white noise

Use the law of the independent Gaussian coordinates to identify the integral
in Step 3 of the proof of Lemma 8.2.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ.TailsHeight

/-- The expected translated quotient with a positive lower bound in its denominator. -/
@[expose] public noncomputable def translatedSurvival {Ω : Type*} [MeasurableSpace Ω]
    {l : ℝ≥0∞} {n : ℕ} (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ)
    (q : (Fin n → Plane) → ℝ≥0∞) (c : ℝ) (f : (Fin n → Plane) → NoiseSpace l) (z : ℝ) :
    ℝ≥0∞ :=
  ∫⁻ a, q a * (∫⁻ ω, ENNReal.ofReal (testWeight ξ c (f 0) ω) /
    max (ENNReal.ofReal (Real.exp z)) (∫⁻ u, q (a + u) *
      ENNReal.ofReal (testWeight ξ c (f u) ω)) ∂P)

private noncomputable def projectedLogWeight {l : ℝ≥0∞} {n k : ℕ}
    (e : Fin k → NoiseSpace l) (f : (Fin n → Plane) → NoiseSpace l) (c : ℝ)
    (u : Fin n → Plane) (g : Fin k → ℝ) : ℝ :=
  (∑ i, ⟪e i, f u⟫_ℝ * g i) - c

/-- Prékopa's inequality gives log-concavity after projection onto any finite-dimensional
subspace of the noise Hilbert space. -/
public theorem projected_survival_concave {n k : ℕ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (U : Submodule ℝ (NoiseSpace l)) [U.HasOrthogonalProjection]
    (e : OrthonormalBasis (Fin k) ℝ U) (c R : ℝ)
    (q : (Fin n → Plane) → ℝ) (hq : Measurable q)
    (hqc : ConcaveOn ℝ univ q)
    (hshift : ∀ a b u α β, α + β = 1 →
      q (α • a + β • b + u) - q (α • a + β • b) =
        α * (q (a + u) - q a) + β * (q (b + u) - q b))
    (hq1 : ∫⁻ a, ENNReal.ofReal (Real.exp (q a)) = 1)
    (f : (Fin n → Plane) → NoiseSpace l) (hf : Measurable f) (hR : ∀ u, ‖f u‖ ≤ R) :
    ConcaveOn ℝ univ (fun z => Real.log (translatedSurvival P ξ
      (fun a => ENNReal.ofReal (Real.exp (q a))) c (fun u => U.starProjection (f u)) z).toReal) := by
  let Q := fun a => ENNReal.ofReal (Real.exp (q a))
  let w := projectedLogWeight (fun i => (e i : NoiseSpace l)) f c
  let N := Measure.pi (fun _ : Fin k => gaussianReal 0 1)
  let coord := fun (ω : Ω) (i : Fin k) => ξ (e i) ω
  have hw : Measurable (Function.uncurry w) := by
    refine (Finset.measurable_sum _ fun i _ => ?_).sub_const c
    have hh : Continuous (fun x : NoiseSpace l => ⟪(e i : NoiseSpace l), x⟫_ℝ) :=
      continuous_const.inner continuous_id
    exact (hh.measurable.comp (hf.comp measurable_fst)).mul ((measurable_pi_apply i).comp measurable_snd)
  have hc : Measurable coord := Measurable.of_eval fun _ => hξ.measurable_uncurry.of_uncurry_left
  have hmap : P.map coord = N :=
    map_orthonormal_noise hξ _ ⟨fun i => e.orthonormal.1 i, fun _ _ hij => e.orthonormal.2 hij⟩
  have hwa (u : Fin n → Plane) (g h : Fin k → ℝ) (α β : ℝ) (hab : α + β = 1) :
      w u (α • g + β • h) = α * w u g + β * w u h := by
    simp only [w, projectedLogWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_left_comm _ α, mul_left_comm _ β, ← Finset.mul_sum]
    rw [show β = 1 - α by linarith only [hab]]
    ring
  have hfin (a : Fin n → Plane) (g : Fin k → ℝ) :
      (∫⁻ u, Q (a + u) * ENNReal.ofReal (Real.exp (w u g))) ≠ ⊤ := by
    have hu (u : Fin n → Plane) (i : Fin k) : ⟪(e i : NoiseSpace l), f u⟫_ℝ * g i ≤ R * |g i| := by
      calc
        _ ≤ |⟪(e i : NoiseSpace l), f u⟫_ℝ * g i| := le_abs_self _
        _ ≤ R * |g i| := by
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          have hh := norm_inner_le_norm (𝕜 := ℝ) (e i : NoiseSpace l) (f u)
          have he : ‖(e i : NoiseSpace l)‖ = 1 := e.orthonormal.1 i
          rw [he, one_mul, Real.norm_eq_abs] at hh
          exact hh.trans (hR u)
    let T := ENNReal.ofReal (Real.exp ((∑ i, R * |g i|) - c))
    have hdom (u : Fin n → Plane) : ENNReal.ofReal (Real.exp (w u g)) ≤ T :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (sub_le_sub_right (Finset.sum_le_sum fun i _ => hu u i) _))
    refine ne_of_lt ((lintegral_mono fun u => mul_le_mul_of_nonneg_left (hdom u) bot_le).trans_lt ?_)
    have hQm : Measurable (fun u => Q (a + u)) :=
      ENNReal.measurable_ofReal.comp (hq.comp (measurable_const.add measurable_id)).exp
    change (∫⁻ u, Q (a + u) * T) < ⊤
    rw [lintegral_mul_const'' _ hQm.aemeasurable, lintegral_add_left_eq_self Q a,
      show (∫⁻ a, Q a) = 1 from hq1, one_mul]
    exact ENNReal.ofReal_lt_top
  have hpoint (u : Fin n → Plane) :
      (fun ω => Real.exp (w u (coord ω))) =ᵐ[P] testWeight ξ c (U.starProjection (f u)) := by
    filter_upwards [ae_eval_projection hξ U e (f u)] with ω hω
    unfold testWeight
    rw [hω]
    rfl
  have hnfin : (∫⁻ g, ENNReal.ofReal (Real.exp (w 0 g)) ∂N) ≠ ⊤ := by
    have hw₀ : Measurable (fun g => ENNReal.ofReal (Real.exp (w 0 g))) :=
      ENNReal.measurable_ofReal.comp hw.of_uncurry_left.exp
    rw [← hmap, lintegral_map hw₀ hc,
      lintegral_congr_ae ((hpoint 0).mono fun _ h => congrArg ENNReal.ofReal h)]
    have hi : Integrable (testWeight ξ c (U.starProjection (f 0))) P := by
      unfold testWeight
      simp only [sub_eq_add_neg, Real.exp_add]
      exact (hξ.integrable_exp_eval _).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  have hEq (z : ℝ) : finiteSurvival q w z =
      translatedSurvival P ξ Q c (fun u => U.starProjection (f u)) z := by
    unfold finiteSurvival translatedSurvival
    apply lintegral_congr
    intro a
    apply congrArg (Q a * ·)
    have hQa : Measurable (fun u => Q (a + u)) :=
      ENNReal.measurable_ofReal.comp (hq.comp (measurable_const.add measurable_id)).exp
    have hWm : Measurable (fun p : (Fin n → Plane) × (Fin k → ℝ) =>
        ENNReal.ofReal (Real.exp (w p.1 p.2))) := ENNReal.measurable_ofReal.comp hw.exp
    have hB : Measurable (fun g => ∫⁻ u, Q (a + u) * ENNReal.ofReal (Real.exp (w u g))) :=
      ((hQa.comp measurable_fst).mul hWm).lintegral_prod_left'
    rw [← show P.map coord = Measure.pi (fun _ : Fin k => gaussianReal 0 1) from hmap]
    have hM : Measurable (fun g => ENNReal.ofReal (Real.exp (w 0 g)) /
        max (ENNReal.ofReal (Real.exp z)) (∫⁻ u, Q (a + u) * ENNReal.ofReal (Real.exp (w u g)))) :=
      (ENNReal.measurable_ofReal.comp hw.of_uncurry_left.exp).div (measurable_const.max hB)
    rw [lintegral_map hM hc]
    have hp : ∀ᵐ ω ∂P, ∀ᵐ u : Fin n → Plane ∂volume,
        Real.exp (w u (coord ω)) = testWeight ξ c (U.starProjection (f u)) ω := by
      have hm : MeasurableSet {p : Ω × (Fin n → Plane) |
          Real.exp (w p.2 (coord p.1)) = testWeight ξ c (U.starProjection (f p.2)) p.1} :=
        measurableSet_eq_fun
          ((hw.comp (measurable_snd.prodMk (hc.comp measurable_fst))).exp)
          (((hξ.measurable_uncurry.comp
            ((U.starProjection.continuous.measurable.comp (hf.comp measurable_snd)).prodMk measurable_fst)
            ).sub_const c).exp)
      exact (Measure.ae_ae_comm hm).2 (ae_of_all _ hpoint)
    apply lintegral_congr_ae
    filter_upwards [hpoint 0, hp] with ω h₀ hω
    rw [h₀]
    congr 2
    exact lintegral_congr_ae (hω.mono fun u hu => by simp only [hu])
  exact (finite_survival_concave q w hq hw hqc hshift hwa hq1 hfin hnfin).congr
    (fun z _ => congrArg (fun u : ℝ≥0∞ => Real.log u.toReal) (hEq z))

end KPZ.TailsHeight
