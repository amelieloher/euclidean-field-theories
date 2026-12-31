module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.MassCoefficients
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.StepBounds

/-!
# Taylor expansion in weighted expectation

The test in the quadratic term can be evaluated at the start of the step.
Its difference from the updated test multiplies two mass increments.
-/

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {k : ℕ} {T : ℝ}

public theorem weighted_taylor_products {Φ : (Fin k → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 3 Φ (positiveOrthant k)) {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hg : ∀ z ∈ positiveOrthant k,
      ‖iteratedFDeriv ℝ 3 Φ z‖ ≤ C * (1 + ∑ p, (z p + (z p)⁻¹)) ^ N)
    {mₛ mₜ : TimeStep T → Ω → Fin k → ℝ}
    (hmₛ : ∀ q, Measurable (mₛ q)) (hmₜ : ∀ q, Measurable (mₜ q))
    (hposₛ : ∀ q, ∀ᵐ ω ∂P, mₛ q ω ∈ positiveOrthant k)
    (hposₜ : ∀ q, ∀ᵐ ω ∂P, mₜ q ω ∈ positiveOrthant k)
    (henv : MomentBound P (fun q ω => massEnvelope (mₛ q ω) (mₜ q ω)) (fun _ => 1))
    (hmΔ : MomentBound P (fun q ω => ‖mₜ q ω - mₛ q ω‖)
      (fun q => ENNReal.ofReal (Real.sqrt q.length)))
    (hδ : ∀ a, MomentBound P (fun q ω => mₜ q ω a - mₛ q ω a)
      (fun q => ENNReal.ofReal (Real.sqrt q.length)))
    {Z Aₛ Aₜ : TimeStep T → Ω → ℝ}
    (hZ : MomentBound P Z (fun _ => 1))
    (hAₛ : MomentBound P Aₛ (fun _ => 1)) (hAₜ : MomentBound P Aₜ (fun _ => 1))
    (hAΔ : MomentBound P (fun q ω => Aₜ q ω - Aₛ q ω)
      (fun q => ENNReal.ofReal (Real.sqrt q.length)))
    (hVₛ : MomentBound P (fun q ω => valueCoefficient Φ (mₛ q ω)) (fun _ => 1))
    (hVₜ : MomentBound P (fun q ω => valueCoefficient Φ (mₜ q ω)) (fun _ => 1))
    (hD : ∀ a, MomentBound P (fun q ω => gradientCoefficient Φ a (mₛ q ω)) (fun _ => 1))
    (hH : ∀ a b, MomentBound P (fun q ω => hessianCoefficient Φ a b (mₛ q ω)) (fun _ => 1)) :
    let Vₛ := fun q ω => valueCoefficient Φ (mₛ q ω)
    let Vₜ := fun q ω => valueCoefficient Φ (mₜ q ω)
    let d := fun q ω a => mₜ q ω a - mₛ q ω a
    let L₀ := fun q ω => Z q ω * (Vₛ q ω * (Aₜ q ω - Aₛ q ω))
    let L₁ := fun a q ω => Z q ω *
      (gradientCoefficient Φ a (mₛ q ω) * (d q ω a * Aₜ q ω))
    let L₂ := fun a b q ω => Z q ω *
      (hessianCoefficient Φ a b (mₛ q ω) * ((d q ω a * d q ω b) * Aₛ q ω))
    (fun q => (∫ ω, Z q ω * (Vₜ q ω * Aₜ q ω - Vₛ q ω * Aₛ q ω) ∂P) -
      ((∫ ω, L₀ q ω ∂P) + (∑ a, ∫ ω, L₁ a q ω ∂P) +
        (∑ a, ∑ b, ∫ ω, L₂ a b q ω ∂P) / 2)) =O[⊤] TimeStep.errorRate := by
  intro Vₛ Vₜ d L₀ L₁ L₂
  let R (q : TimeStep T) (ω : Ω) :=
    Vₜ q ω - Vₛ q ω -
      ∑ a, gradientCoefficient Φ a (mₛ q ω) * d q ω a -
      (∑ a, ∑ b, hessianCoefficient Φ a b (mₛ q ω) * (d q ω a * d q ω b)) / 2
  have hmR (q : TimeStep T) : Measurable (R q) := by
    have hm (j : Fin k) : Measurable (fun ω => d q ω j) :=
      ((measurable_pi_apply j).comp (hmₜ q)).sub ((measurable_pi_apply j).comp (hmₛ q))
    have hV := measurable_massCoefficient hf (show 0 ≤ 3 by decide)
      (fun i : Fin 0 => i.elim0)
    have hG (a : Fin k) := measurable_massCoefficient hf (show 1 ≤ 3 by decide)
      (fun _ : Fin 1 => Pi.single a (1 : ℝ))
    have hH' (a b : Fin k) := measurable_massCoefficient hf (show 2 ≤ 3 by decide)
      (![Pi.single a (1 : ℝ), Pi.single b (1 : ℝ)])
    exact (((hV.comp (hmₜ q)).sub (hV.comp (hmₛ q))).sub
      (Finset.measurable_sum _ fun a _ => ((hG a).comp (hmₛ q)).mul (hm a))).sub
        ((Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
          ((hH' a b).comp (hmₛ q)).mul ((hm a).mul (hm b))).div_const 2)
  have hc : MomentBound P (fun (_ : TimeStep T) (_ : Ω) => C) (fun _ => 1) :=
    MomentBound.constant C
  have hp (q : TimeStep T) : ENNReal.ofReal (Real.sqrt q.length) ^ 3 =
      ENNReal.ofReal q.errorRate := by
    dsimp only [TimeStep.errorRate]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg q.length)]
    congr 1
    have h := Real.sq_sqrt q.length_nonneg
    calc
      Real.sqrt q.length ^ 3 = Real.sqrt q.length ^ 2 * Real.sqrt q.length := by ring
      _ = _ := by rw [h]
  have hR : MomentBound P R (fun q => ENNReal.ofReal q.errorRate) := by
    have h := (hc.mul (henv.power N)).mul (hmΔ.power 3)
    have h' : MomentBound P (fun q ω => C * massEnvelope (mₛ q ω) (mₜ q ω) ^ N *
        ‖mₜ q ω - mₛ q ω‖ ^ 3) (fun q => ENNReal.ofReal q.errorRate) := by
      simpa only [one_pow, one_mul, hp] using h
    refine h'.mono (fun q => (hmR q).aestronglyMeasurable) fun q => ?_
    filter_upwards [hposₛ q, hposₜ q] with ω hs ht
    have he : 0 ≤ massEnvelope (mₛ q ω) (mₜ q ω) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun a _ =>
        add_nonneg (add_nonneg (add_nonneg (hs a).le (inv_nonneg.mpr (hs a).le))
          (ht a).le) (inv_nonneg.mpr (ht a).le))
    rw [Real.norm_of_nonneg (by positivity : 0 ≤
      C * massEnvelope (mₛ q ω) (mₜ q ω) ^ N * ‖mₜ q ω - mₛ q ω‖ ^ 3)]
    exact mass_taylor_coordinates hf hC hg hs ht
  let Q (q : TimeStep T) (ω : Ω) :=
    (∑ a, ∑ b, hessianCoefficient Φ a b (mₛ q ω) *
      ((d q ω a * d q ω b) * (Aₜ q ω - Aₛ q ω))) * (1 / 2)
  have hQ : MomentBound P Q (fun q => ENNReal.ofReal q.errorRate) := by
    have h (a b : Fin k) := (hH a b).mul (((hδ a).mul (hδ b)).mul hAΔ)
    have h' (a b : Fin k) : MomentBound P (fun q ω => hessianCoefficient Φ a b (mₛ q ω) *
        ((d q ω a * d q ω b) * (Aₜ q ω - Aₛ q ω))) (fun q => ENNReal.ofReal q.errorRate) := by
      simpa only [one_mul, ← pow_two, ← pow_succ, show 2 + 1 = (3 : ℕ) by decide, hp] using h a b
    simpa only [mul_one] using (MomentBound.sum (s := Finset.univ) fun a _ =>
      MomentBound.sum (s := Finset.univ) fun b _ => h' a b).mul (MomentBound.constant (1 / 2))
  have hE : MomentBound P (fun q ω => Z q ω * (R q ω * Aₜ q ω + Q q ω))
      (fun q => ENNReal.ofReal q.errorRate) := by
    have h : MomentBound P (fun q ω => R q ω * Aₜ q ω) (fun q => ENNReal.ofReal q.errorRate) := by
      simpa only [mul_one] using hR.mul hAₜ
    simpa only [one_mul] using hZ.mul (h.add hQ)
  refine (hE.integral_isBigO TimeStep.errorRate_nonneg).congr_left fun q => ?_
  have hi₀ : Integrable (L₀ q) P := by
    have h := hZ.mul (hVₛ.mul (hAₜ.sub hAₛ))
    exact h.integrable_at (i := q) (by simp)
  have hi₁ (a : Fin k) : Integrable (L₁ a q) P := by
    have h := hZ.mul ((hD a).mul ((hδ a).mul hAₜ))
    exact h.integrable_at (i := q) (by simp)
  have hi₂ (a b : Fin k) : Integrable (L₂ a b q) P := by
    have h := hZ.mul ((hH a b).mul (((hδ a).mul (hδ b)).mul hAₛ))
    exact h.integrable_at (i := q) (by simp [ENNReal.mul_ne_top])
  have hiV : Integrable (fun ω => Z q ω * (Vₜ q ω * Aₜ q ω - Vₛ q ω * Aₛ q ω)) P :=
    (hZ.mul ((hVₜ.mul hAₜ).sub (hVₛ.mul hAₛ))).integrable_at (i := q) (by simp)
  have hiS₁ : Integrable (fun ω => ∑ a, L₁ a q ω) P :=
    integrable_finsetSum _ fun a _ => hi₁ a
  have hiS₂ : Integrable (fun ω => ∑ a, ∑ b, L₂ a b q ω) P :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi₂ a b
  change (∫ ω, Z q ω * (R q ω * Aₜ q ω + Q q ω) ∂P) = _
  simp_rw [← integral_finsetSum Finset.univ (fun b _ => hi₂ _ b)]
  let Y₁ (ω : Ω) := ∑ a, L₁ a q ω
  let Y₂ (ω : Ω) := (∑ a, ∑ b, L₂ a b q ω) / 2
  have heAdd : (∫ ω, L₀ q ω + Y₁ ω ∂P) + (∫ ω, Y₂ ω ∂P) =
      ∫ ω, (L₀ q ω + Y₁ ω) + Y₂ ω ∂P :=
    (integral_add (hi₀.add hiS₁) (hiS₂.div_const 2)).symm
  have hsum : Integrable (fun ω => L₀ q ω + Y₁ ω + Y₂ ω) P :=
    (hi₀.add hiS₁).add (hiS₂.div_const 2)
  have heSub := integral_sub hiV hsum
  rw [← integral_finsetSum Finset.univ (fun a _ => hi₁ a),
    ← integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum _ fun b _ => hi₂ a b),
    ← integral_div, ← integral_add hi₀ hiS₁,
    heAdd, ← heSub]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  dsimp only [R, Q, L₀, L₁, L₂, Y₁, Y₂]
  simp only [Finset.sum_mul, mul_assoc, mul_sub, sub_mul, Finset.sum_sub_distrib,
    div_eq_mul_inv]
  ring_nf
  simp_rw [Finset.mul_sum]
  simp only [mul_assoc, mul_comm, mul_left_comm]

end KPZ.Foundations.InterpolationMain
