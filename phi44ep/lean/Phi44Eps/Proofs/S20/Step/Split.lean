module

public import Phi44Eps.Proofs.S20.Step.Path
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size

/-!
# Sums of nonnegative terms, and Jensen's inequality for quadratic forms

Paper `paper/phi44eps.tex`, Proposition 20.4: "`w̃⁺ = v₀ + ∂F⁺` is the mean of `𝒲` given `h_{K-1}`". `mean_sum` is Jensen's inequality for a sum of squares of linear forms with nonnegative weights, and `split_le` bounds the integral of a sum of squares by the integrals of the parts.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerStep

open LowerIdentity MovingWeights

theorem split_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {f : Ω → ℝ} {a : ι → Ω → ℝ} {A : ι → ℝ} {n : ℝ} (hn : 0 ≤ n) (hm : ∀ i, Measurable (a i)) (h0 : ∀ i ω, 0 ≤ a i ω)
    (hA : ∀ i, 0 ≤ A i) (hf : ∀ ω, f ω ≤ n * ∑ i, a i ω) (h : ∀ i, ∫⁻ ω, ENNReal.ofReal (a i ω) ∂P ≤ ENNReal.ofReal (A i)) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal (n * ∑ i, A i) := by
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal n * ∑ i, ENNReal.ofReal (a i ω) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i ω, ← ENNReal.ofReal_mul hn]
        exact ENNReal.ofReal_le_ofReal (hf ω)
    _ ≤ ENNReal.ofReal n * ∑ i, ENNReal.ofReal (A i) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun i _ => (hm i).ennreal_ofReal]
        exact mul_le_mul_right (sum_le_sum fun i _ => h i) _
    _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hA i, ← ENNReal.ofReal_mul hn]

/-- The integral of a finite sum of nonnegative functions. -/
theorem lintegral_ofReal_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hm : ∀ i, Measurable (f i)) (h0 : ∀ i ω, 0 ≤ f i ω) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫⁻ ω, ENNReal.ofReal (f i ω) ∂P := by
  simp only [ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i _]
  exact lintegral_finsetSum _ fun i _ => (hm i).ennreal_ofReal

/-- A constant factor. -/
theorem lintegral_ofReal_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ} {a A : ℝ} (ha : 0 ≤ a) (h : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal A) :
    ∫⁻ ω, ENNReal.ofReal (a * f ω) ∂P ≤ ENNReal.ofReal (a * A) := by
  simp only [ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right h _

variable {B : LowerBlock} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → Pth B}

/-- The path is measurable in the level and in `ω`. -/
theorem measurable_path (M : Model B P Q) : Measurable (Function.uncurry fun (t : ℝ) (ω : Ω) => traj (Q ω) t) := by
  have h : Measurable fun p : ℝ × Ω => (p.1, Q p.2) := measurable_fst.prodMk (M.meas.comp measurable_snd)
  have h1 : Measurable fun p : ℝ × Pth B => traj p.2 p.1 := measurable_traj
  have h2 : Measurable fun p : ℝ × Ω => traj (Q p.2) p.1 := Measurable.comp (g := fun p : ℝ × Pth B => traj p.2 p.1) (f := fun p : ℝ × Ω => (p.1, Q p.2)) h1 h
  exact h2

theorem continuous_traj_time (q : Pth B) : Continuous fun t => traj q t := by
  have h : Continuous fun t : ℝ => (t, q) := by fun_prop
  exact Continuous.comp (g := fun p : ℝ × Pth B => traj p.2 p.1) (f := fun t : ℝ => (t, q)) continuous_traj h

theorem mean_sum (M : Model B P Q) (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (hg : IsFerroParam B.g (-B.lam)) {F : B.Fld → ℝ} (hF : IsTrialFunction F) {ι : Type*} [Fintype ι] (e : ι → B.Fld)
    {v : ι → B.Fld → ℝ} (hv : ∀ i, Measurable (v i)) (hv0 : ∀ i k, 0 ≤ v i k) (hN : IsTrialFunction (B.next F)) :
    ∫⁻ k, ENNReal.ofReal (∑ i, v i k * (∑ y, e i y * B.tilde B.last (B.next F) k y) ^ 2) ∂B.obsLaw B.last ≤
      ∫⁻ ω, ENNReal.ofReal (∑ i, v i (traj (Q ω) B.last) * (∑ y, e i y * B.termW F (traj (Q ω)) y) ^ 2) ∂P := by
  have hm := measurable_path M
  have hl : Measurable fun ω => traj (Q ω) B.last := (continuous_traj_at _).measurable.comp M.meas
  have m1 (i : ι) : Measurable fun k => v i k * (∑ y, e i y * B.tilde B.last (B.next F) k y) ^ 2 :=
    (hv i).mul ((Finset.measurable_fun_sum _ fun y _ => (measurable_tilde hN B.last y).const_mul _).pow_const 2)
  have m2 (i : ι) : Measurable fun ω => v i (traj (Q ω) B.last) * (∑ y, e i y * B.termW F (traj (Q ω)) y) ^ 2 :=
    ((hv i).comp hl).mul ((Finset.measurable_fun_sum _ fun y _ => (measurable_termW hε hε1 hr hg hF hm y).const_mul _).pow_const 2)
  rw [lintegral_ofReal_sum _ m1 fun i k => mul_nonneg (hv0 i k) (sq_nonneg _), lintegral_ofReal_sum _ m2 fun i ω => mul_nonneg (hv0 i _) (sq_nonneg _)]
  refine sum_le_sum fun i _ => ?_
  simp only [ENNReal.ofReal_mul (hv0 i _)]
  exact M.mean F hF (e i) (fun k => ENNReal.ofReal (v i k)) (hv i).ennreal_ofReal

/-- Lemma 20.13 for a finite family of coefficients. -/
theorem fluct_sum {S : StaticConstants} {G : GoodTorusConstants} {c C R E : ℝ} (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) {ι : Type*} [Fintype ι] {a : ι → B.Fld → B.Fld}
    (ha : ∀ i x, Measurable fun k => a i k x) :
    ∫⁻ ω, ENNReal.ofReal (∑ i, (∑ x, a i (traj (Q ω) 0) x * (B.psi (traj (Q ω)) x - B.psiBar (traj (Q ω) 0) x)) ^ 2) ∂P ≤
      ∫⁻ k, ENNReal.ofReal (E ^ 2 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ i, ∑ x, a i k x ^ 2 * B.ρ 0 k x ^ 20) ∂B.obsLaw 0 := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hm0 : Measurable fun ω => traj (Q ω) 0 := (continuous_traj_at 0).measurable.comp M.meas
  have h0 : 0 ≤ E ^ 2 * B.ε ^ 2 * B.r₀ ^ B.α := mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _)
  have m1 (i : ι) : Measurable fun ω => (∑ x, a i (traj (Q ω) 0) x * (B.psi (traj (Q ω)) x - B.psiBar (traj (Q ω) 0) x)) ^ 2 :=
    (Finset.measurable_fun_sum _ fun x _ => ((ha i x).comp hm0).mul
      ((measurable_psi hε hF.ε_le hr (measurable_path M) x).sub ((measurable_psiBar hε hF.ε_le hr hF.param x).comp hm0))).pow_const 2
  have m2 (i : ι) : Measurable fun k => E ^ 2 * B.ε ^ 2 * B.r₀ ^ B.α * ∑ x, a i k x ^ 2 * B.ρ 0 k x ^ 20 :=
    (Finset.measurable_fun_sum _ fun x _ => ((ha i x).pow_const 2).mul ((measurable_rho B 0 x).pow_const 20)).const_mul _
  simp only [mul_sum univ (fun i => ∑ x, a i _ x ^ 2 * B.ρ 0 _ x ^ 20)]
  rw [lintegral_ofReal_sum _ m1 fun i ω => sq_nonneg _,
    lintegral_ofReal_sum _ m2 fun i k => mul_nonneg h0 (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_rho hr 0 k x)) _))]
  refine sum_le_sum fun i _ => ?_
  have h := fluct_le M hF hD (ha i) (j := 0) zero_le_one 0
  simpa only [pow_zero, mul_one] using h

end Phi44Eps.Proofs.LowerStep
