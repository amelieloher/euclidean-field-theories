module

public import Phi44Eps.Proofs.S20.Reduction.Inputs
public import Phi44Eps.Proofs.S20.Reduction.Version
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Free.Moments
import Phi44Eps.Proofs.S20.Free.Pathwise
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Reduction.Disintegrate
import Phi44Eps.Proofs.S20.Reduction.Gradient
import Phi44Eps.Proofs.S20.Reduction.Norms
import Phi44Eps.Proofs.S20.Reduction.Pathwise
import Phi44Eps.Proofs.S20.Reduction.Response
import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Mathlib.Probability.Moments.Variance

/-!
# Step 1 of Lemma 20.11 given `h_0`

Paper `paper/phi44eps.tex`, lines 9046–9072. For one value `k` of `h_0` and fixed functions `a`, `v` of the site, `given_le` compares `⟨v, ∑ₓ a(x) ∂ψ̄(x)⟩` with `∑ₓ v(x) a(x) E[∫ α ∫₀ᵗ σ_t u_t(x)² β_{s,t}(x) ds dt | h_0 = k]`. The error is
`C ε (∑ₓ a(x)² ρ_0(x)^{36})^{1/2} (r_0 |∇v| + ε |v|)`: the means of the errors of `pathwise_le`, integrated over `t`, with `ε^{1/2} K = O(1)`.
-/

public section

open MeasureTheory Set Finset
open scoped Matrix

namespace Phi44Eps.Proofs.LowerReduction

variable {B : LowerBlock} {E : ℝ}

/-- `(∑ₓ a(x)² ρ_0(x)^{36})^{1/2}`. -/
@[expose] noncomputable def size (B : LowerBlock) (a k : B.Fld) : ℝ := √(∑ x, a x ^ 2 * B.ρ 0 k x ^ 36)

/-- `b_t(x) = a(x) σ_t u_t(x)²` along a path. -/
private noncomputable def coef (B : LowerBlock) (a : B.Fld) (t : ℝ) (p : ℝ → B.Fld) : B.Fld := fun x => a x * (B.σ t * B.u t (p t) x ^ 2)

/-- `ε^{1/2} (K-1) ≤ 1`. -/
private theorem sqrt_mul_last_le (hε : 0 < B.ε) : √B.ε * B.last ≤ 1 := by
  have h1 : (B.K : ℝ) ≤ B.ε ^ (-(1 / 2) : ℝ) + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg hε.le _)).le
  have h2 : B.last ≤ B.ε ^ (-(1 / 2) : ℝ) := by rw [LowerBlock.last]; linarith
  refine (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε]
  norm_num

section Chain

variable (hI : Inputs B E) {k : B.Fld} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChainFrom 0 k φ H P)
include hI hch

private theorem weight_mean_le {t : ℝ} (ht : t ∈ Icc 0 B.last) (x : TorusSite B.N) :
    Integrable (fun ω => B.ρ t (B.path H ω t) x ^ 36) P ∧ ∫ ω, B.ρ t (B.path H ω t) x ^ 36 ∂P ≤ E * B.ρ 0 k x ^ 36 := by
  obtain ⟨hm, hl⟩ := LowerFree.map_path hI.ε_pos hI.ε_le hI.param hI.r_pos hch ht.1
  obtain ⟨h1, h2⟩ := hI.size t ht k x
  have h3 : AEStronglyMeasurable (fun k' => B.ρ t k' x ^ 36) (P.map (H (B.len t))) := ((MovingWeights.measurable_rho B t x).pow_const _).aestronglyMeasurable
  rw [← hl] at h1 h2
  rw [integral_map hm.aemeasurable h3] at h2
  exact ⟨(integrable_map_measure h3 hm.aemeasurable).1 h1, h2⟩

private theorem measurable_weightNorm (a : B.Fld) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : Measurable fun ω => weightNorm B (coef B a t (B.path H ω)) (B.path H ω) s := by
  have h1 := (LowerFree.map_path hI.ε_pos hI.ε_le hI.param hI.r_pos hch ht).1
  have h2 := (LowerFree.map_path hI.ε_pos hI.ε_le hI.param hI.r_pos hch hs).1
  refine (Finset.measurable_sum _ fun x _ => Measurable.mul (Measurable.pow_const (measurable_const.mul (measurable_const.mul (Measurable.pow_const ?_ 2))) 2)
    (((MovingWeights.measurable_rho B s x).comp h2).pow_const 32)).sqrt
  exact ((LowerIdentity.continuous_u hI.ε_pos hI.ε_le hI.r_pos x).measurable.comp measurable_prodMk_left).comp h1

/-- `E[X_s] ≤ 2 E² ε (∑ₓ a(x)² ρ_0(x)^{36})^{1/2}`. -/
private theorem weightNorm_mean_le (a : B.Fld) {s t : ℝ} (hs : s ∈ Icc 0 B.last) (ht : t ∈ Icc 0 B.last) :
    Integrable (fun ω => weightNorm B (coef B a t (B.path H ω)) (B.path H ω) s) P ∧
      ∫ ω, weightNorm B (coef B a t (B.path H ω)) (B.path H ω) s ∂P ≤ 2 * E ^ 2 * B.ε * size B a k := by
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  have hE := one_pos.trans_le hI.one_le
  have hε := hI.ε_pos
  have hm := measurable_weightNorm hI hch a hs.1 ht.1
  set X : Ω → ℝ := fun ω => weightNorm B (coef B a t (B.path H ω)) (B.path H ω) s with hX
  have hρ (r : ℝ) (k' : B.Fld) (x : TorusSite B.N) := MovingWeights.one_le_rho hI.r_pos r k' x
  -- the square
  set Q : Ω → ℝ := fun ω => (E * B.ε) ^ 2 * ∑ x, a x ^ 2 * (B.ρ t (B.path H ω t) x ^ 36 + B.ρ s (B.path H ω s) x ^ 36) with hQ
  have h1 (ω : Ω) : X ω ^ 2 ≤ Q ω := by
    simp only [hX, hQ, weightNorm]
    rw [Real.sq_sqrt (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)), mul_sum]
    refine sum_le_sum fun x _ => ?_
    obtain ⟨h2, h3⟩ := hI.square t ht (B.path H ω t) x
    have h4 := hρ t (B.path H ω t) x
    have h5 := hρ s (B.path H ω s) x
    set p := B.ρ t (B.path H ω t) x
    set q := B.ρ s (B.path H ω s) x
    have h6 : p ^ 4 * q ^ 32 ≤ p ^ 36 + q ^ 36 := by
      have hp : 0 ≤ p := zero_le_one.trans h4
      have hq : 0 ≤ q := zero_le_one.trans h5
      rcases le_total p q with h | h
      · calc _ ≤ q ^ 4 * q ^ 32 := by gcongr
          _ = q ^ 36 := by rw [← pow_add]
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · calc _ ≤ p ^ 4 * p ^ 32 := by gcongr
          _ = p ^ 36 := by rw [← pow_add]
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
    calc _ = a x ^ 2 * (B.σ t * B.u t (B.path H ω t) x ^ 2) ^ 2 * q ^ 32 := by rw [coef, mul_pow]
      _ ≤ a x ^ 2 * (E * B.ε * p ^ 2) ^ 2 * q ^ 32 := by gcongr
      _ = (E * B.ε) ^ 2 * (a x ^ 2 * (p ^ 4 * q ^ 32)) := by ring
      _ ≤ _ := by gcongr
  have i0 (x : TorusSite B.N) : Integrable (fun ω => a x ^ 2 * (B.ρ t (B.path H ω t) x ^ 36 + B.ρ s (B.path H ω s) x ^ 36)) P :=
    ((weight_mean_le hI hch ht x).1.add (weight_mean_le hI hch hs x).1).const_mul _
  have h2 : Integrable Q P := (integrable_finsetSum _ fun x _ => i0 x).const_mul _
  have h3 : ∫ ω, Q ω ∂P ≤ (2 * E ^ 2 * B.ε * size B a k) ^ 2 := by
    have h4 : 0 ≤ ∑ x, a x ^ 2 * B.ρ 0 k x ^ 36 := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (Even.pow_nonneg (by decide) _)
    have h5 : ∑ x, a x ^ 2 * ∫ ω, (B.ρ t (B.path H ω t) x ^ 36 + B.ρ s (B.path H ω s) x ^ 36) ∂P ≤ 2 * E * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 36 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [integral_add (weight_mean_le hI hch ht x).1 (weight_mean_le hI hch hs x).1]
      exact (mul_le_mul_of_nonneg_left (add_le_add (weight_mean_le hI hch ht x).2 (weight_mean_le hI hch hs x).2) (sq_nonneg _)).trans_eq (by ring)
    simp only [hQ]
    rw [integral_const_mul, integral_finsetSum _ fun x _ => i0 x]
    simp only [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans ?_
    rw [mul_pow (2 * E ^ 2 * B.ε), size, Real.sq_sqrt h4, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h4
    have h6 : E ^ 3 ≤ E ^ 4 := pow_le_pow_right₀ hI.one_le (by norm_num)
    calc _ = 2 * B.ε ^ 2 * E ^ 3 := by ring
      _ ≤ 2 * B.ε ^ 2 * (2 * E ^ 4) := mul_le_mul_of_nonneg_left (by linarith [pow_pos hE 4]) (by positivity)
      _ = _ := by ring
  have h4 : Integrable (fun ω => X ω ^ 2) P := h2.mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h1 ω)
  have h5 : MemLp X 2 P := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 h4
  refine ⟨h5.integrable one_le_two, ?_⟩
  have h6 := ProbabilityTheory.variance_nonneg X P
  rw [ProbabilityTheory.variance_eq_sub h5] at h6
  have h7 : (∫ ω, X ω ∂P) ^ 2 ≤ (2 * E ^ 2 * B.ε * size B a k) ^ 2 := (sub_nonneg.1 h6).trans ((integral_mono h4 h2 h1).trans h3)
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h7 (mul_nonneg (by positivity) (Real.sqrt_nonneg _)))

/-- The mean of the error at the level `t`. -/
private theorem error_mean_le (a v : B.Fld) (hc : ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Ici 0)) {T : Ω → ℝ → B.Mat} (hT : ∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) 0 (T ω)) {t : ℝ} (ht : t ∈ Icc 0 B.last) :
    |∫ ω, (∑ x, coef B a t (B.path H ω) x * ((B.mat (B.symF t) * T ω t) *ᵥ mean B v) x + ∑ x, v x * a x * rate B t (B.path H ω) x) ∂P| ≤
      E ^ 3 * (2 * E ^ 2 * B.ε * size B a k) * (Real.exp (-(B.α * t)) * grd B v + (6 * √B.ε * grd B v + 8 * B.ε ^ 2 * √(sqNorm v) * B.last)) := by
  have hP : IsProbabilityMeasure P := hch.isProbabilityMeasure
  have hE := one_pos.trans_le hI.one_le
  have hε := hI.ε_pos
  have hr := hI.r_pos
  have hα := LowerKernel.alpha_bounds hε hI.ε_le
  have hl1 := LowerIdentity.one_le_last hε hI.ε_le
  have hD : 0 ≤ grd B v := mul_nonneg hr.le (Real.sqrt_nonneg _)
  set M : ℝ := 2 * E ^ 2 * B.ε * size B a k with hM
  have hM0 : 0 ≤ M := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  set X : ℝ → Ω → ℝ := fun s ω => weightNorm B (coef B a t (B.path H ω)) (B.path H ω) s with hX
  have hXc : ∀ᵐ ω ∂P, ContinuousOn (fun s => X s ω) (Ici 0) := hc.mono fun ω hω => continuousOn_weightNorm hr hω _
  have hXm (s : ℝ) (hs : 0 ≤ s) : Measurable (X s) := measurable_weightNorm hI hch a hs ht.1
  have hX0 (s : ℝ) (ω : Ω) : 0 ≤ X s ω := weightNorm_nonneg _ _ _
  have hXi (s : ℝ) (hs : s ∈ Icc 0 t) : Integrable (fun ω => X s ω ^ (0 + 1)) P ∧ ∫ ω, X s ω ^ (0 + 1) ∂P ≤ M := by
    simp only [zero_add, pow_one]
    exact weightNorm_mean_le hI hch a ⟨hs.1, hs.2.trans ht.2⟩ ht
  obtain ⟨i1, m1⟩ := LowerFree.moment_integral_le (κ := fun s => Real.exp (-(B.α * (t - s)))) ht.1 (by fun_prop) (fun s => (Real.exp_pos _).le) one_pos
    (integral_decay_le (by linarith [hα.1])) hXc hXm hX0 0 hXi
  obtain ⟨i2, m2⟩ := LowerFree.moment_integral_le (κ := fun _ => 1) (K := B.last) ht.1 continuous_const (fun s => zero_le_one) (by linarith)
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]; exact ht.2) hXc hXm hX0 0 hXi
  obtain ⟨i0, m0⟩ := weightNorm_mean_le hI hch a ⟨le_rfl, ht.1.trans ht.2⟩ ht
  simp only [zero_add, pow_one, one_mul] at i1 m1 i2 m2
  set A₁ : ℝ := 6 * √B.ε * grd B v + 4 * B.ε ^ 2 * √(sqNorm v) * t with hA₁
  have hA₁0 : 0 ≤ A₁ := by have := ht.1; positivity
  set A₂ : ℝ := 4 * B.ε ^ 2 * √(sqNorm v) with hA₂
  have hA₂0 : 0 ≤ A₂ := by positivity
  set G : Ω → ℝ := fun ω => E ^ 3 * (Real.exp (-(B.α * t)) * grd B v * X 0 ω + A₁ * (∫ s in (0 : ℝ)..t, Real.exp (-(B.α * (t - s))) * X s ω) + A₂ * ∫ s in (0 : ℝ)..t, X s ω) with hG
  have hGi : Integrable G P := (((i0.const_mul _).add (i1.const_mul _)).add (i2.const_mul _)).const_mul _
  -- the bound along the paths
  have h1 : ∀ᵐ ω ∂P, ‖∑ x, coef B a t (B.path H ω) x * ((B.mat (B.symF t) * T ω t) *ᵥ mean B v) x + ∑ x, v x * a x * rate B t (B.path H ω) x‖ ≤ G ω := by
    filter_upwards [hc, hT] with ω hω hω'
    have h2 := pathwise_le hI hω hω' (coef B a t (B.path H ω)) v ht
    have h3 : ∑ x, v x * a x * rate B t (B.path H ω) x = B.α * ∫ s in (0 : ℝ)..t, ∑ x, coef B a t (B.path H ω) x * (v x * B.responseRow s t (B.path H ω s) x) := by
      have h4 (x : TorusSite B.N) : ContinuousOn (fun s => coef B a t (B.path H ω) x * (v x * B.responseRow s t (B.path H ω s) x)) (Icc 0 t) :=
        continuousOn_const.mul (continuousOn_const.mul (continuousOn_responseRow hε hI.ε_le hr hI.param (hω.mono Icc_subset_Ici_self) t x))
      rw [intervalIntegral.integral_finsetSum fun x _ => (h4 x).intervalIntegrable_of_Icc ht.1, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [rate, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, coef]
      ring
    rw [Real.norm_eq_abs, h3]
    exact h2
  refine (norm_integral_le_of_norm_le hGi h1).trans ?_
  have h2 : ∫ ω, G ω ∂P = E ^ 3 * (Real.exp (-(B.α * t)) * grd B v * ∫ ω, X 0 ω ∂P + A₁ * (∫ ω, (∫ s in (0 : ℝ)..t, Real.exp (-(B.α * (t - s))) * X s ω) ∂P) +
      A₂ * ∫ ω, (∫ s in (0 : ℝ)..t, X s ω) ∂P) := by
    have c0 := i0.const_mul (Real.exp (-(B.α * t)) * grd B v)
    have c1 := i1.const_mul A₁
    have e1 : ∫ ω, (Real.exp (-(B.α * t)) * grd B v * X 0 ω + A₁ * (∫ s in (0 : ℝ)..t, Real.exp (-(B.α * (t - s))) * X s ω) + A₂ * ∫ s in (0 : ℝ)..t, X s ω) ∂P =
        ∫ ω, (Real.exp (-(B.α * t)) * grd B v * X 0 ω + A₁ * (∫ s in (0 : ℝ)..t, Real.exp (-(B.α * (t - s))) * X s ω)) ∂P + ∫ ω, A₂ * (∫ s in (0 : ℝ)..t, X s ω) ∂P :=
      integral_add (c0.add c1) (i2.const_mul _)
    simp only [hG]
    rw [integral_const_mul, e1, integral_add c0 c1, integral_const_mul, integral_const_mul, integral_const_mul]
  have h3 : A₁ ≤ 6 * √B.ε * grd B v + A₂ * B.last := by
    rw [hA₁, hA₂]
    have := mul_le_mul_of_nonneg_left ht.2 hA₂0
    rw [hA₂] at this
    linarith
  have h0 : 0 ≤ Real.exp (-(B.α * t)) * grd B v := by positivity
  rw [h2]
  calc _ ≤ E ^ 3 * (Real.exp (-(B.α * t)) * grd B v * M + A₁ * M + A₂ * (B.last * M)) := by gcongr
    _ = E ^ 3 * M * (Real.exp (-(B.α * t)) * grd B v + (A₁ + A₂ * B.last)) := by ring
    _ ≤ E ^ 3 * M * (Real.exp (-(B.α * t)) * grd B v + (6 * √B.ε * grd B v + 8 * B.ε ^ 2 * √(sqNorm v) * B.last)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
        have h4 : 8 * B.ε ^ 2 * √(sqNorm v) * B.last = A₂ * B.last + A₂ * B.last := by rw [hA₂]; ring
        rw [h4]
        linarith

/-- **Step 1 for one value of `h_0`** (lines 9046–9072). -/
theorem given_le (a v : B.Fld) :
    |v ⬝ᵥ (fun y => ∑ x, a x * B.grad 0 (fun k' => B.psiBar k' x) k y) - ∑ x, v x * a x * ∫ ω, total B (B.path H ω) x ∂P| ≤ 16 * E ^ 5 * (B.ε * size B a k * (grd B v + B.ε * √(sqNorm v))) := by
  have hE := one_pos.trans_le hI.one_le
  have hε := hI.ε_pos
  have hr := hI.r_pos
  have hα := LowerKernel.alpha_bounds hε hI.ε_le
  have hl1 := LowerIdentity.one_le_last hε hI.ε_le
  have hl : 0 ≤ B.last := by linarith
  have hD : 0 ≤ grd B v := mul_nonneg hr.le (Real.sqrt_nonneg _)
  obtain ⟨_, -, hrep⟩ := LowerFree.exists_representation hε hI.ε_le hI.param hr hch
  have hc : ∀ᵐ ω ∂P, ContinuousOn (B.path H ω) (Ici 0) := hrep.mono fun ω hω => hω.1
  -- the tangent flow
  obtain ⟨T, hT⟩ : ∃ T : Ω → ℝ → B.Mat, ∀ ω, ContinuousOn (B.path H ω) (Ici 0) → B.IsTangentFlow (B.path H ω) 0 (T ω) := by
    classical
    refine ⟨fun ω => if h : ContinuousOn (B.path H ω) (Ici 0) then ((tangentFlow B hε.le hI.ε_le hI.param hr 0).1 _ h).choose else 0, fun ω h => ?_⟩
    simp only [dite_eq_left h]
    exact ((tangentFlow B hε.le hI.ε_le hI.param hr 0).1 _ h).choose_spec.1
  have hT' : ∀ᵐ ω ∂P, B.IsTangentFlow (B.path H ω) 0 (T ω) := hc.mono hT
  obtain ⟨g1, g2, g3⟩ := gradient_formula hε hI.ε_le hr hI.param hch hT' a v
  have ht (x : TorusSite B.N) := chain_total hε hI.ε_le hr hI.param hch x
  set e₁ : ℝ → ℝ := fun t => ∫ ω, ∑ x, a x * (B.σ t * B.u t (B.path H ω t) x ^ 2) * ((B.mat (B.symF t) * T ω t) *ᵥ mean B v) x ∂P with he₁
  set e₂ : ℝ → ℝ := fun t => ∑ x, v x * a x * ∫ ω, rate B t (B.path H ω) x ∂P with he₂
  have i2 : IntervalIntegrable e₂ volume 0 B.last := by
    have h1 := IntervalIntegrable.sum Finset.univ fun x _ => (ht x).2.1.const_mul (v x * a x)
    exact h1.congr fun t _ => Finset.sum_apply _ _ _
  have h1 : ∑ x, v x * a x * ∫ ω, total B (B.path H ω) x ∂P = ∫ t in (0 : ℝ)..B.last, e₂ t := by
    rw [intervalIntegral.integral_finsetSum fun x _ => (ht x).2.1.const_mul _]
    refine sum_congr rfl fun x _ => ?_
    rw [(ht x).2.2.2, intervalIntegral.integral_const_mul]
  have h2 : v ⬝ᵥ (fun y => ∑ x, a x * B.grad 0 (fun k' => B.psiBar k' x) k y) - ∑ x, v x * a x * ∫ ω, total B (B.path H ω) x ∂P = -∫ t in (0 : ℝ)..B.last, (e₁ t + e₂ t) := by
    rw [g3, h1, intervalIntegral.integral_add g2 i2]
    ring
  set M : ℝ := E ^ 3 * (2 * E ^ 2 * B.ε * size B a k) with hM
  have hs0 : 0 ≤ size B a k := Real.sqrt_nonneg _
  have hM0 : 0 ≤ M := by positivity
  set A : ℝ := 6 * √B.ε * grd B v + 8 * B.ε ^ 2 * √(sqNorm v) * B.last with hA
  have h3 (t : ℝ) (htm : t ∈ Icc 0 B.last) : |e₁ t + e₂ t| ≤ M * (Real.exp (-(B.α * t)) * grd B v + A) := by
    have h4 := error_mean_le hI hch a v hc hT' htm
    have h5 : ∫ ω, (∑ x, coef B a t (B.path H ω) x * ((B.mat (B.symF t) * T ω t) *ᵥ mean B v) x + ∑ x, v x * a x * rate B t (B.path H ω) x) ∂P = e₁ t + e₂ t := by
      have h6 := integral_finsetSum (μ := P) univ (f := fun x ω => v x * a x * rate B t (B.path H ω) x) fun x _ => ((ht x).1 t htm).const_mul _
      simp only [integral_const_mul] at h6
      change _ = e₁ t + ∑ x, v x * a x * ∫ ω, rate B t (B.path H ω) x ∂P
      rw [← h6]
      exact integral_add (g1 t htm) (integrable_finsetSum _ fun x _ => ((ht x).1 t htm).const_mul _)
    rwa [h5] at h4
  have h4 : ∫ t in (0 : ℝ)..B.last, Real.exp (-(B.α * t)) ≤ 1 := by
    have h5 := integral_decay_le (a := B.α) (t := B.last) (by linarith [hα.1])
    rw [intervalIntegral.integral_comp_sub_left (fun s => Real.exp (-(B.α * s)))] at h5
    simpa using h5
  have h5 : |∫ t in (0 : ℝ)..B.last, (e₁ t + e₂ t)| ≤ M * (grd B v + A * B.last) := by
    have c1 : IntervalIntegrable (fun t => Real.exp (-(B.α * t)) * grd B v) volume 0 B.last := (by fun_prop : Continuous fun t => Real.exp (-(B.α * t)) * grd B v).intervalIntegrable _ _
    refine (intervalIntegral.norm_integral_le_of_norm_le (E := ℝ) (μ := volume) hl (.of_forall fun t ht => h3 t (Ioc_subset_Icc_self ht)) ((c1.add intervalIntegrable_const).const_mul M)).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add c1 intervalIntegrable_const, intervalIntegral.integral_mul_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left hD h4) (mul_comm _ _).le) hM0
  -- the numbers
  have h6 := sqrt_mul_last_le (B := B) hε
  have h7 : B.ε * B.last ^ 2 ≤ 1 := by
    have h8 : (√B.ε * B.last) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h6
    rwa [mul_pow, Real.sq_sqrt hε.le] at h8
  have h8 : A * B.last ≤ 6 * grd B v + 8 * (B.ε * √(sqNorm v)) := by
    have h9 := mul_le_mul_of_nonneg_left h6 hD
    have h10 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ B.ε * √(sqNorm v) by positivity)
    calc _ = 6 * (grd B v * (√B.ε * B.last)) + 8 * (B.ε * √(sqNorm v) * (B.ε * B.last ^ 2)) := by rw [hA]; ring
      _ ≤ _ := by linarith
  rw [h2, abs_neg]
  refine h5.trans ?_
  have h9 : 0 ≤ B.ε * √(sqNorm v) := by positivity
  calc _ ≤ M * (8 * (grd B v + B.ε * √(sqNorm v))) := mul_le_mul_of_nonneg_left (by linarith) hM0
    _ = _ := by rw [hM]; ring

end Chain

end Phi44Eps.Proofs.LowerReduction
