module

public import Phi44Eps.Proofs.S20.Step.Path
import Phi44Eps.Proofs.S20.Derivatives.SquareTerm
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Step.Sums
import Phi44Eps.Proofs.S20.Step.Tools
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Transfer
import Phi44Eps.Proofs.S20.Weights.Truncated
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Sums with the kernels `k_t` and `l_0`

Paper `paper/phi44eps.tex`, Steps 3 to 5 of the proof of Proposition 20.4 (lines 9295–9335): "The Cauchy–Schwarz inequality with the kernels `|k_t|` and `l_0`". `three_le` bounds the weights at three levels, `time_conv` is the bound for a sum
with `∂ψ` or its lattice gradient, and `dpsi_sum`, `ddpsi_sum` are the bounds for the sums with `∂ψ̄` and `∂∂ψ̄`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerStep

open LowerIdentity LowerKernel MovingWeights

variable {B : LowerBlock} {S : StaticConstants} {G : GoodTorusConstants} {c C R E : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Q : Ω → Pth B}

theorem rho_nonneg (hr : 0 < B.r₀) (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : 0 ≤ B.ρ t k x := zero_le_one.trans (one_le_rho hr t k x)

theorem len_zero : B.len 0 = B.r₀ := by simp [LowerBlock.len]

/-- `ρ_0(y) ≤ ρ_0(x) (1 + |x-y|/r_t)`. -/
theorem rho_move (hr : 0 < B.r₀) {t : ℝ} (ht : 0 ≤ t) (k : B.Fld) (x y : TorusSite B.N) : B.ρ 0 k y ≤ B.ρ 0 k x * wt (B.len t) (x - y) := by
  rw [wt_sub_comm]
  exact (slowlyVarying_rho hr (B.len_pos hr t) (len_anti hr ht) k).le y x

theorem rho_pow_mono (hr : 0 < B.r₀) (k : B.Fld) (x : TorusSite B.N) {m n : ℕ} (h : m ≤ n) : B.ρ 0 k x ^ m ≤ B.ρ 0 k x ^ n := pow_le_pow_right₀ (one_le_rho hr 0 k x) h

private theorem young {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) : u * v ≤ 1 / 2 * (b / a * u ^ 2) + 1 / 2 * (a / b * v ^ 2) := by
  have e : 1 / 2 * (b / a * u ^ 2) + 1 / 2 * (a / b * v ^ 2) - u * v = (b * u - a * v) ^ 2 / (2 * a * b) := by field_simp; ring
  have := div_nonneg (sq_nonneg (b * u - a * v)) (by positivity : 0 ≤ 2 * a * b)
  linarith

/-- The weights at the levels `t` and `K-1` with a factor that depends on `h_0`. -/
theorem three_le (M : Model B P Q) (hD : Data B E) (hr : 0 < B.r₀) {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) {f : B.Fld → ℝ} (hf : Measurable f) (hf0 : ∀ k, 0 ≤ f k) (x y : TorusSite B.N) :
    ∫⁻ ω, ENNReal.ofReal (f (traj (Q ω) 0) * B.ρ t (traj (Q ω) t) x ^ 4 * B.ρ B.last (traj (Q ω) B.last) y) ∂P ≤ ∫⁻ k, ENNReal.ofReal (E * (f k * B.ρ 0 k x ^ 4 * B.ρ 0 k y)) ∂B.obsLaw 0 := by
  have hE := hD.one_le
  have hl : 0 ≤ B.last := ht.1.trans ht.2
  have hp (k : B.Fld) (z : TorusSite B.N) : 0 < B.ρ 0 k z := one_pos.trans_le (one_le_rho hr 0 k z)
  have hm (z : TorusSite B.N) := measurable_rho B 0 z
  let f1 : B.Fld → ℝ := fun k => 1 / 2 * (f k * (B.ρ 0 k y / B.ρ 0 k x ^ 4))
  let f2 : B.Fld → ℝ := fun k => 1 / 2 * (f k * (B.ρ 0 k x ^ 4 / B.ρ 0 k y))
  have h1m : Measurable f1 := (hf.mul ((hm y).div ((hm x).pow_const 4))).const_mul _
  have h2m : Measurable f2 := (hf.mul (((hm x).pow_const 4).div (hm y))).const_mul _
  have h10 (k : B.Fld) : 0 ≤ f1 k := by have := hp k y; have := hp k x; have := hf0 k; positivity
  have h20 (k : B.Fld) : 0 ≤ f2 k := by have := hp k y; have := hp k x; have := hf0 k; positivity
  have a1 := two_le M hD hr (m := 8) le_rfl le_rfl ht.1 ht.2 h1m h10 x
  have a2 := two_le M hD hr (m := 2) (by norm_num) le_rfl hl le_rfl h2m h20 y
  have m1 : Measurable fun ω => ENNReal.ofReal (f1 (traj (Q ω) 0) * B.ρ t (traj (Q ω) t) x ^ 8) :=
    ((h1m.comp ((continuous_traj_at 0).measurable.comp M.meas)).mul (((measurable_rho B t x).comp ((continuous_traj_at t).measurable.comp M.meas)).pow_const 8)).ennreal_ofReal
  have m2 : Measurable fun k => ENNReal.ofReal (E * (f1 k * B.ρ 0 k x ^ 8)) := ((h1m.mul ((hm x).pow_const 8)).const_mul E).ennreal_ofReal
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (f1 (traj (Q ω) 0) * B.ρ t (traj (Q ω) t) x ^ 8) + ENNReal.ofReal (f2 (traj (Q ω) 0) * B.ρ B.last (traj (Q ω) B.last) y ^ 2)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_add (mul_nonneg (h10 _) (pow_nonneg (rho_nonneg hr _ _ _) _)) (mul_nonneg (h20 _) (pow_nonneg (rho_nonneg hr _ _ _) _))]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := mul_le_mul_of_nonneg_left (young (u := B.ρ t (traj (Q ω) t) x ^ 4) (v := B.ρ B.last (traj (Q ω) B.last) y) (pow_pos (hp (traj (Q ω) 0) x) 4) (hp (traj (Q ω) 0) y)) (hf0 (traj (Q ω) 0))
        refine le_trans (le_of_eq (by ring)) (h.trans (le_of_eq ?_))
        simp only [f1, f2]
        ring
    _ ≤ ∫⁻ k, ENNReal.ofReal (E * (f1 k * B.ρ 0 k x ^ 8)) ∂B.obsLaw 0 + ∫⁻ k, ENNReal.ofReal (E * (f2 k * B.ρ 0 k y ^ 2)) ∂B.obsLaw 0 := by
        rw [lintegral_add_left m1]
        exact add_le_add a1 a2
    _ = _ := by
        rw [← lintegral_add_left m2]
        refine lintegral_congr fun k => ?_
        have p1 := hp k x
        have p2 := hp k y
        have p3 := pow_pos p1 8
        rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (mul_nonneg (h10 k) p3.le)) (mul_nonneg (by linarith) (mul_nonneg (h20 k) (sq_nonneg _)))]
        congr 1
        simp only [f1, f2]
        field_simp
        ring

private theorem sum_ofReal {ι : Type*} (s : Finset ι) {f : ι → ℝ} (h : ∀ i ∈ s, 0 ≤ f i) : ENNReal.ofReal (∑ i ∈ s, f i) = ∑ i ∈ s, ENNReal.ofReal (f i) := ENNReal.ofReal_sum_of_nonneg h

/-- The bound for one level. -/
private theorem level_le (hD : Data B E) {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) (a k : B.Fld) {q W : B.Fld} (hW : ∀ x, 0 ≤ W x) {g : ℝ}
    (hq : ∑ z, |q z| ≤ E * g) :
    ∑ x', W x' * (∑ x, a x * (B.σ t * B.u t k x ^ 2) * q (x - x')) ^ 2 ≤ E ^ 3 * B.ε ^ 2 * g * ∑ x', ∑ x, |q (x - x')| * (a x ^ 2 * B.ρ t k x ^ 4 * W x') := by
  have hE := hD.one_le
  have hs := hD.sigma_nonneg t ht
  rw [mul_sum]
  refine sum_le_sum fun x' _ => ?_
  have h1 := sq_sum_le univ (fun x => a x * (B.σ t * B.u t k x ^ 2)) (fun x => |q (x - x')|) (fun x => a x * (B.σ t * B.u t k x ^ 2) * q (x - x')) (fun _ _ => abs_nonneg _)
    (fun x _ => (abs_mul _ _).le)
  rw [sum_sub_right (fun z => |q z|) x'] at h1
  have h2 (x : TorusSite B.N) : (a x * (B.σ t * B.u t k x ^ 2)) ^ 2 * |q (x - x')| ≤ E ^ 2 * B.ε ^ 2 * (|q (x - x')| * (a x ^ 2 * B.ρ t k x ^ 4)) := by
    have h3 := pow_le_pow_left₀ (mul_nonneg hs (sq_nonneg _)) (hD.square t ht k x) 2
    calc _ = a x ^ 2 * |q (x - x')| * (B.σ t * B.u t k x ^ 2) ^ 2 := by ring
      _ ≤ a x ^ 2 * |q (x - x')| * (E * B.ε * B.ρ t k x ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have h0 : 0 ≤ ∑ x, (a x * (B.σ t * B.u t k x ^ 2)) ^ 2 * |q (x - x')| := sum_nonneg fun _ _ => by positivity
  calc _ ≤ W x' * (E * g * ∑ x, E ^ 2 * B.ε ^ 2 * (|q (x - x')| * (a x ^ 2 * B.ρ t k x ^ 4))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul hq (sum_le_sum fun x _ => h2 x) h0 ((sum_nonneg fun _ _ => abs_nonneg _).trans hq))) (hW x')
    _ = _ := by
        rw [← mul_sum, mul_sum, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        ring

/-- **The bound for a sum with a kernel of the block**: Minkowski's inequality in `t` and the Cauchy–Schwarz inequality with the kernel. `W` is the weight of the point `x'`, and `v` is the factor that is lost when it is moved to `x`. -/
theorem time_conv (M : Model B P Q) (hF : Facts S G c C B R) (hD : Data B E) {ι : Type*} [Fintype ι] {a : ι → B.Fld → B.Fld} (ha : ∀ i x, Continuous fun k => a i k x)
    {W : ι → Pth B → B.Fld} (hWm : ∀ i x, Measurable fun q => W i q x) (hW0 : ∀ i q x, 0 ≤ W i q x) {q : ι → ℝ → B.Fld} (hqc : ∀ i z, Continuous fun t => q i t z) {v : ℝ → B.Fld}
    (hv0 : ∀ t z, 0 ≤ v t z) {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 < g t) (hq1 : ∀ i, ∀ t ∈ Set.Icc 0 B.last, ∑ z, |q i t z| ≤ E * g t)
    (hq2 : ∀ i, ∀ t ∈ Set.Icc 0 B.last, ∑ z, |q i t z| * v t z ≤ E * g t) {D : ℝ} (hD0 : 0 < D) {m : ι → TorusSite B.N → ℝ≥0∞} (hm : ∑ i, ∑ x, m i x ≤ ENNReal.ofReal D)
    (h : ∀ t ∈ Set.Icc 0 B.last, ∀ i x x', ∫⁻ ω, ENNReal.ofReal (a i (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4 * W i (Q ω) x') ∂P ≤ ENNReal.ofReal (v t (x - x')) * m i x) :
    ∫⁻ ω, ENNReal.ofReal (∑ i, ∑ x', W i (Q ω) x' * (∫ t in (0 : ℝ)..B.last, ∑ x, a i (traj (Q ω) 0) x * (B.σ t * B.u t (traj (Q ω) t) x ^ 2) * q i t (x - x')) ^ 2) ∂P ≤
      ENNReal.ofReal ((∫ t in (0 : ℝ)..B.last, E ^ 2 * B.ε * √D * g t) ^ 2) := by
  have hε := hF.ε_pos
  have hε1 := hF.ε_le
  have hr := hF.r_pos
  have hE := hD.one_le
  have hP := M.prob
  have hc (i : ι) (x' : TorusSite B.N) : Continuous (Function.uncurry fun (t : ℝ) (p : Pth B) => ∑ x, a i (traj p 0) x * (B.σ t * B.u t (traj p t) x ^ 2) * q i t (x - x')) := by
    refine continuous_finsetSum _ fun x _ => ?_
    refine (((ha i x).comp ((continuous_traj_at 0).comp continuous_snd)).mul (((continuous_sigma hε hr).comp continuous_fst).mul ?_)).mul ((hqc i _).comp continuous_fst)
    exact ((continuous_u hε hε1 hr x).comp (continuous_fst.prodMk continuous_traj)).pow 2
  have key := minkowski (P := P) (Q := Q) M.meas (W := fun (p : ι × TorusSite B.N) q => W p.1 q p.2) (fun p => hWm p.1 p.2) (fun p q => hW0 p.1 q p.2)
    (f := fun p t y => ∑ x, a p.1 (traj y 0) x * (B.σ t * B.u t (traj y t) x ^ 2) * q p.1 t (x - p.2)) (fun p => hc p.1 p.2) (one_pos.trans_le (one_le_last (B := B) hε hε1))
    (κ := fun t => E ^ 2 * B.ε * √D * g t) (continuous_const.mul hg) (fun t => by have := hg0 t; have := Real.sqrt_pos.2 hD0; positivity) ?_
  · simpa only [Fintype.sum_prod_type] using key
  intro t ht
  simp only [Fintype.sum_prod_type]
  have hgt := hg0 t
  have hmt (s : ℝ) : Measurable fun ω => traj (Q ω) s := (continuous_traj_at s).measurable.comp M.meas
  have hnn (i : ι) (x x' : TorusSite B.N) (ω : Ω) : 0 ≤ a i (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4 * W i (Q ω) x' :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr _ _ _) _)) (hW0 _ _ _)
  have hmm (i : ι) (x x' : TorusSite B.N) : Measurable fun ω => ENNReal.ofReal (|q i t (x - x')| * (a i (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4 * W i (Q ω) x')) :=
    ((((((ha i x).measurable.comp (hmt 0)).pow_const 2).mul (((measurable_rho B t x).comp (hmt t)).pow_const 4)).mul ((hWm i x').comp M.meas)).const_mul _).ennreal_ofReal
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (E ^ 3 * B.ε ^ 2 * g t) * ∑ i, ∑ x', ∑ x, ENNReal.ofReal (|q i t (x - x')| * (a i (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4 * W i (Q ω) x')) ∂P := by
        refine lintegral_mono fun ω => ?_
        beta_reduce
        have e : ∑ i, ∑ x', ∑ x, ENNReal.ofReal (|q i t (x - x')| * (a i (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4 * W i (Q ω) x')) =
            ENNReal.ofReal (∑ i, ∑ x', ∑ x, |q i t (x - x')| * (a i (traj (Q ω) 0) x ^ 2 * B.ρ t (traj (Q ω) t) x ^ 4 * W i (Q ω) x')) := by
          rw [sum_ofReal _ fun i _ => sum_nonneg fun x' _ => sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (hnn i x x' ω)]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_ofReal _ fun x' _ => sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (hnn i x x' ω)]
          exact sum_congr rfl fun x' _ => (sum_ofReal _ fun x _ => mul_nonneg (abs_nonneg _) (hnn i x x' ω)).symm
        rw [e, ← ENNReal.ofReal_mul (by positivity), mul_sum]
        exact ENNReal.ofReal_le_ofReal (sum_le_sum fun i _ => level_le hD ht (a i (traj (Q ω) 0)) (traj (Q ω) t) (hW0 i (Q ω)) (hq1 i t ht))
    _ ≤ ENNReal.ofReal (E ^ 3 * B.ε ^ 2 * g t) * ∑ i, ∑ x, ENNReal.ofReal (E * g t) * m i x := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right ?_ _
        rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun x' _ => Finset.measurable_fun_sum _ fun x _ => hmm i x x']
        refine sum_le_sum fun i _ => ?_
        rw [lintegral_finsetSum _ fun x' _ => Finset.measurable_fun_sum _ fun x _ => hmm i x x']
        simp only [lintegral_finsetSum _ fun x _ => hmm i x _]
        rw [sum_comm]
        refine sum_le_sum fun x _ => ?_
        calc _ ≤ ∑ x', ENNReal.ofReal (|q i t (x - x')| * v t (x - x')) * m i x := by
              refine sum_le_sum fun x' _ => ?_
              simp only [ENNReal.ofReal_mul (abs_nonneg _)]
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_assoc]
              exact mul_le_mul_right (h t ht i x x') _
          _ = ENNReal.ofReal (∑ z, |q i t z| * v t z) * m i x := by
              rw [← sum_mul, ← sum_ofReal _ fun x' _ => mul_nonneg (abs_nonneg _) (hv0 t _), sum_sub_left (fun z => |q i t z| * v t z) x]
          _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (hq2 i t ht)) _
    _ ≤ ENNReal.ofReal (E ^ 3 * B.ε ^ 2 * g t) * (ENNReal.ofReal (E * g t) * ENNReal.ofReal D) := by
        refine mul_le_mul_right ?_ _
        simp only [← mul_sum]
        exact mul_le_mul_right hm _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h1 := Real.sq_sqrt hD0.le
        calc _ = (E ^ 2 * B.ε * g t) ^ 2 * D := by ring
          _ = (E ^ 2 * B.ε * g t) ^ 2 * √D ^ 2 := by rw [h1]
          _ = _ := by ring

/-- (e.lower.dpsi): the sums with `∂ψ̄`. -/
theorem dpsi_sum (hF : Facts S G c C B R) (hD : Data B E) (hr1 : 1 ≤ B.r₀) (k a : B.Fld) {W V : B.Fld} (hW : ∀ x', 0 ≤ W x') (hWV : ∀ x x', W x' ≤ V x * wt B.r₀ (x - x')) :
    ∑ x', W x' * (∑ x, a x * B.grad 0 (fun k' => B.psiBar k' x) k x') ^ 2 ≤ 2744 ^ 2 * (E * B.ε * B.K) ^ 2 * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 4 * V x := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hl := sum_lZero_le (B := B) hε hF.ε_le hr1
  have hl0 := lZero_nonneg (B := B) hr
  have hl1 : ∑ z, B.lZero z ≤ 2744 := (sum_le_sum fun z _ => le_mul_of_one_le_right (hl0 z) (one_le_wt hr z)).trans hl
  have h0 : 0 ≤ E * B.ε * B.K := by have := hD.one_le; positivity
  have h1 (x' : TorusSite B.N) : (∑ x, a x * B.grad 0 (fun k' => B.psiBar k' x) k x') ^ 2 ≤ 2744 * ∑ x, (E * B.ε * B.K) ^ 2 * (a x ^ 2 * B.ρ 0 k x ^ 4 * B.lZero (x - x')) := by
    refine (sq_sum_le univ (fun x => a x * (E * B.ε * B.K * B.ρ 0 k x ^ 2)) (fun x => B.lZero (x - x')) _ (fun x _ => hl0 _) fun x _ => ?_).trans ?_
    · rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hD.dpsi x k x') (abs_nonneg _)
    · rw [sum_sub_right B.lZero x']
      refine (mul_le_mul_of_nonneg_right hl1 (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hl0 _))).trans_eq ?_
      congr 1
      exact sum_congr rfl fun x _ => by ring
  have hV (x : TorusSite B.N) : 0 ≤ V x := by
    have := (hW x).trans (hWV x x)
    exact nonneg_of_mul_nonneg_left this (wt_pos hr _)
  calc _ ≤ ∑ x', W x' * (2744 * ∑ x, (E * B.ε * B.K) ^ 2 * (a x ^ 2 * B.ρ 0 k x ^ 4 * B.lZero (x - x'))) := sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (h1 x') (hW x')
    _ = ∑ x, ∑ x', 2744 * (E * B.ε * B.K) ^ 2 * (a x ^ 2 * B.ρ 0 k x ^ 4) * (B.lZero (x - x') * W x') := by
        rw [sum_comm]
        refine sum_congr rfl fun x' _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, 2744 * (E * B.ε * B.K) ^ 2 * (a x ^ 2 * B.ρ 0 k x ^ 4) * (2744 * V x) := by
        refine sum_le_sum fun x _ => ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by have := pow_nonneg (rho_nonneg hr 0 k x) 4; positivity)
        calc _ ≤ ∑ x', B.lZero (x - x') * (V x * wt B.r₀ (x - x')) := sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (hWV x x') (hl0 _)
          _ = V x * ∑ x', B.lZero (x - x') * wt B.r₀ (x - x') := by
              rw [mul_sum]
              exact sum_congr rfl fun _ _ => by ring
          _ ≤ V x * 2744 := by
              rw [sum_sub_left (fun z => B.lZero z * wt B.r₀ z) x]
              exact mul_le_mul_of_nonneg_left hl (hV x)
          _ = _ := mul_comm _ _
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring

/-- (e.lower.ddpsi): the sum with `∂∂ψ̄`. -/
theorem ddpsi_sum (hF : Facts S G c C B R) (hD : Data B E) (hr1 : 1 ≤ B.r₀) (k a : B.Fld) :
    ∑ x', ∑ y, wt B.r₀ (x' - y) * (∑ x, a x * B.gradTwo (fun k' => B.psiBar k' x) k y x') ^ 2 ≤ 2744 ^ 3 * E ^ 3 * B.ε ^ 2 * B.K ^ 2 * B.d 0 * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 4 := by
  have hε := hF.ε_pos
  have hr := hF.r_pos
  have hE := hD.one_le
  have hl := sum_lZero_le (B := B) hε hF.ε_le hr1
  have hl0 := lZero_nonneg (B := B) hr
  have hl1 : ∑ z, B.lZero z ≤ 2744 := (sum_le_sum fun z _ => le_mul_of_one_le_right (hl0 z) (one_le_wt hr z)).trans hl
  set T := E * B.ε * B.K * B.r₀ ^ ((3 - B.α) / 2) with hT
  have hT0 : 0 ≤ T := by have := Real.rpow_nonneg hr.le ((3 - B.α) / 2); positivity
  have hT2 : T ^ 2 * (B.r₀ ^ 3)⁻¹ ≤ E ^ 3 * B.ε ^ 2 * B.K ^ 2 * B.d 0 := by
    have e1 : (B.r₀ ^ ((3 - B.α) / 2)) ^ 2 * (B.r₀ ^ 3)⁻¹ = (B.r₀ ^ B.α)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, ← Real.rpow_neg hr.le]
      congr 1
      push_cast
      ring
    have e2 : (B.r₀ ^ B.α)⁻¹ ≤ E * B.d 0 := by
      have h := hD.inv_mass 0
      rw [len_zero] at h
      have hd := hF.d_pos 0
      have ha := Real.rpow_pos_of_pos hr B.α
      rw [inv_le_iff_one_le_mul₀ ha]
      rw [inv_le_iff_one_le_mul₀ hd] at h
      linarith
    calc _ = (E * B.ε * B.K) ^ 2 * ((B.r₀ ^ ((3 - B.α) / 2)) ^ 2 * (B.r₀ ^ 3)⁻¹) := by rw [hT]; ring
      _ ≤ (E * B.ε * B.K) ^ 2 * (E * B.d 0) := by rw [e1]; exact mul_le_mul_of_nonneg_left e2 (sq_nonneg _)
      _ = _ := by ring
  have h1 (x' y : TorusSite B.N) : (∑ x, a x * B.gradTwo (fun k' => B.psiBar k' x) k y x') ^ 2 ≤
      2744 * (T ^ 2 * (B.r₀ ^ 3)⁻¹) * ∑ x, a x ^ 2 * B.ρ 0 k x ^ 4 * (B.lZero (x - y) * B.lZero (x - x')) := by
    refine (sq_sum_le univ (fun x => a x * (T * B.ρ 0 k x ^ 2 * B.lZero (x - y))) (fun x => B.lZero (x - x')) _ (fun x _ => hl0 _) fun x _ => ?_).trans ?_
    · rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hT0 (sq_nonneg _)) (hl0 _)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hD.ddpsi x k y x') (abs_nonneg _)
    · rw [sum_sub_right B.lZero x', mul_assoc 2744, mul_sum univ _ (T ^ 2 * (B.r₀ ^ 3)⁻¹)]
      refine mul_le_mul hl1 (sum_le_sum fun x _ => ?_) (sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hl0 _)) (by norm_num)
      have h2 : B.lZero (x - y) ^ 2 ≤ (B.r₀ ^ 3)⁻¹ * B.lZero (x - y) := by rw [sq]; exact mul_le_mul_of_nonneg_right (lZero_le hε hr _) (hl0 _)
      calc _ = T ^ 2 * (a x ^ 2 * B.ρ 0 k x ^ 4) * B.lZero (x - x') * B.lZero (x - y) ^ 2 := by ring
        _ ≤ T ^ 2 * (a x ^ 2 * B.ρ 0 k x ^ 4) * B.lZero (x - x') * ((B.r₀ ^ 3)⁻¹ * B.lZero (x - y)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr 0 k x) 4))) (hl0 _))
        _ = _ := by ring
  have h3 (x : TorusSite B.N) : ∑ x', ∑ y, wt B.r₀ (x' - y) * (B.lZero (x - y) * B.lZero (x - x')) ≤ 2744 ^ 2 := by
    calc _ ≤ ∑ x', ∑ y, (B.lZero (x - x') * wt B.r₀ (x - x')) * (B.lZero (x - y) * wt B.r₀ (x - y)) := by
          refine sum_le_sum fun x' _ => sum_le_sum fun y _ => ?_
          have h4 : wt B.r₀ (x' - y) ≤ wt B.r₀ (x - x') * wt B.r₀ (x - y) := by
            rw [wt_sub_comm B.r₀ x x']
            refine le_of_eq_of_le ?_ (wt_add_le hr (x' - x) (x - y))
            rw [sub_add_sub_cancel]
          refine (mul_le_mul_of_nonneg_right h4 (mul_nonneg (hl0 _) (hl0 _))).trans_eq ?_
          ring
      _ = (∑ z, B.lZero z * wt B.r₀ z) ^ 2 := by
          simp only [← mul_sum]
          rw [← sum_mul, sum_sub_left (fun z => B.lZero z * wt B.r₀ z) x, sq]
      _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun z _ => mul_nonneg (hl0 z) (wt_pos hr z).le) hl 2
  have hi0 : 0 ≤ T ^ 2 * (B.r₀ ^ 3)⁻¹ := by positivity
  calc _ ≤ ∑ x', ∑ y, ∑ x, 2744 * (T ^ 2 * (B.r₀ ^ 3)⁻¹) * (a x ^ 2 * B.ρ 0 k x ^ 4) * (wt B.r₀ (x' - y) * (B.lZero (x - y) * B.lZero (x - x'))) := by
        refine sum_le_sum fun x' _ => sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left (h1 x' y) (wt_pos hr _).le).trans_eq ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = ∑ x, 2744 * (T ^ 2 * (B.r₀ ^ 3)⁻¹) * (a x ^ 2 * B.ρ 0 k x ^ 4) * ∑ x', ∑ y, wt B.r₀ (x' - y) * (B.lZero (x - y) * B.lZero (x - x')) := by
        rw [sum_congr rfl fun x' _ => sum_comm, sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ x, 2744 * (E ^ 3 * B.ε ^ 2 * B.K ^ 2 * B.d 0) * (a x ^ 2 * B.ρ 0 k x ^ 4) * 2744 ^ 2 := by
        refine sum_le_sum fun x _ => ?_
        have h5 : 0 ≤ a x ^ 2 * B.ρ 0 k x ^ 4 := mul_nonneg (sq_nonneg _) (pow_nonneg (rho_nonneg hr 0 k x) 4)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2 (by norm_num)) h5) (h3 x)
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (wt_pos hr _).le (mul_nonneg (hl0 _) (hl0 _))) (mul_nonneg (mul_nonneg (by norm_num) (hi0.trans hT2)) h5)
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring

end Phi44Eps.Proofs.LowerStep
