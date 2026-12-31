module

public import Phi44Eps.Statements.S20.DerivativeStatements
import Phi44Eps.Proofs.Foundations.RiemannSums.Zone
import Phi44Eps.Proofs.S20.Constants.Continuity
import Phi44Eps.Proofs.S20.Free.Pathwise
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Smoothing.Translation
import Phi44Eps.Proofs.S20.Tangent.Expansion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The term `𝒴` along one path

Paper `paper/phi44eps.tex`, e.lower.MR, line 9276. `𝒴 = -∫ Y_t dt` with `Y_t = k_t (w̄ σ_t u_t²)`. The operators `k_t` and `k_{t'}` have a product different from zero only for `|t-t'| ≤ log(2Ξ)`, by the cutoffs in the symbol. So
`|𝒴|² ≤ 2 log(2Ξ) ∫ |Y_t|² dt` (`sq_integral_le`), and `|Y_t|² ≤ Ξ^C ε² ∑ₓ w̄(x)² ρ_t(x)⁴`. This replaces Lemmas 20.10 and 20.12 in the proof of the bound for `𝒴`.
-/

public section

open MeasureTheory Finset
open scoped Matrix

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerIdentity LowerTangent LowerKernel

/-! ### Almost orthogonal levels -/

/-- The integral over the pairs of levels at the distance at most `lam`. -/
private theorem integral_band_le {T lam : ℝ} (hlam : 0 ≤ lam) {N : ℝ → ℝ} (hN0 : ∀ t, 0 ≤ N t) (hN : Integrable N (volume.restrict (Set.Ioc 0 T))) :
    Integrable (fun p : ℝ × ℝ => (if |p.1 - p.2| ≤ lam then (1 : ℝ) else 0) * N p.1) ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) ∧
    ∫ p : ℝ × ℝ, (if |p.1 - p.2| ≤ lam then (1 : ℝ) else 0) * N p.1 ∂((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) ≤ 2 * lam * ∫ t in Set.Ioc 0 T, N t := by
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1 - p.2| ≤ lam} := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hm : Measurable fun p : ℝ × ℝ => if |p.1 - p.2| ≤ lam then (1 : ℝ) else 0 := Measurable.ite hS measurable_const measurable_const
  have hi : Integrable (fun p : ℝ × ℝ => (if |p.1 - p.2| ≤ lam then (1 : ℝ) else 0) * N p.1) ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) := by
    refine (hN.comp_fst (volume.restrict (Set.Ioc 0 T))).bdd_mul (c := 1) hm.aestronglyMeasurable (.of_forall fun p => ?_)
    split_ifs <;> simp
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi, ← integral_const_mul]
  refine integral_mono hi.integral_prod_left (hN.const_mul _) fun t => ?_
  change ∫ s in Set.Ioc 0 T, (if |t - s| ≤ lam then (1 : ℝ) else 0) * N t ≤ 2 * lam * N t
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (hN0 t)
  have e : (fun s : ℝ => if |t - s| ≤ lam then (1 : ℝ) else 0) = (Set.Icc (t - lam) (t + lam)).indicator fun _ => 1 := by
    funext s
    simp only [Set.indicator_apply, Set.mem_Icc]
    refine if_congr ?_ rfl rfl
    rw [abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [e, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply measurableSet_Icc]
  refine (measureReal_mono Set.inter_subset_left (by simp)).trans_eq ?_
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

/-- **The square of an integral of almost orthogonal vectors.** -/
theorem sq_integral_le {X : Type} [Fintype X] {T lam : ℝ} (hlam : 0 ≤ lam) {Y : ℝ → X → ℝ} (hc : ∀ y, ContinuousOn (fun t => Y t y) (Set.Icc 0 T))
    (horth : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, lam < |t - s| → ∑ y, Y t y * Y s y = 0) :
    ∑ y, (∫ t in Set.Ioc 0 T, Y t y) ^ 2 ≤ 2 * lam * ∫ t in Set.Ioc 0 T, ∑ y, Y t y ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 T) with hμ
  have hi (y : X) : Integrable (fun t => Y t y) μ := (hc y).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hN : Integrable (fun t => ∑ y, Y t y ^ 2) μ := ((continuousOn_finsetSum _ fun y _ => (hc y).pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  obtain ⟨b1, b2⟩ := integral_band_le (T := T) hlam (fun t => sum_nonneg fun y _ => sq_nonneg (Y t y)) hN
  have b3 : Integrable (fun p : ℝ × ℝ => (if |p.2 - p.1| ≤ lam then (1 : ℝ) else 0) * ∑ y, Y p.2 y ^ 2) (μ.prod μ) := b1.swap
  have b4 := integral_prod_swap (μ := μ) (ν := μ) fun p : ℝ × ℝ => (if |p.1 - p.2| ≤ lam then (1 : ℝ) else 0) * ∑ y, Y p.1 y ^ 2
  have e1 : ∑ y, (∫ t, Y t y ∂μ) ^ 2 = ∫ p : ℝ × ℝ, ∑ y, Y p.1 y * Y p.2 y ∂μ.prod μ := by
    rw [integral_finsetSum _ fun y _ => (hi y).mul_prod (hi y)]
    exact sum_congr rfl fun y _ => by rw [integral_prod_mul (fun t => Y t y) fun t => Y t y, sq]
  have hae : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p ∈ Set.Ioc 0 T ×ˢ Set.Ioc 0 T := by
    rw [hμ, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  rw [e1]
  calc _ ≤ ∫ p : ℝ × ℝ, 1 / 2 * ((if |p.1 - p.2| ≤ lam then (1 : ℝ) else 0) * ∑ y, Y p.1 y ^ 2) +
          1 / 2 * ((if |p.2 - p.1| ≤ lam then (1 : ℝ) else 0) * ∑ y, Y p.2 y ^ 2) ∂μ.prod μ := by
        refine integral_mono_ae (integrable_finsetSum _ fun y _ => (hi y).mul_prod (hi y)) ((b1.const_mul _).add (b3.const_mul _)) (hae.mono fun p hp => ?_)
        dsimp only
        rw [abs_sub_comm p.2 p.1]
        by_cases h : |p.1 - p.2| ≤ lam
        · simp only [ite_eq_left h, one_mul]
          rw [← mul_add, ← sum_add_distrib, mul_sum]
          exact sum_le_sum fun y _ => by nlinarith [sq_nonneg (Y p.1 y - Y p.2 y)]
        · simp only [ite_eq_right h, zero_mul, mul_zero, add_zero]
          exact (horth _ (Set.Ioc_subset_Icc_self hp.1) _ (Set.Ioc_subset_Icc_self hp.2) (not_le.1 h)).le
    _ = ∫ p : ℝ × ℝ, (if |p.1 - p.2| ≤ lam then (1 : ℝ) else 0) * ∑ y, Y p.1 y ^ 2 ∂μ.prod μ := by
        rw [integral_add (b1.const_mul _) (b3.const_mul _), integral_const_mul, integral_const_mul]
        have b5 : ∫ p : ℝ × ℝ, (if |p.2 - p.1| ≤ lam then (1 : ℝ) else 0) * ∑ y, Y p.2 y ^ 2 ∂μ.prod μ = ∫ p : ℝ × ℝ, (if |p.1 - p.2| ≤ lam then (1 : ℝ) else 0) * ∑ y, Y p.1 y ^ 2 ∂μ.prod μ := b4
        rw [b5]
        ring
    _ ≤ _ := b2

/-! ### The term `𝒴` -/

variable {B : LowerBlock}

/-- The kernel `k_t` is continuous in the level. (The lemma of the same name in `S20/Square/PathVersion`, copied.) -/
theorem continuous_kKer (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (x : TorusSite B.N) : Continuous fun t => B.kKer t x := by
  have h1 (k : TorusSite B.N) : Continuous fun t : ℝ => B.symk t (lapSymbol (torusMomentum k)) :=
    LowerConst.cont_symk B.cΞ hε hε1 (r := fun _ => B.r₀) continuous_const (fun _ => hr) continuous_id continuous_const fun _ => RiemannSums.lapSymbol_nonneg _
  exact continuous_const.mul (continuous_finsetSum _ fun k _ => (h1 k).mul continuous_const)

private theorem kKer_neg (t : ℝ) (x : TorusSite B.N) : B.kKer t (-x) = B.kKer t x := ((torusFunctionalCalculus B.N).2.2.1 (B.symk t)).2 x

private theorem matk_transpose (t : ℝ) : (B.mat (B.symk t))ᵀ = B.mat (B.symk t) := by
  ext x y
  change B.kKer t (y - x) = B.kKer t (x - y)
  rw [← neg_sub x y, kKer_neg]

/-- `k_t k_s = 0` if `f_t f_s = 0`. -/
private theorem matk_mul {t s : ℝ} (h : B.mat (B.symF t) * B.mat (B.symF s) = 0) : B.mat (B.symk t) * B.mat (B.symk s) = 0 := by
  have e : B.symk t * B.symk s = (fun X => (B.d t)⁻¹ * B.symD t X * ((B.d s)⁻¹ * B.symD s X)) * (B.symF t * B.symF s) := by
    funext X
    simp only [Pi.mul_apply, LowerBlock.symk]
    ring
  rw [mat_mul, e, ← mat_mul, ← mat_mul, h, Matrix.mul_zero]

/-- **The bound for `𝒴`** along a continuous path. -/
theorem sqNorm_termY_le (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) {A lam : ℝ} (hlam : 0 ≤ lam) (hk : ∀ t ∈ Set.Icc 0 B.last, ∑ x, |B.kKer t x| ≤ A)
    (horth : ∀ t ∈ Set.Icc 0 B.last, ∀ s ∈ Set.Icc 0 B.last, lam < |t - s| → B.mat (B.symF t) * B.mat (B.symF s) = 0)
    (hsq : ∀ t ∈ Set.Icc 0 B.last, 0 ≤ B.σ t ∧ ∀ (k : B.Fld) (x : TorusSite B.N), B.σ t * B.u t k x ^ 2 ≤ A * B.ε * B.ρ t k x ^ 2)
    (F : B.Fld → ℝ) {p : ℝ → B.Fld} (hp : ContinuousOn p (Set.Icc 0 B.last)) :
    sqNorm (B.termY F p) ≤ 2 * lam * (A ^ 2 * B.ε) ^ 2 * ∫ t in Set.Ioc 0 B.last, ∑ x, B.wbar F (p 0) x ^ 2 * B.ρ t (p t) x ^ 4 := by
  have hl := last_nonneg (B := B) hε
  let b : ℝ → B.Fld := fun t x => B.wbar F (p 0) x * (B.σ t * B.u t (p t) x ^ 2)
  let Y : ℝ → B.Fld := fun t => B.mat (B.symk t) *ᵥ b t
  have hub (x : TorusSite B.N) : ContinuousOn (fun t => B.σ t * B.u t (p t) x ^ 2) (Set.Icc 0 B.last) :=
    (continuous_sigma hε hr).continuousOn.mul (((continuous_u hε hε1 hr x).comp_continuousOn (continuousOn_id.prodMk hp)).pow 2)
  have hY (y : TorusSite B.N) : ContinuousOn (fun t => Y t y) (Set.Icc 0 B.last) := by
    have e (t : ℝ) : Y t y = ∑ x, B.kKer t (y - x) * b t x := rfl
    simp only [e]
    exact continuousOn_finsetSum _ fun x _ => (continuous_kKer hε hε1 hr _).continuousOn.mul (continuousOn_const.mul (hub x))
  have e1 (y : TorusSite B.N) : B.termY F p y = -∫ t in Set.Ioc 0 B.last, Y t y := by
    have h1 (x : TorusSite B.N) : IntegrableOn (fun t => B.σ t * B.u t (p t) x ^ 2 * B.kKer t (x - y)) (Set.Ioc 0 B.last) :=
      ((hub x).mul (continuous_kKer hε hε1 hr _).continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 (t : ℝ) : Y t y = ∑ x, B.wbar F (p 0) x * (B.σ t * B.u t (p t) x ^ 2 * B.kKer t (x - y)) := by
      refine sum_congr rfl fun x _ => ?_
      change B.kKer t (y - x) * (B.wbar F (p 0) x * (B.σ t * B.u t (p t) x ^ 2)) = _
      rw [← neg_sub x y, kKer_neg]
      ring
    simp only [h2]
    rw [integral_finsetSum _ fun x _ => (h1 x).const_mul _, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [integral_const_mul, LowerBlock.gradPsi, intervalIntegral.integral_of_le hl, mul_neg]
  have e2 : sqNorm (B.termY F p) = ∑ y, (∫ t in Set.Ioc 0 B.last, Y t y) ^ 2 := sum_congr rfl fun y _ => by rw [e1, neg_sq]
  have h3 (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) (s : ℝ) (hs : s ∈ Set.Icc 0 B.last) (h : lam < |t - s|) : ∑ y, Y t y * Y s y = 0 := by
    change (B.mat (B.symk t) *ᵥ b t) ⬝ᵥ (B.mat (B.symk s) *ᵥ b s) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, matk_transpose, Matrix.mulVec_mulVec, matk_mul (horth s hs t ht (by rwa [abs_sub_comm])), Matrix.zero_mulVec, zero_dotProduct]
  have h4 (t : ℝ) (ht : t ∈ Set.Icc 0 B.last) : ∑ y, Y t y ^ 2 ≤ (A ^ 2 * B.ε) ^ 2 * ∑ x, B.wbar F (p 0) x ^ 2 * B.ρ t (p t) x ^ 4 := by
    have h5 : √(sqNorm (Y t)) ≤ A * √(sqNorm (b t)) := (LowerSmoothing.conv_norm_le (B.kKer t) (b t)).trans (mul_le_mul_of_nonneg_right (hk t ht) (Real.sqrt_nonneg _))
    have hn (v : B.Fld) : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _
    have h6 : sqNorm (Y t) ≤ A ^ 2 * sqNorm (b t) := by
      have h7 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h5 2
      rwa [mul_pow, Real.sq_sqrt (hn _), Real.sq_sqrt (hn _)] at h7
    have h8 : sqNorm (b t) ≤ (A * B.ε) ^ 2 * ∑ x, B.wbar F (p 0) x ^ 2 * B.ρ t (p t) x ^ 4 := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      obtain ⟨hσ, h9⟩ := hsq t ht
      have h10 := pow_le_pow_left₀ (mul_nonneg hσ (sq_nonneg _)) (h9 (p t) x) 2
      calc b t x ^ 2 = B.wbar F (p 0) x ^ 2 * (B.σ t * B.u t (p t) x ^ 2) ^ 2 := by simp only [b]; ring
        _ ≤ B.wbar F (p 0) x ^ 2 * (A * B.ε * B.ρ t (p t) x ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h10 (sq_nonneg _)
        _ = _ := by ring
    exact (h6.trans (mul_le_mul_of_nonneg_left h8 (sq_nonneg A))).trans_eq (by ring)
  have hρ : ContinuousOn (fun t => ∑ x, B.wbar F (p 0) x ^ 2 * B.ρ t (p t) x ^ 4) (Set.Icc 0 B.last) :=
    continuousOn_finsetSum _ fun x _ => continuousOn_const.mul ((LowerFree.continuousOn_rho hr hp x).pow 4)
  rw [e2]
  refine (sq_integral_le hlam hY h3).trans ?_
  have h11 : ∫ t in Set.Ioc 0 B.last, ∑ y, Y t y ^ 2 ≤ ∫ t in Set.Ioc 0 B.last, (A ^ 2 * B.ε) ^ 2 * ∑ x, B.wbar F (p 0) x ^ 2 * B.ρ t (p t) x ^ 4 := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun t ht => h4 t (Set.Ioc_subset_Icc_self ht)
    · exact (continuousOn_finsetSum _ fun y _ => (hY y).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact (continuousOn_const.mul hρ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_const_mul] at h11
  exact (mul_le_mul_of_nonneg_left h11 (by positivity)).trans_eq (by ring)

end Phi44Eps.Proofs.CoarseDeriv
