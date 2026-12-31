module

public import Phi44Eps.Defs.S9.Chain
public import Phi44Eps.Proofs.S9.ChainEquation.Calculus
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.SpanLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The law of the integral of a smooth function against a Gaussian process with independent increments

Paper `paper/phi44eps.tex`, line 2993: "there is a Brownian motion `B̃`, independent of `φ`, such that …". It is `B̃ = ∫ (α d_r K_r)^{-1/2} dζ`. Let `M` be a continuous centred Gaussian
process with `E[M_u(y) M_v(z)] = ∫₀^{min(u,v)} S(y,z)`. Then `∫_s^t a dM` is centred Gaussian with the variance `∫_s^t ⟨a, S a⟩` (`charFun_integral`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ChainEquation

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `a(t) c(v) - ∫_s^t a'(u) c(min(u,v)) du = ∫_s^v a c'` for `c(v) = ∫_s^v f`. -/
private theorem parts {a f : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hf : Continuous f) {s v t : ℝ} (hsv : s ≤ v) (hvt : v ≤ t) :
    a t * (∫ r in s..v, f r) - ∫ u in s..t, deriv a u * ∫ r in s..min u v, f r = ∫ r in s..v, a r * f r := by
  have hd (u : ℝ) : HasDerivAt a (deriv a u) u := (ha.differentiable one_ne_zero u).hasDerivAt
  have hda : Continuous (deriv a) := ha.continuous_deriv le_rfl
  have hc := continuous_primitive hf s
  have hi : Continuous fun u => deriv a u * ∫ r in s..min u v, f r := hda.mul (hc.comp (continuous_id.min continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable s v) (hi.intervalIntegrable v t)]
  have h1 : ∫ u in s..v, deriv a u * ∫ r in s..min u v, f r = ∫ u in s..v, deriv a u * ∫ r in s..u, f r := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hsv] at hu
    simp only [min_eq_left hu.2]
  have h2 : ∫ u in v..t, deriv a u * ∫ r in s..min u v, f r = (a t - a v) * ∫ r in s..v, f r := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hda.intervalIntegrable v t), ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hvt] at hu
    simp only [min_eq_right hu.1]
  have h3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun u _ => hd u) (fun u _ => hasDerivAt_primitive hf s u) (hda.intervalIntegrable s v) (hf.intervalIntegrable s v)
  rw [intervalIntegral.integral_same, mul_zero, sub_zero] at h3
  rw [h1, h2, h3]
  ring

/-- The mean of a time integral, multiplied by a variable in `L²`. -/
private theorem integral_mul_swap {N : ℝ → Ω → ℝ} (hc : ∀ ω, Continuous fun u => N u ω) (mN : ∀ u, Measurable (N u)) {f : ℝ → ℝ} (hf : Continuous f) {s t K : ℝ} (hst : s ≤ t)
    (hN : ∀ u ∈ Icc s t, MemLp (N u) 2 P ∧ ∫ ω, N u ω ^ 2 ∂P ≤ K) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, (∫ u in s..t, f u * N u ω) * Z ω ∂P = ∫ u in s..t, f u * ∫ ω, N u ω * Z ω ∂P := by
  obtain ⟨C, hC⟩ := isCompact_Icc (a := s) (b := t) |>.exists_bound_of_continuousOn hf.continuousOn
  have hmN : Measurable (Function.uncurry N) := measurable_uncurry_of_continuous_of_measurable hc mN
  have hm : AEStronglyMeasurable (Function.uncurry fun (u : ℝ) ω => f u * (N u ω * Z ω)) ((volume.restrict (Ioc s t)).prod P) :=
    (hf.measurable.comp measurable_fst).aestronglyMeasurable.mul (hmN.aestronglyMeasurable.mul hZ.aestronglyMeasurable.comp_snd)
  have hint {u : ℝ} (hu : u ∈ Icc s t) : Integrable (fun ω => N u ω * Z ω) P := (hN u hu).1.integrable_mul hZ
  have hswap : Integrable (Function.uncurry fun (u : ℝ) ω => f u * (N u ω * Z ω)) ((volume.restrict (Ioc s t)).prod P) := by
    refine (integrable_prod_iff hm).2 ⟨(ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => (hint ⟨hu.1.le, hu.2⟩).const_mul (f u)), ?_⟩
    refine (integrable_const (|C| * (K + ∫ ω, Z ω ^ 2 ∂P))).mono' hm.norm.integral_prod_right' ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => ?_))
    have hu' : u ∈ Icc s t := ⟨hu.1.le, hu.2⟩
    have hsq := (hN u hu').1.integrable_sq.add hZ.integrable_sq
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ ω, ‖f u * (N u ω * Z ω)‖ ∂P ≤ ∫ ω, |C| * (N u ω ^ 2 + Z ω ^ 2) ∂P := by
          refine integral_mono ((hint hu').const_mul _).norm (hsq.const_mul _) fun ω => ?_
          simp only [norm_mul]
          refine mul_le_mul ((hC u hu').trans (le_abs_self _)) ?_ (by positivity) (abs_nonneg _)
          have h := two_mul_le_add_sq ‖N u ω‖ ‖Z ω‖
          simp only [Real.norm_eq_abs, sq_abs] at h ⊢
          nlinarith [abs_nonneg (N u ω), abs_nonneg (Z ω), mul_nonneg (abs_nonneg (N u ω)) (abs_nonneg (Z ω))]
      _ = |C| * ((∫ ω, N u ω ^ 2 ∂P) + ∫ ω, Z ω ^ 2 ∂P) := by rw [integral_const_mul, integral_add (hN u hu').1.integrable_sq hZ.integrable_sq]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (hN u hu').2 _) (abs_nonneg _)
  have h1 := intervalIntegral_integral_swap (a := s) (b := t) (by rwa [uIoc_of_le hst])
  calc _ = ∫ ω, (∫ u in s..t, f u * (N u ω * Z ω)) ∂P := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [← intervalIntegral.integral_mul_const, mul_assoc]
    _ = _ := by
        rw [← h1]
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [integral_const_mul]

variable {X : Type} [Fintype X] {M : ℝ → Ω → X → ℝ} {S : ℝ → Matrix X X ℝ}

/-- A continuous centred Gaussian process `M` with `E[M_u(y) M_v(z)] = ∫₀^{min(u,v)} S(y,z)` for `u, v ≥ 0`. -/
structure IsGaussianMotion (S : ℝ → Matrix X X ℝ) (M : ℝ → Ω → X → ℝ) (P : Measure Ω) : Prop where
  continuous : ∀ ω, Continuous fun t => M t ω
  measurable : ∀ t, Measurable (M t)
  gaussian : IsGaussianProcess (fun (p : ℝ × X) ω => M p.1 ω p.2) P
  mean : ∀ t x, ∫ ω, M t ω x ∂P = 0
  cov : ∀ u v, 0 ≤ u → 0 ≤ v → ∀ y z, ∫ ω, M u ω y * M v ω z ∂P = ∫ r in (0 : ℝ)..min u v, S r y z

omit [IsProbabilityMeasure P] [Fintype X] in
private theorem IsGaussianMotion.memLp (h : IsGaussianMotion S M P) (t : ℝ) (x : X) : MemLp (fun ω => M t ω x) 2 P := (h.gaussian.hasGaussianLaw_eval (t, x)).memLp_two

omit [IsProbabilityMeasure P] [Fintype X] in
/-- The covariance of the increments after `s`. -/
private theorem IsGaussianMotion.cov_sub (h : IsGaussianMotion S M P) (hS : ∀ y z, Continuous fun t => S t y z) {s u v : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) (hv : s ≤ v) (y z : X) :
    ∫ ω, (M u ω y - M s ω y) * (M v ω z - M s ω z) ∂P = ∫ r in s..min u v, S r y z := by
  have hi (a b : ℝ) (y z : X) : Integrable (fun ω => M a ω y * M b ω z) P := (h.memLp a y).integrable_mul (h.memLp b z)
  have e : (fun ω => (M u ω y - M s ω y) * (M v ω z - M s ω z)) = fun ω => M u ω y * M v ω z - M u ω y * M s ω z - (M s ω y * M v ω z - M s ω y * M s ω z) := by
    funext ω
    ring
  have hii (a b : ℝ) : IntervalIntegrable (fun r => S r y z) volume a b := (hS y z).intervalIntegrable a b
  have h1 : Integrable (fun ω => M u ω y * M v ω z - M u ω y * M s ω z) P := (hi _ _ _ _).sub (hi _ _ _ _)
  have h2 : Integrable (fun ω => M s ω y * M v ω z - M s ω y * M s ω z) P := (hi _ _ _ _).sub (hi _ _ _ _)
  rw [e, integral_sub h1 h2, integral_sub (hi _ _ _ _) (hi _ _ _ _), integral_sub (hi _ _ _ _) (hi _ _ _ _),
    h.cov u v (hs.trans hu) (hs.trans hv), h.cov u s (hs.trans hu) hs, h.cov s v hs (hs.trans hv), h.cov s s hs hs, min_eq_right hu, min_eq_left hv, min_self, sub_self, sub_zero,
    intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)]

/-- **The law of `∫_s^t a dM`**: it is centred Gaussian with the variance `∫_s^t ⟨a, S a⟩`. -/
theorem charFun_integral (h : IsGaussianMotion S M P) (hS : ∀ y z, Continuous fun t => S t y z) {a : ℝ → X → ℝ} (ha : ∀ y, ContDiff ℝ 1 fun t => a t y) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    ∫ ω, Complex.exp (((∑ y, (a t y * (M t ω y - M s ω y) - ∫ u in s..t, deriv (fun u => a u y) u * (M u ω y - M s ω y)) : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp (((-(1 / 2) * ∫ r in s..t, ∑ z, a r z * ∑ y, a r y * S r y z : ℝ)) : ℂ) := by
  let N : X → ℝ → Ω → ℝ := fun y u ω => M u ω y - M s ω y
  let V : Ω → ℝ := fun ω => ∑ y, (a t y * N y t ω - ∫ u in s..t, deriv (fun u => a u y) u * N y u ω)
  have hNc (y : X) (ω : Ω) : Continuous fun u => N y u ω := ((continuous_apply y).comp (h.continuous ω)).sub continuous_const
  have mN (y : X) (u : ℝ) : Measurable (N y u) := ((measurable_pi_apply y).comp (h.measurable u)).sub ((measurable_pi_apply y).comp (h.measurable s))
  have hda (y : X) : Continuous (deriv fun u => a u y) := (ha y).continuous_deriv le_rfl
  have hNL (y : X) (u : ℝ) : MemLp (N y u) 2 P := (h.memLp u y).sub (h.memLp s y)
  have hK (y : X) : ∃ K, ∀ u ∈ Icc s t, MemLp (N y u) 2 P ∧ ∫ ω, N y u ω ^ 2 ∂P ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc (a := s) (b := t) |>.exists_bound_of_continuousOn (continuous_primitive (hS y y) s).continuousOn
    refine ⟨K, fun u hu => ⟨hNL y u, ?_⟩⟩
    have h1 := h.cov_sub hS hs hu.1 hu.1 y y
    rw [min_self] at h1
    simp only [sq]
    exact h1.le.trans ((le_abs_self _).trans (hK u hu))
  -- `V` is Gaussian
  have hspan : OrnsteinUhlenbeck.IsSpanLimit P (fun (p : ℝ × X) ω => M p.1 ω p.2) V := by
    have hmem (y : X) (u : ℝ) (c : ℝ) : (fun ω => c * N y u ω) ∈ Submodule.span ℝ (range fun (p : ℝ × X) ω => M p.1 ω p.2) :=
      Submodule.smul_mem _ c (Submodule.sub_mem _ (Submodule.subset_span ⟨(u, y), rfl⟩) (Submodule.subset_span ⟨(s, y), rfl⟩))
    refine OrnsteinUhlenbeck.IsSpanLimit.sum Finset.univ fun y => ?_
    have h1 := (OrnsteinUhlenbeck.IsSpanLimit.integral (P := P) hst (fun u => hmem y u (deriv (fun u => a u y) u)) (ae_of_all _ fun ω => ((hda y).mul (hNc y ω)).continuousOn)).const_mul (-1)
    refine ((OrnsteinUhlenbeck.IsSpanLimit.of_mem (hmem y t (a t y))).add h1).congr (ae_of_all _ fun ω => ?_)
    simp only
    ring
  have hV : HasGaussianLaw V P := (OrnsteinUhlenbeck.hasGaussianLaw_of_isSpanLimit h.gaussian (fun p => h.mean p.1 p.2) (ι := Unit) fun _ => hspan).eval ()
  -- the mean of `V Z`
  have hVZ {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
      ∫ ω, V ω * Z ω ∂P = ∑ y, (a t y * (∫ ω, N y t ω * Z ω ∂P) - ∫ u in s..t, deriv (fun u => a u y) u * ∫ ω, N y u ω * Z ω ∂P) := by
    have hI (y : X) : MemLp (fun ω => ∫ u in s..t, deriv (fun u => a u y) u * N y u ω) 2 P := by
      have h1 := OrnsteinUhlenbeck.IsSpanLimit.integral (P := P) (G := fun (p : ℝ × X) ω => M p.1 ω p.2) hst
        (F := fun u ω => deriv (fun u => a u y) u * N y u ω) (fun u => Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨(u, y), rfl⟩) (Submodule.subset_span ⟨(s, y), rfl⟩)))
        (ae_of_all _ fun ω => ((hda y).mul (hNc y ω)).continuousOn)
      exact ((OrnsteinUhlenbeck.hasGaussianLaw_of_isSpanLimit h.gaussian (fun p => h.mean p.1 p.2) (ι := Unit) fun _ => h1).eval ()).memLp_two
    have hi1 (y : X) : Integrable (fun ω => a t y * (N y t ω * Z ω)) P := ((hNL y t).integrable_mul hZ).const_mul _
    have hi2 (y : X) : Integrable (fun ω => (∫ u in s..t, deriv (fun u => a u y) u * N y u ω) * Z ω) P := (hI y).integrable_mul hZ
    have e : (fun ω => V ω * Z ω) = fun ω => ∑ y, (a t y * (N y t ω * Z ω) - (∫ u in s..t, deriv (fun u => a u y) u * N y u ω) * Z ω) := by
      funext ω
      simp only [V, Finset.sum_mul, sub_mul, mul_assoc]
    have hi3 (y : X) : Integrable (fun ω => a t y * (N y t ω * Z ω) - (∫ u in s..t, deriv (fun u => a u y) u * N y u ω) * Z ω) P := (hi1 y).sub (hi2 y)
    rw [e, integral_finsetSum _ fun y _ => hi3 y]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨K, hK⟩ := hK y
    rw [integral_sub (hi1 y) (hi2 y), integral_const_mul, integral_mul_swap (hNc y) (mN y) (hda y) hst hK hZ]
  have hmean : ∫ ω, V ω ∂P = 0 := by
    have h1 := hVZ (Z := fun _ => 1) (memLp_const 1)
    have h2 (y : X) (u : ℝ) : ∫ ω, N y u ω ∂P = 0 := by
      rw [integral_sub ((h.memLp u y).integrable one_le_two) ((h.memLp s y).integrable one_le_two), h.mean, h.mean, sub_self]
    simpa only [mul_one, h2, mul_zero, intervalIntegral.integral_zero, sub_zero, Finset.sum_const_zero] using h1
  have hq {v : ℝ} (hv : v ∈ Icc s t) (z : X) : ∫ ω, N z v ω * V ω ∂P = ∫ r in s..v, ∑ y, a r y * S r y z := by
    have h1 := hVZ (hNL z v)
    simp only [mul_comm (N z v _)]
    have hi (y : X) : IntervalIntegrable (fun r => a r y * S r y z) volume s v := ((ha y).continuous.mul (hS y z)).intervalIntegrable s v
    rw [h1, intervalIntegral.integral_finsetSum fun y _ => hi y]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← parts (ha y) (hS y z) hv.1 hv.2, h.cov_sub hS hs hst hv.1, min_eq_right hv.2]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hst] at hu
    simp only [N, h.cov_sub hS hs hu.1 hv.1]
  have hvar : ∫ ω, V ω * V ω ∂P = ∫ r in s..t, ∑ z, a r z * ∑ y, a r y * S r y z := by
    have hc (z : X) : Continuous fun r => ∑ y, a r y * S r y z := continuous_finsetSum _ fun y _ => (ha y).continuous.mul (hS y z)
    have hi (z : X) : IntervalIntegrable (fun r => a r z * ∑ y, a r y * S r y z) volume s t := ((ha z).continuous.mul (hc z)).intervalIntegrable s t
    rw [hVZ hV.memLp_two, intervalIntegral.integral_finsetSum fun z _ => hi z]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← parts (ha z) (hc z) hst le_rfl, hq ⟨hst, le_rfl⟩]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hst] at hu
    simp only [hq hu, min_eq_left hu.2]
  have hVar : Var[V; P] = ∫ r in s..t, ∑ z, a r z * ∑ y, a r y * S r y z := by
    rw [variance_of_integral_eq_zero hV.aemeasurable hmean, ← hvar]
    simp only [sq]
  have h1 := charFun_gaussianReal (μ := 0) (v := Var[V; P].toNNReal) 1
  rw [← hmean, ← hV.map_eq_gaussianReal, charFun_apply_real, integral_map hV.aemeasurable (by fun_prop), hmean, Real.coe_toNNReal _ (variance_nonneg _ _), hVar] at h1
  simp only [Complex.ofReal_one, one_mul] at h1
  refine Eq.trans h1 ?_
  congr 1
  push_cast
  ring

end Phi44Eps.Proofs.ChainEquation
