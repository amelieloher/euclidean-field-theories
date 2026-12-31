module

public import Phi44Eps.Defs.P1b.Noise
public import Phi44Eps.Proofs.S9.ChainEquation.Calculus
public import Phi44Eps.Proofs.S9.ChainEquation.Wiener
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.SpanLimit
import Phi44Eps.Proofs.Foundations.Reversible.DriverLaw
import Phi44Eps.Proofs.Foundations.Reversible.Wiener.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The joint law of the integrals `∫₀ᵗ a dB`

Paper `paper/phi44eps.tex`, the paragraph "The free chain" (line 8957): "So `h⁰` is Gaussian given `h_0`, with …". For independent Brownian motions `B` and a matrix function `a` of class `C¹` the
integrals `I_t = ∫₀ᵗ a dB` (integrals by parts) form a centred Gaussian process, and `E[I_s(x) I_t(y)] = ∫₀ˢ ∑_z a(x,z) a(y,z)` for `s ≤ t`. `exists_motion` gives a version of the noise with
continuous paths, and `IsGaussianMotion (fun _ => 1)` collects its properties. The two private lemmas on integration by parts and on the exchange of integrals are those of
`S9/ChainEquation/Wiener.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Phi44Eps.Proofs.LowerFree

open ChainEquation

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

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
private theorem integral_mul_swap [IsProbabilityMeasure P] {N : ℝ → Ω → ℝ} (hc : ∀ ω, Continuous fun u => N u ω) (mN : ∀ u, Measurable (N u)) {f : ℝ → ℝ} (hf : Continuous f)
    {s t K : ℝ} (hst : s ≤ t) (hN : ∀ u ∈ Icc s t, MemLp (N u) 2 P ∧ ∫ ω, N u ω ^ 2 ∂P ≤ K) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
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

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A version of the noise with continuous and measurable paths. -/
theorem exists_motion {W : X → ℝ≥0 → Ω → ℝ} (hW : IsSiteNoise W P) :
    ∃ β : ℝ → Ω → X → ℝ, IsGaussianMotion (fun _ => 1) β P ∧ ∀ᵐ ω ∂P, ∀ t x, β t ω x = W x t.toNNReal ω := by
  have hG := Reversible.Wiener.isGaussianProcess_of_brownian hW.brownian hW.indep
  have hZ := Reversible.aemeasurable_noiseDriver hW
  let Z := hZ.mk (Reversible.noiseDriver W)
  have hae : ∀ᵐ ω ∂P, ∀ (t : ℝ) (x : X), Z ω t.toNNReal x = W x t.toNNReal ω := by
    filter_upwards [hZ.ae_eq_mk, Reversible.ae_continuous_noise hW] with ω h1 h2 t x
    change hZ.mk _ ω t.toNNReal x = _
    rw [← h1, Reversible.noiseDriver_apply h2]
  have hae' (t : ℝ) (x : X) : (fun ω => Z ω t.toNNReal x) =ᵐ[P] W x t.toNNReal := by
    filter_upwards [hae] with ω h using h t x
  have h0 (t : ℝ) (x : X) : ∫ ω, Z ω t.toNNReal x ∂P = 0 := (integral_congr_ae (hae' t x)).trans ((hW.brownian x).toIsPreBrownianReal.integral_eval _)
  refine ⟨fun t ω x => Z ω t.toNNReal x, ⟨fun ω => ?_, fun t => ?_, ?_, h0, fun u v hu hv y z => ?_⟩, hae⟩
  · exact (PiLp.continuous_ofLp 2 _).comp ((Z ω).continuous.comp continuous_real_toNNReal)
  · exact (PiLp.continuous_ofLp 2 _).measurable.comp ((continuous_eval_const (F := Reversible.Wiener.WienerPath X) t.toNNReal).measurable.comp hZ.measurable_mk)
  · exact (hG.comp_right fun p : ℝ × X => (p.2, p.1.toNNReal)).congr fun p => (hae' p.1 p.2).symm
  · have hL (t : ℝ) (x : X) : MemLp (W x t.toNNReal) 2 P := ((hW.brownian x).toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    have hP := hG.isProbabilityMeasure
    have e : ∫ ω, Z ω u.toNNReal y * Z ω v.toNNReal z ∂P = cov[W y u.toNNReal, W z v.toNNReal; P] := by
      rw [covariance_eq_sub (hL u y) (hL v z), (hW.brownian y).toIsPreBrownianReal.integral_eval, zero_mul, sub_zero]
      refine integral_congr_ae ?_
      filter_upwards [hae] with ω h
      rw [h, h, Pi.mul_apply]
    rw [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    by_cases hyz : y = z
    · subst hyz
      rw [(hW.brownian y).toIsPreBrownianReal.covariance_eval, Matrix.one_apply_eq, mul_one, NNReal.coe_min, Real.coe_toNNReal u hu, Real.coe_toNNReal v hv]
    · have h1 : IndepFun (W y u.toNNReal) (W z v.toNNReal) P := (hW.indep.indepFun hyz).comp (measurable_pi_apply _) (measurable_pi_apply _)
      rw [h1.covariance_eq_zero (hL u y) (hL v z), Matrix.one_apply_ne hyz, mul_zero]

variable [IsProbabilityMeasure P] {β : ℝ → Ω → X → ℝ} {a : ℝ → Matrix X X ℝ}

omit [IsProbabilityMeasure P] in
/-- The integrals are limits of linear combinations of the values of the noise. -/
private theorem isSpanLimit_integral (h : IsGaussianMotion (fun _ => 1) β P) (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    OrnsteinUhlenbeck.IsSpanLimit P (fun (p : ℝ × X) ω => β p.1 ω p.2) fun ω => pathIntegral a (fun t => β t ω) t x := by
  have hmem (y : X) (u c : ℝ) : (fun ω => c * β u ω y) ∈ Submodule.span ℝ (range fun (p : ℝ × X) ω => β p.1 ω p.2) := Submodule.smul_mem _ c (Submodule.subset_span ⟨(u, y), rfl⟩)
  refine OrnsteinUhlenbeck.IsSpanLimit.sum Finset.univ fun y => ?_
  have h1 := (OrnsteinUhlenbeck.IsSpanLimit.integral (P := P) ht (fun u => hmem y u (deriv (fun u => a u x y) u))
    (ae_of_all _ fun ω => (continuous_entry_deriv ha (h.continuous ω) x y).continuousOn)).const_mul (-1)
  refine ((OrnsteinUhlenbeck.IsSpanLimit.of_mem (hmem y t (a t x y))).add h1).congr (ae_of_all _ fun ω => ?_)
  simp only
  ring

/-- **The integrals `∫₀ᵗ a dB` form a Gaussian process.** -/
theorem isGaussianProcess_integral (h : IsGaussianMotion (fun _ => 1) β P) (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) :
    IsGaussianProcess (fun (i : Ici (0 : ℝ) × X) ω => pathIntegral a (fun t => β t ω) i.1 i.2) P :=
  ⟨fun _ => OrnsteinUhlenbeck.hasGaussianLaw_of_isSpanLimit h.gaussian (fun p => h.mean p.1 p.2) fun i => isSpanLimit_integral h ha i.1.1.2 i.1.2⟩

/-- `E[I_t(x) Z]` for a variable `Z` in `L²`. -/
private theorem integral_mul (h : IsGaussianMotion (fun _ => 1) β P) (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) {t : ℝ} (ht : 0 ≤ t) (x : X) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    ∫ ω, pathIntegral a (fun t => β t ω) t x * Z ω ∂P =
      ∑ y, (a t x y * (∫ ω, β t ω y * Z ω ∂P) - ∫ u in (0 : ℝ)..t, deriv (fun u => a u x y) u * ∫ ω, β u ω y * Z ω ∂P) := by
  have hL (u : ℝ) (y : X) : MemLp (fun ω => β u ω y) 2 P := (h.gaussian.hasGaussianLaw_eval (u, y)).memLp_two
  have hI (y : X) : MemLp (fun ω => ∫ u in (0 : ℝ)..t, deriv (fun u => a u x y) u * β u ω y) 2 P := by
    have h1 := OrnsteinUhlenbeck.IsSpanLimit.integral (P := P) (G := fun (p : ℝ × X) ω => β p.1 ω p.2) ht (F := fun u ω => deriv (fun u => a u x y) u * β u ω y)
      (fun u => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(u, y), rfl⟩)) (ae_of_all _ fun ω => (continuous_entry_deriv ha (h.continuous ω) x y).continuousOn)
    exact ((OrnsteinUhlenbeck.hasGaussianLaw_of_isSpanLimit h.gaussian (fun p => h.mean p.1 p.2) (ι := Unit) fun _ => h1).eval ()).memLp_two
  have hi1 (y : X) : Integrable (fun ω => a t x y * (β t ω y * Z ω)) P := ((hL t y).integrable_mul hZ).const_mul _
  have hi2 (y : X) : Integrable (fun ω => (∫ u in (0 : ℝ)..t, deriv (fun u => a u x y) u * β u ω y) * Z ω) P := (hI y).integrable_mul hZ
  have e : (fun ω => pathIntegral a (fun t => β t ω) t x * Z ω) =
      fun ω => ∑ y, (a t x y * (β t ω y * Z ω) - (∫ u in (0 : ℝ)..t, deriv (fun u => a u x y) u * β u ω y) * Z ω) := by
    funext ω
    simp only [pathIntegral, Finset.sum_mul, sub_mul, mul_assoc]
  have hi3 (y : X) : Integrable (fun ω => a t x y * (β t ω y * Z ω) - (∫ u in (0 : ℝ)..t, deriv (fun u => a u x y) u * β u ω y) * Z ω) P := (hi1 y).sub (hi2 y)
  rw [e, integral_finsetSum _ fun y _ => hi3 y]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hK : ∀ u ∈ Icc 0 t, MemLp (fun ω => β u ω y) 2 P ∧ ∫ ω, β u ω y ^ 2 ∂P ≤ t := fun u hu => by
    refine ⟨hL u y, ?_⟩
    have h1 := h.cov u u hu.1 hu.1 y y
    simp only [min_self, Matrix.one_apply_eq, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
    simp only [sq, h1]
    exact hu.2
  rw [integral_sub (hi1 y) (hi2 y), integral_const_mul]
  exact congrArg (_ - ·) (integral_mul_swap (N := fun u ω => β u ω y) (fun ω => (continuous_apply y).comp (h.continuous ω)) (fun u => (measurable_pi_apply y).comp (h.measurable u))
    ((ha x y).continuous_deriv le_rfl) ht hK hZ)

/-- The integrals are centred. -/
theorem integral_pathIntegral (h : IsGaussianMotion (fun _ => 1) β P) (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ∫ ω, pathIntegral a (fun t => β t ω) t x ∂P = 0 := by
  have h1 := integral_mul h ha ht x (memLp_const (1 : ℝ))
  simpa only [mul_one, h.mean, mul_zero, intervalIntegral.integral_zero, sub_zero, Finset.sum_const_zero] using h1

/-- **The covariance**: `E[I_s(x) I_t(y)] = ∫₀ˢ ∑_z a(x,z) a(y,z)` for `s ≤ t`. -/
theorem covariance_pathIntegral (h : IsGaussianMotion (fun _ => 1) β P) (ha : ∀ x y, ContDiff ℝ 1 fun t => a t x y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x y : X) :
    ∫ ω, pathIntegral a (fun t => β t ω) s x * pathIntegral a (fun t => β t ω) t y ∂P = ∫ r in (0 : ℝ)..s, ∑ z, a r x z * a r y z := by
  have ht := hs.trans hst
  have hLI : MemLp (fun ω => pathIntegral a (fun t => β t ω) t y) 2 P := ((isGaussianProcess_integral h ha).hasGaussianLaw_eval (⟨t, ht⟩, y)).memLp_two
  have hL (u : ℝ) (y : X) : MemLp (fun ω => β u ω y) 2 P := (h.gaussian.hasGaussianLaw_eval (u, y)).memLp_two
  have h1 {v : ℝ} (hv : v ∈ Icc 0 t) (z : X) : ∫ ω, β v ω z * pathIntegral a (fun t => β t ω) t y ∂P = ∫ r in (0 : ℝ)..v, a r y z := by
    have h2 := integral_mul h ha ht y (hL v z)
    simp only [mul_comm (β v _ z)]
    rw [h2, Finset.sum_eq_single z (fun w _ hw => ?_) fun hz => absurd (Finset.mem_univ z) hz]
    · have h3 := parts (ha y z) (continuous_const (y := (1 : ℝ))) hv.1 hv.2
      simp only [mul_one] at h3
      rw [← h3, h.cov t v ht hv.1, min_eq_right hv.2, Matrix.one_apply_eq]
      congr 1
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le ht] at hu
      simp only [h.cov u v hu.1 hv.1, Matrix.one_apply_eq]
    · rw [h.cov t v ht hv.1, Matrix.one_apply_ne hw, intervalIntegral.integral_zero, mul_zero, zero_sub, neg_eq_zero]
      refine (intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le ht] at hu
      simp only [h.cov u v hu.1 hv.1, Matrix.one_apply_ne hw, intervalIntegral.integral_zero, mul_zero]
  have hi (z : X) : IntervalIntegrable (fun r => a r x z * a r y z) volume 0 s := ((ha x z).continuous.mul (ha y z).continuous).intervalIntegrable _ _
  rw [integral_mul h ha hs x hLI, intervalIntegral.integral_finsetSum fun z _ => hi z]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← parts (ha x z) (ha y z).continuous hs le_rfl, h1 ⟨hs, hst⟩]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hs] at hu
  simp only [h1 ⟨hu.1, hu.2.trans hst⟩, min_eq_left hu.2]

end Phi44Eps.Proofs.LowerFree
