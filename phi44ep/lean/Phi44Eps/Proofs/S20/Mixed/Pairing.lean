module

public import Phi44Eps.Proofs.S20.Mixed.Bounds
import Phi44Eps.Proofs.S20.Free.Law
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Mixed.Replace
import Phi44Eps.Proofs.S20.Weights.Covariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The mean of `u_t(x)² h_s(z) h_s(z')` given `h_0`

Paper `paper/phi44eps.tex`, lines 9083–9091, in the proof of Lemma 20.11. For the chain that starts at `(r_0,k)` the mean is `2 𝒞_{s,t}(x-z) 𝒞_{s,t}(x-z')`, plus a function of `z-z'`, plus an error with the factor `ε + e^{-(3-α)s/2}` (`pairing`).
The free chain is constructed for almost every path.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LongWave

open MovingWeights LowerKernel

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : LowerBlock} {F : ℝ}

/-- The free chain, for almost every path. -/
private theorem exists_free (h : Bounds B F) {k : B.Fld} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChainFrom 0 k φ H P) : ∃ Q : Ω → ℝ → B.Fld, ∀ᵐ ω ∂P, B.IsFreeChain (B.path H ω) (Q ω) := by
  have hε1 : B.ε ≤ 1 / 5 := h.ε_le.trans (by norm_num)
  obtain ⟨β, -, hrep⟩ := LowerFree.exists_representation h.ε_pos hε1 h.param h.r_pos hch
  have hex : ∀ᵐ ω ∂P, ∃ q, B.IsFreeChain (B.path H ω) q := hrep.mono fun ω hω =>
    let ⟨q, hq, _⟩ := (freeChain B h.ε_pos hε1 h.param h.r_pos).1 _ hω.1
    ⟨q, hq⟩
  classical
  refine ⟨fun ω => if h : ∃ q, B.IsFreeChain (B.path H ω) q then h.choose else 0, ?_⟩
  filter_upwards [hex] with ω hω
  simpa only [dite_eq_left hω] using hω.choose_spec

/-- `(u⁰_t(x), h⁰_s(z), h⁰_s(z'))` is Gaussian. -/
private theorem gaussian_triple {Q : Ω → ℝ → B.Fld} (h : IsGaussianProcess (fun (i : Set.Ici (0 : ℝ) × TorusSite B.N) ω => Q ω i.1 i.2) P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x z z' : TorusSite B.N) :
    HasGaussianLaw (fun ω => (B.u t (Q ω t) x, Q ω s z, Q ω s z')) P := by
  classical
  let I : Finset (Set.Ici (0 : ℝ) × TorusSite B.N) := univ.image (fun w : TorusSite B.N => (⟨t, ht⟩, w)) ∪ univ.image (fun w : TorusSite B.N => (⟨s, hs⟩, w))
  have m1 (w : TorusSite B.N) : ((⟨t, ht⟩, w) : Set.Ici (0 : ℝ) × TorusSite B.N) ∈ I := mem_union_left _ (mem_image_of_mem _ (mem_univ w))
  have m2 (w : TorusSite B.N) : ((⟨s, hs⟩, w) : Set.Ici (0 : ℝ) × TorusSite B.N) ∈ I := mem_union_right _ (mem_image_of_mem _ (mem_univ w))
  let L₁ : (I → ℝ) →L[ℝ] ℝ := ∑ w : TorusSite B.N, ((B.d t)⁻¹ * B.mat (B.symF t) x w) • ContinuousLinearMap.proj (⟨_, m1 w⟩ : I)
  let L : (I → ℝ) →L[ℝ] ℝ × ℝ × ℝ := L₁.prod ((ContinuousLinearMap.proj (⟨_, m2 z⟩ : I)).prod (ContinuousLinearMap.proj (⟨_, m2 z'⟩ : I)))
  refine ((h.hasGaussianLaw I).map_fun L).congr (.of_forall fun ω => ?_)
  refine Prod.ext ?_ rfl
  simp only [L, L₁, ContinuousLinearMap.prod_apply, _root_.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, LowerBlock.u, Pi.smul_apply, Matrix.mulVec, dotProduct, mul_sum, mul_assoc, Finset.restrict_def]

private theorem measurable_u (t : ℝ) (x : TorusSite B.N) : Measurable fun k : B.Fld => B.u t k x := by
  change Measurable fun k : B.Fld => (B.d t)⁻¹ * ∑ w, B.mat (B.symF t) x w * k w
  fun_prop

section

variable (hr : 0 < B.r₀)

include hr

private theorem rpow_half (t a : ℝ) : (B.len t ^ (-(a / 2))) ^ 2 = B.len t ^ (-a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (B.len_pos hr t).le]
  congr 1
  push_cast
  ring

/-- `r_s^{-3} ≤ r_t^{-(3-α)/2} r_s^{-(3+α)/2}`. -/
private theorem len_split {s t : ℝ} (hst : s ≤ t) (hα : B.α ≤ 3) : B.len s ^ (-3 : ℝ) ≤ B.len t ^ (-((3 - B.α) / 2)) * B.len s ^ (-((3 + B.α) / 2)) := by
  have hl := B.len_pos hr s
  have h1 : B.len s ^ (-3 : ℝ) = B.len s ^ (-((3 - B.α) / 2)) * B.len s ^ (-((3 + B.α) / 2)) := by
    rw [← Real.rpow_add hl]
    congr 1
    ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (B.len_pos hr t) (len_anti hr hst) (by linarith)) (Real.rpow_nonneg hl.le _)

end

/-- The scale of `h_s(z) h_s(z')`, seen from `x`. -/
private theorem scale_le (h : Bounds B F) {s : ℝ} (hs : 0 ≤ s) (k : B.Fld) (x z z' : TorusSite B.N) :
    (F * B.len s ^ (-((3 + B.α) / 2)) * B.ρ 0 k z ^ 9) * (F * B.len s ^ (-((3 + B.α) / 2)) * B.ρ 0 k z' ^ 9) ≤
      F ^ 2 * B.ρ 0 k x ^ 18 * B.len s ^ (-(3 + B.α)) * (wt (B.len s) (x - z) ^ 20 * wt (B.len s) (x - z') ^ 20) := by
  have hr := h.r_pos
  have hl := B.len_pos hr s
  have hF := h.one_le
  have hslow := slowlyVarying_rho hr hl (len_anti hr hs) k
  have h1 (w : TorusSite B.N) : B.ρ 0 k w ^ 9 ≤ B.ρ 0 k x ^ 9 * wt (B.len s) (x - w) ^ 20 := by
    have h2 := hslow.pow_le 9 w x
    rw [wt_sub_comm] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_wt hl _) (by norm_num)) (pow_nonneg (hslow.pos x).le 9))
  have h3 := hslow.pos
  have h4 : 0 < B.len s ^ (-((3 + B.α) / 2)) := Real.rpow_pos_of_pos hl _
  have hz := h3 z
  have hz' := h3 z'
  have hx := h3 x
  rw [← rpow_half hr s (3 + B.α)]
  calc _ ≤ (F * B.len s ^ (-((3 + B.α) / 2)) * (B.ρ 0 k x ^ 9 * wt (B.len s) (x - z) ^ 20)) * (F * B.len s ^ (-((3 + B.α) / 2)) * (B.ρ 0 k x ^ 9 * wt (B.len s) (x - z') ^ 20)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h1 z) (by positivity)) (mul_le_mul_of_nonneg_left (h1 z') (by positivity)) (by positivity) (by have := wt_pos hl (x - z); positivity)
    _ = _ := by ring

/-- One scale for each variable. -/
private theorem var_scale {F r ρ V : ℝ} (hF : 1 ≤ F) (hρ : 1 ≤ ρ) (hV : V ≤ F * r ^ 2) : V ≤ (F * r * ρ ^ 9) ^ 2 := by
  have h1 : F ≤ F ^ 2 := le_self_pow₀ hF two_ne_zero
  have h2 : 1 ≤ (ρ ^ 9) ^ 2 := one_le_pow₀ (one_le_pow₀ hρ)
  calc V ≤ F ^ 2 * r ^ 2 * 1 := by rw [mul_one]; exact hV.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg r))
    _ ≤ F ^ 2 * r ^ 2 * (ρ ^ 9) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **The mean of `u_t(x)² h_s(z) h_s(z')`.** -/
theorem pairing (h : Bounds B F) {k : B.Fld} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld} (hch : B.IsChainFrom 0 k φ H P) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ B.last) (x : TorusSite B.N) :
    ∃ a : B.Fld, ∀ z z', Integrable (fun ω => B.u t (B.path H ω t) x ^ 2 * (B.path H ω s z * B.path H ω s z')) P ∧
      |∫ ω, B.u t (B.path H ω t) x ^ 2 * (B.path H ω s z * B.path H ω s z') ∂P - (a (z - z') + 2 * (B.op (B.symCov s t) (x - z) * B.op (B.symCov s t) (x - z')))| ≤
        501 * (B.ε + Real.exp (-((3 - B.α) * s / 2))) * (F ^ 4 * B.len t ^ (-(3 - B.α)) * B.ρ 0 k x ^ 36) * B.len s ^ (-(3 + B.α)) * (wt (B.len s) (x - z) ^ 20 * wt (B.len s) (x - z') ^ 20) := by
  have hr := h.r_pos
  have hε := h.ε_pos
  have hε1 : B.ε ≤ 1 / 5 := h.ε_le.trans (by norm_num)
  have hα := alpha_bounds hε hε1
  have ht0 : 0 ≤ t := hs.trans hst
  have hsm : s ∈ Set.Icc 0 B.last := ⟨hs, hst.trans ht⟩
  obtain ⟨Q, hQ⟩ := exists_free h hch
  obtain ⟨hG, -, hcov, -⟩ := (freeChain B hε hε1 h.param hr).2 k Ω P φ H hch Q hQ
  set g : B.Fld := B.op (fun X => (B.symD s X - B.symD 0 X) * (B.symA X + B.symD s X) * B.symG 0 X) with hg
  set v := Var[fun ω => B.u t (Q ω t) x; P] + (∫ ω, B.u t (Q ω t) x ∂P) ^ 2 with hv
  refine ⟨fun w => v * g w, fun z z' => ?_⟩
  have hF := h.one_le
  have hF0 : 0 < F := one_pos.trans_le hF
  have hρ (w : TorusSite B.N) : 1 ≤ B.ρ 0 k w := one_le_rho hr 0 k w
  have hρ0 (w : TorusSite B.N) : 0 < B.ρ 0 k w := one_pos.trans_le (hρ w)
  have hlt : 0 < B.len t ^ (-((3 - B.α) / 2)) := Real.rpow_pos_of_pos (B.len_pos hr t) _
  have hls : 0 < B.len s ^ (-((3 + B.α) / 2)) := Real.rpow_pos_of_pos (B.len_pos hr s) _
  have ft := h.free t ⟨ht0, ht⟩ k x Ω P φ H hch Q hQ
  have fs (w : TorusSite B.N) := h.free s hsm k w Ω P φ H hch Q hQ
  have hmem {τ : ℝ} (hτ : 0 ≤ τ) : Measurable (H (B.len τ)) := hch.measurable_obs _ ⟨B.len_pos hr τ, ENNReal.ofReal_le_ofReal (len_anti hr hτ)⟩
  set η := Real.exp (-((3 - B.α) * s / 2)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η ≤ 1 := by
    have := mul_nonneg (by linarith : 0 ≤ 3 - B.α) hs
    exact Real.exp_le_one_iff.2 (by linarith)
  have cX (w : TorusSite B.N) : cov[fun ω => B.u t (Q ω t) x, fun ω => Q ω s w; P] = B.op (B.symCov s t) (x - w) := by
    rw [covariance_comm]
    exact (hcov s t hs hst x w).2
  have cY : cov[fun ω => Q ω s z, fun ω => Q ω s z'; P] = g (z - z') := by
    rw [(hcov s s hs le_rfl z' z).1, ← hg, ← neg_sub z z']
    exact torusLaplaceKernel_neg _ _
  have cB (w : TorusSite B.N) : |cov[fun ω => B.u t (Q ω t) x, fun ω => Q ω s w; P]| ≤ (F * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ^ 9) * (F * B.len s ^ (-((3 + B.α) / 2)) * B.ρ 0 k w ^ 9) := by
    rw [cX]
    refine (h.cov s t hs hst ht _).trans ((mul_le_mul_of_nonneg_left (len_split hr hst (by linarith)) hF0.le).trans ?_)
    have h1 : 1 ≤ B.ρ 0 k x ^ 9 * B.ρ 0 k w ^ 9 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hρ x)) (one_le_pow₀ (hρ w))
    have h2 : 0 < F * (B.len t ^ (-((3 - B.α) / 2)) * B.len s ^ (-((3 + B.α) / 2))) := by positivity
    calc _ ≤ F * (B.len t ^ (-((3 - B.α) / 2)) * B.len s ^ (-((3 + B.α) / 2))) * (F * (B.ρ 0 k x ^ 9 * B.ρ 0 k w ^ 9)) := le_mul_of_one_le_right h2.le (one_le_mul_of_one_le_of_one_le hF h1)
      _ = _ := by ring
  have key := mean_compare (P := P) (U := fun ω => B.u t (B.path H ω t) x) (V := fun ω => B.path H ω s z) (W := fun ω => B.path H ω s z') (A := F * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ^ 9)
    (D := F * B.len s ^ (-((3 + B.α) / 2)) * B.ρ 0 k z ^ 9) (E := F * B.len s ^ (-((3 + B.α) / 2)) * B.ρ 0 k z' ^ 9) (ε := B.ε) (η := η)
    (by have := hρ0 x; positivity) (by have := hρ0 z; positivity) (by have := hρ0 z'; positivity) hε (by linarith) hη0.le hη1 (gaussian_triple hG hs ht0 x z z')
    ((measurable_u t x).comp (hmem ht0)).aestronglyMeasurable ((measurable_pi_apply z).comp (hmem hs)).aestronglyMeasurable ((measurable_pi_apply z').comp (hmem hs)).aestronglyMeasurable
    ⟨ft.u.1, ft.u.2.trans_eq (by ring)⟩ ⟨(fs z).obs.1, (fs z).obs.2.trans_eq (by ring)⟩ ⟨(fs z').obs.1, (fs z').obs.2.trans_eq (by ring)⟩
    (ft.mean_u.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (hρ x) (by norm_num)) (by positivity)))
    ((fs z).mean.trans ((mul_le_mul_of_nonneg_left (le_self_pow₀ (n := 9) (hρ z) (by norm_num)) (by positivity)).trans_eq (by ring)))
    ((fs z').mean.trans ((mul_le_mul_of_nonneg_left (le_self_pow₀ (n := 9) (hρ z') (by norm_num)) (by positivity)).trans_eq (by ring)))
    (var_scale hF (hρ x) (by rw [rpow_half hr]; exact ft.var_u)) (var_scale hF (hρ z) (by rw [rpow_half hr]; exact (fs z).var)) (var_scale hF (hρ z') (by rw [rpow_half hr]; exact (fs z').var))
    (cB z) (cB z')
  refine ⟨key.1, ?_⟩
  have h3 := key.2
  rw [cY, cX, cX, ← hv] at h3
  refine h3.trans ?_
  have h4 : (F * B.len t ^ (-((3 - B.α) / 2)) * B.ρ 0 k x ^ 9) ^ 2 = F ^ 2 * B.len t ^ (-(3 - B.α)) * B.ρ 0 k x ^ 18 := by rw [← rpow_half hr t (3 - B.α)]; ring
  rw [h4]
  have h5 : 0 < B.len t ^ (-(3 - B.α)) := Real.rpow_pos_of_pos (B.len_pos hr t) _
  have h6 := hρ0 x
  calc _ ≤ 501 * (B.ε + η) * ((F ^ 2 * B.len t ^ (-(3 - B.α)) * B.ρ 0 k x ^ 18) * (F ^ 2 * B.ρ 0 k x ^ 18 * B.len s ^ (-(3 + B.α)) * (wt (B.len s) (x - z) ^ 20 * wt (B.len s) (x - z') ^ 20))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (scale_le h hs k x z z') (by positivity)) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.LongWave
