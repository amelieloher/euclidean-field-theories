module

public import SigmaModel.Proofs.Obs.EdgeLift.Division
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The zero mode of the preliminary edge lift (EdgeLift, L869)
-/

@[expose] public section

namespace SigmaModel.ObsEdgeLift

open Bg Filter Set
open scoped Topology

abbrev realMomentum (p : Fin 2 → ℝ) : Momentum := fun i => (p i : ℂ)

private def ray (v : Fin 2 → ℝ) (t : ℝ) : Momentum :=
  realMomentum (t • v)

private theorem ray_continuous (v : Fin 2 → ℝ) : Continuous (ray v) := by
  apply continuous_pi
  intro i
  change Continuous (fun t : ℝ => ((t * v i : ℝ) : ℂ))
  fun_prop

private theorem ray_zero (v : Fin 2 → ℝ) : ray v 0 = 0 := by
  ext i
  simp [ray, realMomentum]

private theorem along_ray {a : ℝ} {g : Momentum → ℂ} (ha : 0 < a)
    (hg : ContinuousOn g (momentumStrip a)) (v : Fin 2 → ℝ) :
    Tendsto (fun t => g (ray v t)) (𝓝[≠] (0 : ℝ)) (𝓝 (g 0)) := by
  have h := (ray_continuous v).continuousAt (x := (0 : ℝ))
  have hz := hg.continuousAt ((KernelDivision.isOpen_momentumStrip a).mem_nhds
    (zero_mem_strip ha))
  rw [ContinuousAt, ray_zero] at h
  exact hz.tendsto.comp (h.mono_left nhdsWithin_le_nhds)

private theorem forward_ray_slope (v : Fin 2 → ℝ) (i : Fin 2) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * forward (ray v t) i) (𝓝[≠] 0)
      (𝓝 (Complex.I * (v i : ℂ))) := by
  have h₁ : HasDerivAt (fun t : ℝ => (t : ℂ) * (v i : ℂ)) (v i : ℂ) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (v i : ℂ)
  have h₂ := (h₁.const_mul Complex.I).cexp
  simpa [ray, realMomentum, forward, Complex.real_smul, Pi.smul_apply, smul_eq_mul] using
    h₂.tendsto_slope_zero

def QuarticAtZero (f : Momentum → ℂ) (B : ℝ) : Prop :=
  ∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) →
    ‖f (realMomentum p)‖ ≤ B * (∑ i, p i ^ 2) ^ 2

theorem QuarticAtZero.zero {f : Momentum → ℂ} {B : ℝ} (h : QuarticAtZero f B) :
    f 0 = 0 := by
  apply norm_le_zero_iff.mp
  have h0 : realMomentum (0 : Fin 2 → ℝ) = 0 := by
    ext i
    simp [realMomentum]
  simpa [h0] using h 0 (fun i => by simpa using Real.pi_pos.le)

private theorem eventually_small_ray (v : Fin 2 → ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, |t * v i| ≤ Real.pi := by
  have h (i : Fin 2) : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t * v i| ≤ Real.pi := by
    have hc : ContinuousAt (fun t : ℝ => |t * v i|) 0 := by fun_prop
    exact (hc.eventually_lt continuousAt_const (by simpa using Real.pi_pos)).mono
      fun _ ht => ht.le
  exact ((Filter.eventually_all.mpr h)).filter_mono nhdsWithin_le_nhds

private theorem quartic_div_tends_zero {f : Momentum → ℂ} {B : ℝ} (hf : QuarticAtZero f B)
    (v : Fin 2 → ℝ) (n : ℕ) (hn : n < 4) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ ^ n * f (ray v t)) (𝓝[≠] 0) (𝓝 0) := by
  let K := B * (∑ i, v i ^ 2) ^ 2
  have hn' : 0 < 4 - n := Nat.sub_pos_of_lt hn
  have hcont : ContinuousAt (fun t : ℝ => K * |t| ^ (4 - n)) 0 := by fun_prop
  have hlim : Tendsto (fun t : ℝ => K * |t| ^ (4 - n)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [ContinuousAt, zero_pow hn'.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_small_ray v, self_mem_nhdsWithin] with t ht hne
  have ht0 : t ≠ 0 := hne
  have hnorm : ‖(t : ℂ)⁻¹ ^ n‖ = |t|⁻¹ ^ n := by
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hsum : (∑ i, (t * v i) ^ 2) = t ^ 2 * ∑ i, v i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_pow _ _ _
  have ht4 : (t ^ 2) ^ 2 = |t| ^ 4 := by
    rw [← sq_abs t]
    ring
  have hbound : ‖f (ray v t)‖ ≤ K * |t| ^ 4 := by
    have h := hf (t • v) ht
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hsum, mul_pow, ht4] at h
    exact h.trans_eq (by unfold K; ring)
  rw [norm_mul, hnorm]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  conv_lhs => rw [← Nat.add_sub_of_le hn.le, pow_add]
  rw [← mul_assoc, mul_comm (|t|⁻¹ ^ n) K, mul_assoc, ← mul_assoc _ (|t| ^ n),
    ← mul_pow, inv_mul_cancel₀ (abs_ne_zero.mpr ht0), one_pow, one_mul]

theorem firstDivision_zero {a B : ℝ} {f : Momentum → ℂ} {g : Fin 2 → Momentum → ℂ}
    (ha : 0 < a) (hf : QuarticAtZero f B)
    (hg : ∀ i, ContinuousOn (g i) (momentumStrip a))
    (he : ∀ p ∈ momentumStrip a, (∑ i, forward p i * g i p) = f p) :
    ∀ i, g i 0 = 0 := by
  intro i
  let v : Fin 2 → ℝ := Pi.single i 1
  have h₁ := (forward_ray_slope v i).mul (along_ray ha (hg i) v)
  have h₂ := quartic_div_tends_zero hf v 1 (by decide)
  have heq (t : ℝ) : (t : ℂ)⁻¹ * forward (ray v t) i * g i (ray v t) =
      (t : ℂ)⁻¹ ^ 1 * f (ray v t) := by
    have h := he (ray v t) (real_mem_strip ha (t • v))
    rw [← h, pow_one, Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      simp [forward, ray, realMomentum, v, Pi.single_eq_of_ne hji]
    · simp
  have hz := tendsto_nhds_unique (h₁.congr' (Eventually.of_forall heq)) h₂
  simp only [v, Pi.single_eq_same, Complex.ofReal_one, mul_one] at hz
  exact (mul_eq_zero.mp hz).resolve_left Complex.I_ne_zero

theorem secondDivision_zero {a B : ℝ} {f : Momentum → ℂ}
    {g : Fin 2 → Fin 2 → Momentum → ℂ}
    (ha : 0 < a) (hf : QuarticAtZero f B)
    (hg : ∀ i j, ContinuousOn (g i j) (momentumStrip a))
    (he : ∀ p ∈ momentumStrip a, (∑ i, ∑ j, forward p i * forward p j * g i j p) = f p) :
    ∀ i j, g i j 0 + g j i 0 = 0 := by
  have hq (v : Fin 2 → ℝ) :
      (∑ i, ∑ j, (Complex.I * (v i : ℂ)) * (Complex.I * (v j : ℂ)) * g i j 0) = 0 := by
    have h₁ : Tendsto (fun t : ℝ => ∑ i, ∑ j, ((t : ℂ)⁻¹ * forward (ray v t) i) *
        ((t : ℂ)⁻¹ * forward (ray v t) j) * g i j (ray v t)) (𝓝[≠] 0)
        (𝓝 (∑ i, ∑ j, (Complex.I * (v i : ℂ)) * (Complex.I * (v j : ℂ)) * g i j 0)) := by
      apply tendsto_finsetSum _ _
      intro i _
      apply tendsto_finsetSum _ _
      intro j _
      exact ((forward_ray_slope v i).mul (forward_ray_slope v j)).mul (along_ray ha (hg i j) v)
    apply tendsto_nhds_unique (h₁.congr' (Eventually.of_forall ?_))
      (quartic_div_tends_zero hf v 2 (by decide))
    intro t
    have h := he (ray v t) (real_mem_strip ha (t • v))
    rw [← h]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hdiag (i : Fin 2) : g i i 0 = 0 := by
    have h := hq (Pi.single i 1)
    rw [Finset.sum_eq_single i] at h
    · rw [Finset.sum_eq_single i] at h
      · simpa [mul_assoc, Complex.I_mul_I] using h
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have hoff : g 0 1 0 + g 1 0 0 = 0 := by
    have h := hq 1
    simp only [Fin.sum_univ_two, Pi.one_apply, Complex.ofReal_one, mul_one, Complex.I_mul_I,
      hdiag, neg_one_mul, neg_zero, zero_add, add_zero] at h
    rw [← neg_add, neg_eq_zero] at h
    exact h
  intro i j
  fin_cases i <;> fin_cases j
  · simp [hdiag]
  · exact hoff
  · rw [add_comm]; exact hoff
  · simp [hdiag]

end SigmaModel.ObsEdgeLift
