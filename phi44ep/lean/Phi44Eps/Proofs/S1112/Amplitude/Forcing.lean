module

public import Phi44Eps.Proofs.S1112.Amplitude.Solve
import Phi44Eps.Proofs.S1112.Amplitude.Continuity
import Phi44Eps.Proofs.S1112.Amplitude.Decay
import Phi44Eps.Proofs.S1112.Amplitude.Fixed
import Phi44Eps.Proofs.S1112.Amplitude.Limits
import Phi44Eps.Proofs.S1112.Amplitude.Transforms
import Phi44Eps.Proofs.S1112.Free.Increment
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# The leading term of `𝒮_r`

Paper `paper/phi44eps.tex`, the step after e.ampl.leading (lines 4541–4552): the traces of `𝒱_{2,r}` and of `𝒱_{3,r}` at the orders `g_*` and `g_*²`, and the leading term of the transform of `𝒮_r`. The constant term, which contains
the limit of `ε/g_*`, is found from the zero total mass of `𝒮_r`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open CovFlow

variable {C r : ℝ} {m : ℕ}

/-- The product of the transforms of four outer lines at `ε = 0`. -/
@[expose] noncomputable def legs (r : ℝ) (q : Fin 4 → Space) : ℝ := freeCutFourier 0 r (q 0) * freeCutFourier 0 r (q 1) * freeCutFourier 0 r (q 2) * freeCutFourier 0 r (q 3)

/-- The transform `(2π)⁻³ ∫ Q̂_r(k) 𝒢̂_r(k)² dk` of the differentiated line at the origin. -/
@[expose] noncomputable def lineRate (r : ℝ) : ℝ := (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2

/-- The transform `(2π)⁻³ ∫ Q̂_r(k) 𝒢̂_r(k)² 𝒢̂_r(p+k) dk` of the bubble with one line differentiated. -/
@[expose] noncomputable def bubbleRate (r : ℝ) (p : Space) : ℝ := (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (p + k)

theorem freeCutFourier_neg (ε r : ℝ) (q : Space) : freeCutFourier ε r (-q) = freeCutFourier ε r q := by simp only [freeCutFourier, norm_neg]

theorem legs_pos (hr : 0 < r) (q : Fin 4 → Space) : 0 < legs r q := by
  have h (i : Fin 4) := FreeField.freeCutFourier_pos le_rfl zero_lt_one hr (q i)
  exact mul_pos (mul_pos (mul_pos (h 0) (h 1)) (h 2)) (h 3)

theorem integrable_line (hr : 0 < r) : Integrable fun k : Space => cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 := by
  refine (integrable_cutDensityFourier 0 hr).mul_bdd (c := ((cutMass 0 r)⁻¹) ^ 2) ((FreeField.aestronglyMeasurable_freeCutFourier le_rfl zero_lt_one hr).pow 2) (.of_forall fun k => ?_)
  have h := FreeField.freeCutFourier_pos le_rfl zero_lt_one hr k
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ h.le (FreeField.freeCutFourier_le le_rfl zero_lt_one hr k) 2

theorem integrable_bubble (hr : 0 < r) (p : Space) : Integrable fun k : Space => cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (p + k) := by
  refine (integrable_line hr).mul_bdd (c := (cutMass 0 r)⁻¹)
    ((FreeField.aestronglyMeasurable_freeCutFourier le_rfl zero_lt_one hr).comp_measurePreserving (measurePreserving_add_left volume p)) (.of_forall fun k => ?_)
  rw [Real.norm_of_nonneg (FreeField.freeCutFourier_pos le_rfl zero_lt_one hr _).le]
  exact FreeField.freeCutFourier_le le_rfl zero_lt_one hr _

private theorem bubble_neg_fun (r : ℝ) (p k : Space) :
    cutDensityFourier 0 r (-k) * freeCutFourier 0 r (-k) ^ 2 * freeCutFourier 0 r (p + -k) = cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (p - k) := by
  rw [cutDensityFourier_neg, freeCutFourier_neg, sub_eq_add_neg]

theorem integrable_bubble_sub (hr : 0 < r) (p : Space) : Integrable fun k : Space => cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (p - k) := by
  simpa only [bubble_neg_fun] using (integrable_bubble hr p).comp_neg

private theorem bubbleRate_def (r : ℝ) (p : Space) : bubbleRate r p = (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (p + k) := rfl

theorem bubbleRate_eq_sub (r : ℝ) (p : Space) : bubbleRate r p = (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (p - k) := by
  have h := integral_neg_eq_self (fun k : Space => cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (p + k)) volume
  simp only [bubble_neg_fun] at h
  rw [bubbleRate, h]

/-! ### The traces -/

private theorem measurable_line (μ : Measure (Fin (m + 2) → Space)) [IsFiniteMeasure μ] (c : ℝ) (q : Fin m → Space) : AEStronglyMeasurable (fun k : Space => configFourier μ (closeLine q k) / c) volume :=
  (((continuous_configFourier μ).comp (continuous_closeLine q)).div_const c).aestronglyMeasurable

/-- The trace of one local vertex. -/
theorem tendsto_trace₂ (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) (q : Space) :
    Tendsto (fun ε => trace₂ ε r q / fixedCoupling ε) (𝓝[>] 0) (𝓝 (6 * freeCutFourier 0 r q ^ 2 * lineRate r)) := by
  obtain ⟨B, hB⟩ := exists_abs_V_le hS hr (n := 2) (.inl rfl)
  have hs (k : Space) : ∑ i, closeLine ![q, -q] k i = 0 := by simp [sum_closeLine]
  have h := (tendsto_trace hr (f := fun ε k => configFourier (fixedCutShape ε 2 r) (closeLine ![q, -q] k) / fixedCoupling ε) (fun k => tendsto_V₂ hS hr (hs k))
    (hS.mono fun ε H => by have := H.finV 2 (by norm_num) r; exact measurable_line (m := 2) _ _ _) (hB.mono fun ε h k => by simpa using h (closeLine ![q, -q] k))).2
  have e (k : Space) : 6 * ∏ i, freeCutFourier 0 r (closeLine ![q, -q] k i) = 6 * freeCutFourier 0 r q ^ 2 * freeCutFourier 0 r k ^ 2 := by
    rw [Fin.prod_univ_four]
    have e0 : closeLine ![q, -q] k 0 = q := rfl
    have e1 : closeLine ![q, -q] k 1 = -q := rfl
    have e2 : closeLine ![q, -q] k 2 = k := rfl
    have e3 : closeLine ![q, -q] k 3 = -k := rfl
    rw [e0, e1, e2, e3, freeCutFourier_neg, freeCutFourier_neg]
    ring
  have e' : (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * (6 * ∏ i, freeCutFourier 0 r (closeLine ![q, -q] k i)) = 6 * freeCutFourier 0 r q ^ 2 * lineRate r := by
    have e2 (k : Space) : cutDensityFourier 0 r k * (6 * ∏ i, freeCutFourier 0 r (closeLine ![q, -q] k i)) = 6 * freeCutFourier 0 r q ^ 2 * (cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2) := by
      rw [e]
      ring
    simp only [e2]
    rw [lineRate, integral_const_mul]
    ring
  rw [e'] at h
  refine h.congr' (hS.mono fun ε H => ?_)
  have := H.finV 2 (by norm_num) r
  simp only [trace₂, measureFourier_pairTrace (H.flow.density_nonneg hr) hr, ← mul_div_assoc, integral_div]

private theorem splits_eq : tripleSplits = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {0, 1, 5}, {0, 2, 5}, {0, 3, 5}, {0, 4, 5}} := by decide

private theorem sum_splits (f : Finset (Fin 6) → ℝ) : ∑ B ∈ tripleSplits, f B =
    f {0, 1, 2} + f {0, 1, 3} + f {0, 2, 3} + f {0, 1, 4} + f {0, 2, 4} + f {0, 3, 4} + f {0, 1, 5} + f {0, 2, 5} + f {0, 3, 5} + f {0, 4, 5} := by
  rw [splits_eq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  ring

private theorem sum_three {i j l : Fin 6} (h1 : i ∉ ({j, l} : Finset (Fin 6))) (h2 : j ∉ ({l} : Finset (Fin 6))) (v : Fin 6 → Space) : ∑ a ∈ ({i, j, l} : Finset (Fin 6)), v a = v i + v j + v l := by
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]

/-- The integrand of the trace of two local vertices. -/
private theorem pair_line (r : ℝ) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) (k : Space) :
    cutDensityFourier 0 r k * (36 * ∑ B ∈ tripleSplits, (∏ i, freeCutFourier 0 r (closeLine q k i)) * freeCutFourier 0 r (∑ i ∈ B, closeLine q k i)) =
      36 * legs r q * ((freeCutFourier 0 r (q 0) + freeCutFourier 0 r (q 1) + freeCutFourier 0 r (q 2) + freeCutFourier 0 r (q 3)) * (cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2) +
        ((cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (q 0 + q 1 + k) + cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (q 0 + q 2 + k) +
          cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (q 0 + q 3 + k)) +
        (cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (q 0 + q 1 - k) + cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (q 0 + q 2 - k) +
          cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * freeCutFourier 0 r (q 0 + q 3 - k)))) := by
  have e0 : closeLine q k (0 : Fin 6) = q 0 := rfl
  have e1 : closeLine q k (1 : Fin 6) = q 1 := rfl
  have e2 : closeLine q k (2 : Fin 6) = q 2 := rfl
  have e3 : closeLine q k (3 : Fin 6) = q 3 := rfl
  have e4 : closeLine q k (4 : Fin 6) = k := rfl
  have e5 : closeLine q k (5 : Fin 6) = -k := rfl
  have hp : ∏ i : Fin 6, freeCutFourier 0 r (closeLine q k i) = legs r q * freeCutFourier 0 r k ^ 2 := by
    rw [Fin.prod_univ_six, e0, e1, e2, e3, e4, e5, freeCutFourier_neg 0 r k, legs]
    ring
  rw [Fin.sum_univ_four] at hq
  have s1 : freeCutFourier 0 r (q 0 + q 1 + q 2) = freeCutFourier 0 r (q 3) := by rw [eq_neg_of_add_eq_zero_left hq, freeCutFourier_neg]
  have s2 : freeCutFourier 0 r (q 0 + q 1 + q 3) = freeCutFourier 0 r (q 2) := by
    rw [eq_neg_of_add_eq_zero_left (show q 0 + q 1 + q 3 + q 2 = 0 by rw [← hq]; abel), freeCutFourier_neg]
  have s3 : freeCutFourier 0 r (q 0 + q 2 + q 3) = freeCutFourier 0 r (q 1) := by
    rw [eq_neg_of_add_eq_zero_left (show q 0 + q 2 + q 3 + q 1 = 0 by rw [← hq]; abel), freeCutFourier_neg]
  have s4 : q 0 + k + -k = q 0 := by abel
  rw [hp, ← Finset.mul_sum, sum_splits]
  repeat rw [sum_three (by decide) (by decide)]
  simp only [e0, e1, e2, e3, e4, e5, s1, s2, s3, s4, ← sub_eq_add_neg]
  ring

/-- The trace of two local vertices. -/
theorem tendsto_trace₃ (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) :
    Tendsto (fun ε => trace₃ ε r q / fixedCoupling ε ^ 2) (𝓝[>] 0)
      (𝓝 (36 * legs r q * ((freeCutFourier 0 r (q 0) + freeCutFourier 0 r (q 1) + freeCutFourier 0 r (q 2) + freeCutFourier 0 r (q 3)) * lineRate r +
        2 * (bubbleRate r (q 0 + q 1) + bubbleRate r (q 0 + q 2) + bubbleRate r (q 0 + q 3))))) := by
  obtain ⟨B, hB⟩ := exists_abs_V_le hS hr (n := 3) (.inr rfl)
  have hs (k : Space) : ∑ i, closeLine q k i = 0 := by rw [sum_closeLine, hq]
  have h := (tendsto_trace hr (f := fun ε k => configFourier (fixedCutShape ε 3 r) (closeLine q k) / fixedCoupling ε ^ 2) (fun k => tendsto_V₃ hS hr (hs k))
    (hS.mono fun ε H => by have := H.finV 3 (by norm_num) r; exact measurable_line (m := 4) _ _ _) (hB.mono fun ε h k => h (closeLine q k))).2
  simp only [pair_line r hq] at h
  have i0 := (integrable_line hr).const_mul (freeCutFourier 0 r (q 0) + freeCutFourier 0 r (q 1) + freeCutFourier 0 r (q 2) + freeCutFourier 0 r (q 3))
  have j1 := integrable_bubble hr (q 0 + q 1)
  have j2 := integrable_bubble hr (q 0 + q 2)
  have j3 := integrable_bubble hr (q 0 + q 3)
  have l1 := integrable_bubble_sub hr (q 0 + q 1)
  have l2 := integrable_bubble_sub hr (q 0 + q 2)
  have l3 := integrable_bubble_sub hr (q 0 + q 3)
  rw [integral_const_mul, integral_add i0 (((j1.fun_add j2).fun_add j3).fun_add ((l1.fun_add l2).fun_add l3)), integral_const_mul, integral_add ((j1.fun_add j2).fun_add j3) ((l1.fun_add l2).fun_add l3),
    integral_add (j1.fun_add j2) j3, integral_add j1 j2, integral_add (l1.fun_add l2) l3, integral_add l1 l2] at h
  have e := h.congr' (hS.mono fun ε H => (by
    have := H.finV 3 (by norm_num) r
    simp only [trace₃, configFourier_trace (H.flow.density_nonneg hr) hr, ← mul_div_assoc, integral_div] : _ = trace₃ ε r q / fixedCoupling ε ^ 2))
  refine limit_eq e ?_
  have b1 := bubbleRate_eq_sub r (q 0 + q 1)
  have b2 := bubbleRate_eq_sub r (q 0 + q 2)
  have b3 := bubbleRate_eq_sub r (q 0 + q 3)
  have c1 := bubbleRate_def r (q 0 + q 1)
  have c2 := bubbleRate_def r (q 0 + q 2)
  have c3 := bubbleRate_def r (q 0 + q 3)
  rw [lineRate]
  linear_combination (-36 * legs r q) * (b1 + b2 + b3 + c1 + c2 + c3)

/-! ### The forcing term -/

/-- **The leading term of `𝒮̂_r`.** -/
theorem tendsto_S (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) {q : Fin 4 → Space} (hq : ∑ i, q i = 0) :
    Tendsto (fun ε => signedConfigFourier (vertexForcing ε r) q / fixedCoupling ε ^ 2) (𝓝[>] 0)
      (𝓝 (-36 * legs r q * ((bubbleRate r (q 0 + q 1) - bubbleRate r 0) + (bubbleRate r (q 0 + q 2) - bubbleRate r 0) + (bubbleRate r (q 0 + q 3) - bubbleRate r 0)))) := by
  set κ : ℝ := (2 * Real.pi ^ 2 / 9)⁻¹
  have main {q : Fin 4 → Space} (hq : ∑ i, q i = 0) : Tendsto (fun ε => signedConfigFourier (vertexForcing ε r) q / fixedCoupling ε ^ 2) (𝓝[>] 0)
      (𝓝 (6 * κ * legs r q - 36 * legs r q * (bubbleRate r (q 0 + q 1) + bubbleRate r (q 0 + q 2) + bubbleRate r (q 0 + q 3)))) := by
    have p (i : Fin 4) := tendsto_P hS hr (q i)
    have t (i : Fin 4) := tendsto_trace₂ hS hr (q i)
    have t0 := (((t 0).mul (p 1)).mul (p 2)).mul (p 3)
    have t1 := (((p 0).mul (t 1)).mul (p 2)).mul (p 3)
    have t2 := (((p 0).mul (p 1)).mul (t 2)).mul (p 3)
    have t3 := (((p 0).mul (p 1)).mul (p 2)).mul (t 3)
    have h := (((tendsto_rpow_neg hr).const_mul 6).mul (((tendsto_div_coupling hS).mul ((((p 0).mul (p 1)).mul (p 2)).mul (p 3))).add ((((t0.add t1).add t2).add t3).const_mul (1 / 2)))).sub
      ((tendsto_trace₃ hS hr hq).const_mul (1 / 2))
    refine limit_eq (h.congr' (hS.mono fun ε H => ?_)) ?_
    · have hg := H.coupling_pos.ne'
      beta_reduce
      rw [H.S_eq hr hq]
      field_simp
    · rw [legs]
      ring
  have h0 : 6 * κ = 108 * bubbleRate r 0 := by
    have h1 := main (q := 0) (by simp)
    have h2 : Tendsto (fun ε => signedConfigFourier (vertexForcing ε r) (0 : Fin 4 → Space) / fixedCoupling ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' (hS.mono fun ε H => ?_)
      have h3 := H.abs_S_le hr (q := 0) (by simp)
      simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h3
      beta_reduce
      rw [abs_nonpos_iff.1 h3, zero_div]
    have h4 := tendsto_nhds_unique h1 h2
    simp only [Pi.zero_apply, add_zero] at h4
    have h5 := (legs_pos hr 0).ne'
    have h6 : legs r 0 * (6 * κ - 108 * bubbleRate r 0) = 0 := by linear_combination h4
    linarith [(mul_eq_zero.1 h6).resolve_left h5]
  refine limit_eq (main hq) ?_
  rw [h0]
  ring

end Phi44Eps.Proofs.SmallEps
