module

public import KPZ.Statements.Weak.TwoPoints

/-!
# Paper 1, Remark 6.7: elementary bounds on the kernels of `(e.ex.a)`

Each of the four kernels of `(e.ex.a)` (`paper-weak/sections/06-expansion.tex:72-75`) is
`1/(4πσ) + O(σ⁻² (1 + |y|² + |z|²))` (`06-expansion.tex:77`). We prove the bounds in the form
used for the integrability of `p_1(y) p_1(z) a(y,z)`.
-/

@[expose] public section

open MeasureTheory

namespace KPZ.Weak.TwoPoints

/-- The integrand of `(e.ex.a)` at `X = (y, z)`. -/
noncomputable def integrand (p : Plane × Plane) (σ : ℝ) : ℝ :=
  heatKernel (2 * (σ - 1)) (p.1 - p.2) - 2 * heatKernel (2 * σ - 1) p.1 -
    2 * heatKernel (2 * σ - 1) p.2 + 3 * heatKernel (2 * σ) 0

theorem twoPointsKernel_eq (y z : Plane) :
    twoPointsKernel y z = ∫ σ in Set.Ioi (1 : ℝ), integrand (y, z) σ := rfl

theorem heatKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : Plane) : 0 ≤ heatKernel t x := by
  unfold heatKernel
  positivity

theorem heatKernel_zero_eq (t : ℝ) : heatKernel t 0 = (2 * Real.pi * t)⁻¹ := by
  simp only [heatKernel, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero, mul_one]

theorem heatKernel_le_inv {t : ℝ} (ht : 0 < t) (x : Plane) :
    heatKernel t x ≤ (2 * Real.pi * t)⁻¹ := by
  unfold heatKernel
  have h : Real.exp (-‖x‖ ^ 2 / (2 * t)) ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
  have h0 : 0 ≤ (2 * Real.pi * t)⁻¹ := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h h0

/-- `|p_t(x) - (2π(t+c))⁻¹| ≤ (|x|² + c)/t²` for `t > 0`, `c ≥ 0`. -/
theorem abs_heatKernel_sub_le {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (x : Plane) :
    |heatKernel t x - (2 * Real.pi * (t + c))⁻¹| ≤ (‖x‖ ^ 2 + c) / t ^ 2 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set s := ‖x‖ ^ 2 / (2 * t) with hs
  have hs0 : 0 ≤ s := by positivity
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hs0)
  have he2 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
  have hk : heatKernel t x = (2 * Real.pi * t)⁻¹ * Real.exp (-s) := by
    simp only [heatKernel, hs, neg_div]
  rw [hk]
  have ha : (2 * Real.pi * t)⁻¹ - (2 * Real.pi * (t + c))⁻¹ =
      c / (2 * Real.pi * t * (t + c)) := by
    field_simp
    ring
  have hb : 0 ≤ c / (2 * Real.pi * t * (t + c)) := by positivity
  have hb' : c / (2 * Real.pi * t * (t + c)) ≤ c / t ^ 2 := by
    apply div_le_div_of_nonneg_left hc (by positivity)
    nlinarith [Real.two_le_pi, mul_pos ht ht, mul_nonneg (mul_nonneg hπ.le ht.le) hc]
  have hd : (2 * Real.pi * t)⁻¹ * Real.exp (-s) - (2 * Real.pi * (t + c))⁻¹ =
      c / (2 * Real.pi * t * (t + c)) - (2 * Real.pi * t)⁻¹ * (1 - Real.exp (-s)) := by
    rw [← ha]
    ring
  have hf0 : 0 ≤ (2 * Real.pi * t)⁻¹ * (1 - Real.exp (-s)) :=
    mul_nonneg (by positivity) (by linarith)
  have hf : (2 * Real.pi * t)⁻¹ * (1 - Real.exp (-s)) ≤ ‖x‖ ^ 2 / t ^ 2 := by
    calc (2 * Real.pi * t)⁻¹ * (1 - Real.exp (-s)) ≤ (2 * Real.pi * t)⁻¹ * s :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ‖x‖ ^ 2 / (4 * Real.pi * t ^ 2) := by rw [hs]; field_simp; ring
      _ ≤ ‖x‖ ^ 2 / t ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [Real.two_le_pi, sq_nonneg t])
  rw [hd, add_div]
  rw [abs_le]
  constructor <;> linarith

/-- The second and third kernels: `|p_{2σ-1}(y) - p_{2σ}(0)| ≤ (1 + |y|²)/σ²` for `σ ≥ 1`. -/
theorem abs_kernel_side_le {σ : ℝ} (hσ : 1 ≤ σ) (y : Plane) :
    |heatKernel (2 * σ - 1) y - heatKernel (2 * σ) 0| ≤ (1 + ‖y‖ ^ 2) / σ ^ 2 := by
  have h := abs_heatKernel_sub_le (t := 2 * σ - 1) (c := 1) (by linarith) zero_le_one y
  rw [show 2 * σ - 1 + 1 = 2 * σ by ring, ← heatKernel_zero_eq] at h
  refine h.trans ?_
  rw [add_comm (‖y‖ ^ 2)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-- The first kernel far from `σ = 1`: `|p_{2(σ-1)}(x) - p_{2σ}(0)| ≤ 2 (1 + |x|²)/σ²` for
`σ ≥ 2`. -/
theorem abs_kernel_diag_le {σ : ℝ} (hσ : 2 ≤ σ) (x : Plane) :
    |heatKernel (2 * (σ - 1)) x - heatKernel (2 * σ) 0| ≤ 2 * (1 + ‖x‖ ^ 2) / σ ^ 2 := by
  have h := abs_heatKernel_sub_le (t := 2 * (σ - 1)) (c := 2) (by linarith) zero_le_two x
  rw [show 2 * (σ - 1) + 2 = 2 * σ by ring, ← heatKernel_zero_eq] at h
  refine h.trans ?_
  have hσ2 : σ ^ 2 ≤ (2 * (σ - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc (‖x‖ ^ 2 + 2) / (2 * (σ - 1)) ^ 2 ≤ (‖x‖ ^ 2 + 2) / σ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hσ2
    _ ≤ 2 * (1 + ‖x‖ ^ 2) / σ ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖x‖]) (by positivity)

/-- The first kernel near `σ = 1`: `|p_{2(σ-1)}(x) - p_{2σ}(0)| ≤ p_{2(σ-1)}(x) + 1`. -/
theorem abs_kernel_diag_le_near {σ : ℝ} (hσ : 1 ≤ σ) (x : Plane) :
    |heatKernel (2 * (σ - 1)) x - heatKernel (2 * σ) 0| ≤ heatKernel (2 * (σ - 1)) x + 1 := by
  have h0 := heatKernel_nonneg (t := 2 * (σ - 1)) (by linarith) x
  have h1 : heatKernel (2 * σ) 0 ≤ 1 := by
    rw [heatKernel_zero_eq]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])
  have h2 := heatKernel_nonneg (t := 2 * σ) (by linarith) 0
  rw [abs_le]
  constructor <;> linarith

/-- The integrand is the first kernel minus twice the two others, all centred at `p_{2σ}(0)`. -/
theorem integrand_eq (p : Plane × Plane) (σ : ℝ) :
    integrand p σ = (heatKernel (2 * (σ - 1)) (p.1 - p.2) - heatKernel (2 * σ) 0) -
      2 * (heatKernel (2 * σ - 1) p.1 - heatKernel (2 * σ) 0) -
      2 * (heatKernel (2 * σ - 1) p.2 - heatKernel (2 * σ) 0) := by
  unfold integrand
  ring

/-- The bound of the integrand for `σ ≥ 2`. -/
theorem abs_integrand_le_far {σ : ℝ} (hσ : 2 ≤ σ) (p : Plane × Plane) :
    |integrand p σ| ≤ 10 * ((1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) / σ ^ 2 := by
  rw [integrand_eq]
  have h1 := abs_kernel_diag_le hσ (p.1 - p.2)
  have h2 := abs_kernel_side_le (by linarith : (1 : ℝ) ≤ σ) p.1
  have h3 := abs_kernel_side_le (by linarith : (1 : ℝ) ≤ σ) p.2
  have hn : ‖p.1 - p.2‖ ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * ‖p.2‖ ^ 2 := by
    nlinarith [norm_sub_le p.1 p.2, norm_nonneg (p.1 - p.2), norm_nonneg p.1, norm_nonneg p.2,
      sq_nonneg (‖p.1‖ - ‖p.2‖)]
  have hσ2 : 0 < σ ^ 2 := by positivity
  refine (abs_sub _ _ |>.trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul, abs_two]
  have key : 2 * (1 + ‖p.1 - p.2‖ ^ 2) / σ ^ 2 + 2 * ((1 + ‖p.1‖ ^ 2) / σ ^ 2) +
      2 * ((1 + ‖p.2‖ ^ 2) / σ ^ 2) ≤ 10 * ((1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) / σ ^ 2 := by
    have e : 2 * (1 + ‖p.1 - p.2‖ ^ 2) / σ ^ 2 + 2 * ((1 + ‖p.1‖ ^ 2) / σ ^ 2) +
        2 * ((1 + ‖p.2‖ ^ 2) / σ ^ 2) =
        (2 * (1 + ‖p.1 - p.2‖ ^ 2) + 2 * (1 + ‖p.1‖ ^ 2) + 2 * (1 + ‖p.2‖ ^ 2)) / σ ^ 2 := by
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ hσ2.le
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, mul_nonneg (sq_nonneg ‖p.1‖) (sq_nonneg ‖p.2‖)]
  linarith

/-- The bound of the integrand for `1 ≤ σ`. -/
theorem abs_integrand_le_near {σ : ℝ} (hσ : 1 ≤ σ) (p : Plane × Plane) :
    |integrand p σ| ≤ heatKernel (2 * (σ - 1)) (p.1 - p.2) +
      5 * ((1 + ‖p.1‖ ^ 2) * (1 + ‖p.2‖ ^ 2)) := by
  rw [integrand_eq]
  have h1 := abs_kernel_diag_le_near hσ (p.1 - p.2)
  have h2 := (abs_kernel_side_le hσ p.1).trans
    (div_le_self (by positivity) (one_le_pow₀ hσ))
  have h3 := (abs_kernel_side_le hσ p.2).trans
    (div_le_self (by positivity) (one_le_pow₀ hσ))
  refine (abs_sub _ _ |>.trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  rw [abs_mul, abs_mul, abs_two]
  nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, mul_nonneg (sq_nonneg ‖p.1‖) (sq_nonneg ‖p.2‖)]

end KPZ.Weak.TwoPoints
