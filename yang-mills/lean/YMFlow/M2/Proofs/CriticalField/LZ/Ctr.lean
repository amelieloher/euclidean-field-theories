module

public import YMFlow.M2.Proofs.CriticalField.LZ.Exp
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent06
import YMFlow.Lib.Taylor.Taylor04
import YMFlow.Lib.Torus.Torus07

/-!
# l.criticalfield, helper: the logarithm along a curve of kernels, to second order

With the resolvent expansion of `res_curve` on a fixed circle, the contour integral `logI` along the curve is
`a₀ + s a₁ + s² a₂ + O(|s|³)`, `a_k = (2πi)⁻¹∮ log z (P_k)(p,q)` with `P_0 = R`, `P_1 = RA₁R`,
`P_2 = RA₂R + RA₁RA₁R` (`logI_expand`); a function of class `C²` equal to `-Re logI` along the curve has the Taylor
coefficients `-Re a_k` (`coeff_curve`).
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal
open Filter Metric

namespace YMFlow.M2.Proofs.CriticalField

open YMFlow

variable {ι : Type}

/-- The coefficients of the expansion of the resolvent. -/
def resC (R A₁ A₂ : Lib.Resolvent.AK ι) : Fin 3 → Lib.Resolvent.AK ι :=
  ![R, R * (A₁ * R), R * (A₂ * R) + R * (A₁ * (R * (A₁ * R)))]

/-- The coefficients of the logarithm. -/
def aC (H0 h1 h2 : ι → ι → ℝ) (c ρ : ℝ) (p q : ι) (k : Fin 3) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∮ z in C((c : ℂ), ρ), Complex.log z * Lib.Resolvent.entC (resC (resolvent (Lib.Resolvent.opR H0) z) (Lib.Resolvent.opR h1) (Lib.Resolvent.opR h2) k) p q

theorem entL_resP (p q : ι) (R A₁ A₂ : Lib.Resolvent.AK ι) (σ : ℂ) :
    Lib.Resolvent.entL p q (resP R A₁ A₂ σ) = Lib.Resolvent.entC (resC R A₁ A₂ 0) p q + σ * Lib.Resolvent.entC (resC R A₁ A₂ 1) p q +
      σ ^ 2 * Lib.Resolvent.entC (resC R A₁ A₂ 2) p q := by
  simp only [resP, map_add, map_smul, smul_eq_mul, Lib.Resolvent.entL_apply, resC]
  rfl

theorem cont_resC {A : Lib.Resolvent.AK ι} {c ρ : ℝ} (hA : ∀ z ∈ sphere (c : ℂ) ρ, z ∈ resolventSet ℂ A) (A₁ A₂ : Lib.Resolvent.AK ι)
    (k : Fin 3) : ContinuousOn (fun z => resC (resolvent A z) A₁ A₂ k) (sphere (c : ℂ) ρ) := by
  have hR : ContinuousOn (fun z => resolvent A z) (sphere (c : ℂ) ρ) := fun z hz =>
    (spectrum.hasDerivAt_resolvent_const_left (hA z hz)).continuousAt.continuousWithinAt
  fin_cases k
  · exact hR
  · exact hR.mul (continuousOn_const.mul hR)
  · exact (hR.mul (continuousOn_const.mul hR)).add
      (hR.mul (continuousOn_const.mul (hR.mul (continuousOn_const.mul hR))))

theorem circleIntegrable_aC {A : Lib.Resolvent.AK ι} {c ρ : ℝ} (hρ : 0 < ρ) (hρc : ρ < c)
    (hA : ∀ z ∈ sphere (c : ℂ) ρ, z ∈ resolventSet ℂ A) (A₁ A₂ : Lib.Resolvent.AK ι) (p q : ι) (k : Fin 3) :
    CircleIntegrable (fun z => Complex.log z * Lib.Resolvent.entC (resC (resolvent A z) A₁ A₂ k) p q) (c : ℂ) ρ := by
  refine ContinuousOn.circleIntegrable hρ.le ?_
  refine ContinuousOn.mul ?_ ((Lib.Resolvent.entL p q).continuous.comp_continuousOn (cont_resC hA A₁ A₂ k))
  intro z hz
  exact (continuousAt_clog (Or.inl (Lib.Resolvent.re_pos_of_sphere hρc hz))).continuousWithinAt

/-- Linearity of the circle integral, as used below. -/
theorem circ_lin {f g0 g1 g2 : ℂ → ℂ} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) (h0 : CircleIntegrable g0 c R)
    (h1 : CircleIntegrable g1 c R) (h2 : CircleIntegrable g2 c R) (σ : ℂ) :
    (∮ z in C(c, R), f z) - (∮ z in C(c, R), g0 z) - σ * (∮ z in C(c, R), g1 z) - σ ^ 2 * (∮ z in C(c, R), g2 z) =
      ∮ z in C(c, R), (f z - g0 z - σ * g1 z - σ ^ 2 * g2 z) := by
  have h1' : CircleIntegrable (fun z => σ * g1 z) c R := h1.const_fun_smul (a := σ)
  have h2' : CircleIntegrable (fun z => σ ^ 2 * g2 z) c R := h2.const_fun_smul (a := σ ^ 2)
  have hA : CircleIntegrable (fun z => f z - g0 z) c R := hf.sub h0
  have hB : CircleIntegrable (fun z => f z - g0 z - σ * g1 z) c R := hA.sub h1'
  rw [circleIntegral.integral_sub hB h2', circleIntegral.integral_sub hA h1', circleIntegral.integral_sub hf h0,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]

theorem circ_bound {f g0 g1 g2 : ℂ → ℂ} {c : ℂ} {R D : ℝ} (hR : 0 ≤ R) (hf : CircleIntegrable f c R)
    (h0 : CircleIntegrable g0 c R) (h1 : CircleIntegrable g1 c R) (h2 : CircleIntegrable g2 c R) (σ : ℂ)
    (hD : ∀ z ∈ sphere c R, ‖f z - g0 z - σ * g1 z - σ ^ 2 * g2 z‖ ≤ D) :
    ‖(2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z) - (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), g0 z) -
      σ * ((2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), g1 z)) -
      σ ^ 2 * ((2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), g2 z))‖ ≤ R * D := by
  have e : (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z) -
      (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), g0 z) -
      σ * ((2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), g1 z)) -
      σ ^ 2 * ((2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), g2 z)) =
      (2 * Real.pi * Complex.I)⁻¹ • ((∮ z in C(c, R), f z) - (∮ z in C(c, R), g0 z) -
        σ * (∮ z in C(c, R), g1 z) - σ ^ 2 * (∮ z in C(c, R), g2 z)) := by
    rw [smul_eq_mul]; ring
  rw [e, circ_lin hf h0 h1 h2 σ]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR hD

/-- **The contour integral along the curve**, to second order. -/
theorem logI_expand {A A' A₁ A₂ : Lib.Resolvent.AK ι} {c ρ Cl M : ℝ} (hρ : 0 < ρ) (hρc : ρ < c)
    (hA : ∀ z ∈ sphere (c : ℂ) ρ, z ∈ resolventSet ℂ A) (hA' : ∀ z ∈ sphere (c : ℂ) ρ, z ∈ resolventSet ℂ A')
    (hCl : ∀ z ∈ sphere (c : ℂ) ρ, ‖Complex.log z‖ ≤ Cl) (σ : ℂ)
    (hM : ∀ z ∈ sphere (c : ℂ) ρ, ‖resolvent A' z - resP (resolvent A z) A₁ A₂ σ‖ ≤ M) (p q : ι) :
    ‖Lib.Resolvent.logI (Lib.Resolvent.entL p q) A' c ρ - ((2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C((c : ℂ), ρ), Complex.log z * Lib.Resolvent.entC (resC (resolvent A z) A₁ A₂ 0) p q) -
      σ * ((2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C((c : ℂ), ρ), Complex.log z * Lib.Resolvent.entC (resC (resolvent A z) A₁ A₂ 1) p q) -
      σ ^ 2 * ((2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C((c : ℂ), ρ), Complex.log z * Lib.Resolvent.entC (resC (resolvent A z) A₁ A₂ 2) p q)‖ ≤ ρ * (Cl * M) := by
  have hg : ∀ k, CircleIntegrable (fun z => Complex.log z * Lib.Resolvent.entC (resC (resolvent A z) A₁ A₂ k) p q) (c : ℂ) ρ :=
    circleIntegrable_aC hρ hρc hA A₁ A₂ p q
  have hf : CircleIntegrable (fun z => Complex.log z * Lib.Resolvent.entL p q (resolvent A' z)) (c : ℂ) ρ :=
    (Lib.Resolvent.cont_integrand (Lib.Resolvent.entL p q) hρc hA').circleIntegrable hρ.le
  refine circ_bound hρ.le hf (hg 0) (hg 1) (hg 2) σ fun z hz => ?_
  have h1 := entL_resP p q (resolvent A z) A₁ A₂ σ
  have h2 : Lib.Resolvent.entL p q (resolvent A' z - resP (resolvent A z) A₁ A₂ σ) =
      Lib.Resolvent.entL p q (resolvent A' z) - Lib.Resolvent.entL p q (resP (resolvent A z) A₁ A₂ σ) := map_sub _ _ _
  have e2 : Complex.log z * Lib.Resolvent.entL p q (resolvent A' z) - Complex.log z * Lib.Resolvent.entC (resC (resolvent A z) A₁ A₂ 0) p q -
      σ * (Complex.log z * Lib.Resolvent.entC (resC (resolvent A z) A₁ A₂ 1) p q) -
      σ ^ 2 * (Complex.log z * Lib.Resolvent.entC (resC (resolvent A z) A₁ A₂ 2) p q) =
      Complex.log z * Lib.Resolvent.entL p q (resolvent A' z - resP (resolvent A z) A₁ A₂ σ) := by
    rw [h2, h1]; ring
  rw [e2, norm_mul]
  refine mul_le_mul (hCl z hz) (((Lib.Resolvent.entL p q).le_of_opNorm_le (Lib.Resolvent.norm_entL_le p q) _).trans ?_) (norm_nonneg _)
    ((norm_nonneg _).trans (hCl z hz))
  rw [one_mul]; exact hM z hz

/-! ## The Taylor coefficients -/

theorem taylorCoeff_quad (a0 a1 a2 : ℝ) (k : ℕ) :
    taylorCoeff k (fun s : ℝ => a0 + a1 * s + a2 * s ^ 2) =
      (if k = 0 then a0 else 0) + (if k = 1 then a1 else 0) + (if k = 2 then a2 else 0) := by
  have e : (fun s : ℝ => a0 + a1 * s + a2 * s ^ 2) =
      fun s => (fun s : ℝ => s ^ 0 * a0) s + (fun s : ℝ => s ^ 1 * a1) s + (fun s : ℝ => s ^ 2 * a2) s := by
    funext s; ring
  have c0 : ∀ j : ℕ, ContDiffAt ℝ k (fun s : ℝ => s ^ j * a0) 0 := fun j => (contDiff_id.pow j).mul contDiff_const |>.contDiffAt
  have c1 : ∀ j : ℕ, ContDiffAt ℝ k (fun s : ℝ => s ^ j * a1) 0 := fun j => (contDiff_id.pow j).mul contDiff_const |>.contDiffAt
  have c2 : ∀ j : ℕ, ContDiffAt ℝ k (fun s : ℝ => s ^ j * a2) 0 := fun j => (contDiff_id.pow j).mul contDiff_const |>.contDiffAt
  rw [e, Lib.Torus.taylorCoeff_fun_add ((c0 0).add (c1 1)) (c2 2), Lib.Torus.taylorCoeff_fun_add (c0 0) (c1 1), Lib.Taylor.taylorCoeff_pow_mul,
    Lib.Taylor.taylorCoeff_pow_mul, Lib.Taylor.taylorCoeff_pow_mul]

/-- **The Taylor coefficients from an expansion of order three.** -/
theorem taylorCoeff_of_cubic {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) {a0 a1 a2 C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s, |s| < δ → |f s - (a0 + a1 * s + a2 * s ^ 2)| ≤ C * |s| ^ 3) (k : ℕ) (hk : k ≤ 2) :
    taylorCoeff k f = (if k = 0 then a0 else 0) + (if k = 1 then a1 else 0) + (if k = 2 then a2 else 0) := by
  have hp : ContDiffAt ℝ 2 (fun s : ℝ => a0 + a1 * s + a2 * s ^ 2) 0 := by fun_prop
  have hO : (fun s => f s - (a0 + a1 * s + a2 * s ^ 2)) =O[𝓝 0] fun s => s ^ (2 + 1) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [mem_ball, Real.dist_eq, sub_zero] at hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    exact h s hs
  have h0 := Lib.Taylor.taylorCoeff_eq_zero_of_isBigO (hf.sub hp) hO k hk
  have hk' : ContDiffAt ℝ k f 0 := hf.of_le (by exact_mod_cast hk)
  have hp' : ContDiffAt ℝ k (fun s : ℝ => a0 + a1 * s + a2 * s ^ 2) 0 := hp.of_le (by exact_mod_cast hk)
  rw [Lib.Taylor.taylorCoeff_sub_CriticalField hk' hp', taylorCoeff_quad, sub_eq_zero] at h0
  exact h0

end YMFlow.M2.Proofs.CriticalField
