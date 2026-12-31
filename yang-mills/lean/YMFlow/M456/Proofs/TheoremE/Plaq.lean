module

public import YMFlow.Lib.Haar.PK1
public import YMFlow.Lib.Haar.Haar06
import YMFlow.Lib.Misc.Misc14

/-!
# Theorem E: the plaquette variable as a pull back (13:447-451)

`ρ(U(p)) = F₄(U ∘ links(p))` for one smooth function `F₄` on `SU(N)⁴` (`rho4`). The derivatives of a pull back
`U ↦ F(U ∘ π)` are pull backs, so compactness of `SU(N)⁴` gives bounds for the first two derivatives of
`ρ(U(p))` which do not depend on the torus or on the plaquette.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M456.Proofs.TheoremE

open YMFlow YMFlow.Lib.Haar

variable {N : ℕ}

/-- `F₄(W) = ρ(W₀W₁W₂⁻¹W₃⁻¹)` on `SU(N)⁴`. -/
def rho4 (W : Fin 4 → SU N) : ℝ := YMFlow.rho (W 0 * W 1 * (W 2)⁻¹ * (W 3)⁻¹)

theorem isSmooth_rho4 : HS.IsSmooth (rho4 (N := N)) := by
  intro W
  have hM : ∀ k : Fin 4, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a : Fin 4 → Lie N => YMFlow.Lib.SUChart.cf (HS.expMul a W) k) := fun k =>
    (contDiff_apply ℝ (YMFlow.Lib.SUChart.Mat N) k).comp (contDiff_cf_expMul W)
  have hs : ∀ k : Fin 4, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun a : Fin 4 → Lie N => star (YMFlow.Lib.SUChart.cf (HS.expMul a W) k)) := fun k =>
    (starL' ℝ : YMFlow.Lib.SUChart.Mat N ≃L[ℝ] YMFlow.Lib.SUChart.Mat N).contDiff.comp (hM k)
  have h := (contDiff_const (c := (1 : ℝ))).sub
    (((reTr N).contDiff.comp ((((hM 0).mul (hM 1)).mul (hs 2)).mul (hs 3))).div_const (N : ℝ))
  exact ContDiff.contDiffAt h

/-- Linearity of the integral for two integrable functions. -/
theorem integral_lin {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (a b : ℝ) :
    ∫ ω, (a * f ω + b * g ω) ∂μ = a * ∫ ω, f ω ∂μ + b * ∫ ω, g ω ∂μ := by
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

/-! ## Pull backs -/

section Pull

variable {ι κ : Type}

theorem norm_sq_le_vNormSq [Fintype ι] (v : ι → Lie N) (e : ι) : ‖v e‖ ^ 2 ≤ HS.vNormSq v :=
  Finset.single_le_sum (f := fun e => ‖v e‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ e)

theorem vNormSq_pull_le [Fintype ι] [Fintype κ] (π : κ → ι) (v : ι → Lie N) :
    HS.vNormSq (fun k => v (π k)) ≤ Fintype.card κ * HS.vNormSq v := by
  calc HS.vNormSq (fun k => v (π k)) ≤ ∑ _k : κ, HS.vNormSq v :=
        Finset.sum_le_sum fun k _ => norm_sq_le_vNormSq v (π k)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Pull

/-! ## Bounds by compactness -/

section Bounds

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A common bound of the second derivatives `R_a R_b F` of a smooth function. -/
theorem exists_vD2_bound {F : (κ → SU N) → ℝ} (hF : HS.IsSmooth F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a b W, |vD (vD F b) a W| ≤ M := by
  choose C hC using fun ab : HS.VecIdx κ N × HS.VecIdx κ N =>
    exists_bound (continuous_vD (isSmooth_vD hF ab.2) ab.1)
  refine ⟨∑ ab, |C ab|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun a b W => ?_⟩
  exact ((hC (a, b) W).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun ab => |C ab|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (a, b)))

/-- The Hessian of a smooth function is bounded: `|Hess F(W)(B,B)| ≤ C‖B‖²`. -/
theorem exists_vHess_bound {F : (κ → SU N) → ℝ} (hF : HS.IsSmooth F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W B, |HS.vHess F W B| ≤ C * HS.vNormSq B := by
  obtain ⟨M, hM0, hM⟩ := exists_vD2_bound hF
  refine ⟨M * Fintype.card (HS.VecIdx κ N), by positivity, fun W B => ?_⟩
  have h := vHess_frame (X := fun _ : κ → SU N => B) hF W
  rw [h]
  have h1 : ∀ a b : HS.VecIdx κ N, |cmp B a * cmp B b * vD (vD F b) a W| ≤
      M * ((cmp B a ^ 2 + cmp B b ^ 2) / 2) := fun a b => by
    rw [abs_mul, mul_comm]
    refine mul_le_mul (hM a b W) ?_ (abs_nonneg _) hM0
    rw [abs_mul]
    nlinarith [sq_nonneg (|cmp B a| - |cmp B b|), sq_abs (cmp B a), sq_abs (cmp B b)]
  calc |∑ a, ∑ b, cmp B a * cmp B b * vD (vD F b) a W|
      ≤ ∑ a, ∑ b, M * ((cmp B a ^ 2 + cmp B b ^ 2) / 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => h1 a b))
    _ = M * Fintype.card (HS.VecIdx κ N) * HS.vNormSq B := by
        rw [vNormSq_eq]
        simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring

omit [DecidableEq κ] in
/-- A nonnegative function with `Hess f ≤ C` has `(∂_v f)² ≤ 2C‖v‖² f`. -/
theorem vDeriv_sq_le {f : (κ → SU N) → ℝ} (hf : HS.IsSmooth f) (h0 : ∀ U, 0 ≤ f U) {C : ℝ}
    (hC : ∀ U B, |HS.vHess f U B| ≤ C * HS.vNormSq B) (U : κ → SU N) (v : κ → Lie N) :
    HS.vDeriv f U v ^ 2 ≤ 2 * (C * HS.vNormSq v) * f U := by
  set D := C * HS.vNormSq v with hD
  set q : ℝ → ℝ := fun t => D / 2 * t ^ 2 + HS.vDeriv f U v * t + f U - f (HS.expMul (t • v) U) with hq
  have hd1 : ∀ t, HasDerivAt q (D * t + HS.vDeriv f U v - HS.vDeriv f (HS.expMul (t • v) U) v) t := fun t => by
    have h := ((((hasDerivAt_pow 2 t).const_mul (D / 2)).add ((hasDerivAt_id t).const_mul
      (HS.vDeriv f U v))).add_const (f U)).sub (hasDerivAt_curve hf U v t)
    refine h.congr_deriv ?_
    push_cast; ring
  have hd2 : ∀ t, HasDerivAt (fun t => D * t + HS.vDeriv f U v - HS.vDeriv f (HS.expMul (t • v) U) v)
      (D - HS.vHess f (HS.expMul (t • v) U) v) t := fun t => by
    have h := (((hasDerivAt_id t).const_mul D).add_const (HS.vDeriv f U v)).sub
      (hasDerivAt_curve (IsSmooth.vDeriv hf v) U v t)
    rw [← vHess_eq hf] at h
    exact h.congr_deriv (by ring)
  have hz : HS.expMul ((0 : ℝ) • v) U = U := by
    funext e
    simp [HS.expMul, YMFlow.Lib.SUChart.expSU_zero']
  have hcv : ConvexOn ℝ Set.univ q := by
    refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      (fun t _ => (hd1 t).continuousAt.continuousWithinAt) (fun t _ => (hd1 t).hasDerivWithinAt)
      (fun t _ => (hd2 t).hasDerivWithinAt) fun t _ => ?_
    have := (abs_le.1 (hC (HS.expMul (t • v) U) v)).2
    simp only [← hD] at this
    linarith
  have hq0 : q 0 = 0 := by simp only [hq, hz]; ring
  have hq1 : HasDerivAt q 0 0 := (hd1 0).congr_deriv (by rw [hz]; ring)
  have hmin : ∀ t, 0 ≤ q t := fun t => by
    have := (hcv.isMinOn_of_rightDeriv_eq_zero (x := 0) (by simp)
      (hq1.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0))) (Set.mem_univ t)
    simpa [hq0] using this
  have hpos : ∀ t : ℝ, 0 ≤ D / 2 * (t * t) + HS.vDeriv f U v * t + f U := fun t => by
    have h1 := hmin t
    have h2 := h0 (HS.expMul (t • v) U)
    simp only [hq] at h1
    nlinarith
  have := discrim_le_zero hpos
  unfold discrim at this
  linarith

/-- A nonnegative smooth function with `Hess f ≤ C` has `‖∂f‖² ≤ 2C f`. -/
theorem vNormSq_grad_le {f : (κ → SU N) → ℝ} (hf : HS.IsSmooth f) (h0 : ∀ U, 0 ≤ f U) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ U B, |HS.vHess f U B| ≤ C * HS.vNormSq B) (U : κ → SU N) :
    HS.vNormSq (HS.grad f U) ≤ 2 * C * f U := by
  have h1 : HS.vDeriv f U (HS.grad f U) = HS.vNormSq (HS.grad f U) := by
    rw [vDeriv_eq_sum hf, vNormSq_eq]
    exact Finset.sum_congr rfl fun a _ => by rw [← cmp_grad hf]; ring
  have h2 := vDeriv_sq_le hf h0 hC U (HS.grad f U)
  rw [h1] at h2
  rcases (Lib.Misc.vNormSq_nonneg (HS.grad f U)).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (by positivity) (h0 U)
  · have : HS.vNormSq (HS.grad f U) * HS.vNormSq (HS.grad f U) ≤
        HS.vNormSq (HS.grad f U) * (2 * C * f U) := by nlinarith
    exact le_of_mul_le_mul_left this h

end Bounds

end YMFlow.M456.Proofs.TheoremE
