module

public import Phi44Eps.Statements.Foundations.FndB.ForcedEquation
import Phi44Eps.Proofs.Foundations.Forced.Calculus
import Phi44Eps.Proofs.Foundations.Tangent.Flow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The derivative of the solution in the initial value

Proof of `ForcedEquation.partTangent.Stmt`.
* `forced_continuous`: the solution is continuous in the initial value and the time together. The difference of two solutions is bounded by Grönwall's inequality for `⟨·, Q ·⟩`.
* `forced_tangent`: the derivative as a continuous linear map, from `flow_tangent`.
* `forcedEquationTangent`: the same for the matrix `J`.
-/

public section

open MeasureTheory Set Function
open scoped NNReal Matrix

namespace Phi44Eps.Proofs

namespace Tangent

variable {X : Type} [Fintype X] {b : ℝ≥0 → (X → ℝ) → X → ℝ} {f : ℝ≥0 → X → ℝ}

/-- The equation as an identity of vectors, with a real time. -/
theorem forced_vector (hb : Continuous (uncurry b)) {u : ℝ≥0 → X → ℝ} (hu : IsForcedPath b f u) {t : ℝ} (ht : 0 ≤ t) :
    u t.toNNReal = u 0 + (f t.toNNReal - f 0) + ∫ s in (0 : ℝ)..t, b s.toNNReal (u s.toNNReal) := by
  have hc : Continuous fun s : ℝ => b s.toNNReal (u s.toNNReal) :=
    hb.comp (continuous_real_toNNReal.prodMk (hu.continuous.comp continuous_real_toNNReal))
  ext x
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
  simp only [ContinuousLinearMap.proj_apply] at h1
  rw [hu.integral_eq t.toNNReal x, Real.coe_toNNReal t ht, h1]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

variable [DecidableEq X]

theorem fderiv_eq_mulVec (t : ℝ≥0) (φ v : X → ℝ) : fderiv ℝ (b t) φ v = driftJacobian b t φ *ᵥ v := by
  have h : (fderiv ℝ (b t) φ : (X → ℝ) →ₗ[ℝ] X → ℝ) = Matrix.toLin' (driftJacobian b t φ) := by
    refine LinearMap.pi_ext' fun y => LinearMap.ext_ring ?_
    ext x
    simp [driftJacobian]
  exact LinearMap.congr_fun h v

theorem continuous_fderiv (hJ : Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2) :
    Continuous fun p : ℝ≥0 × (X → ℝ) => fderiv ℝ (b p.1) p.2 := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [fderiv_eq_mulVec]
  exact hJ.matrix_mulVec continuous_const

theorem forced_continuous (hb : IsDissipativeDrift b) {Φ : (X → ℝ) → ℝ≥0 → X → ℝ} (hΦ : ∀ u₀, Φ u₀ 0 = u₀ ∧ IsForcedPath b f (Φ u₀)) :
    Continuous (uncurry Φ) := by
  obtain ⟨Q, K, hQ, hK⟩ := hb.oneSided
  obtain ⟨c, hc, hcoer⟩ := Forced.quad_coercive hQ
  have hq : Continuous fun w : X → ℝ => w ⬝ᵥ (Q *ᵥ w) := by fun_prop
  have hr : ∀ u, Continuous fun s : ℝ => Φ u s.toNNReal := fun u => (hΦ u).2.continuous.comp continuous_real_toNNReal
  have hbr : ∀ u, Continuous fun s : ℝ => b s.toNNReal (Φ u s.toNNReal) := fun u => hb.continuous.comp (continuous_real_toNNReal.prodMk (hr u))
  -- the bound of the difference
  have hbound : ∀ (T : ℝ≥0) (u v : X → ℝ), ∀ t ≤ T, c * ‖Φ u t - Φ v t‖ ^ 2 ≤ (u - v) ⬝ᵥ (Q *ᵥ (u - v)) * Real.exp (2 * |K| * T) := by
    intro T u v t ht
    have hd : ∀ s ∈ Ico (0 : ℝ) T, HasDerivWithinAt (fun s : ℝ => Φ u s.toNNReal - Φ v s.toNNReal)
        (b s.toNNReal (Φ u s.toNNReal) - b s.toNNReal (Φ v s.toNNReal)) (Ici s) s := by
      intro s hs
      refine hasDerivWithinAt_pi.2 fun x => ?_
      have h1 := fun u => Forced.hasDerivWithinAt_integral (h := fun s : ℝ => b s.toNNReal (Φ u s.toNNReal) x)
        ((continuous_apply x).comp (hbr u)).continuousOn hs
      have heq : ∀ r : ℝ, 0 ≤ r → (Φ u r.toNNReal - Φ v r.toNNReal) x =
          (u x - v x) + ((∫ s in (0 : ℝ)..r, b s.toNNReal (Φ u s.toNNReal) x) - ∫ s in (0 : ℝ)..r, b s.toNNReal (Φ v s.toNNReal) x) := by
        intro r hr0
        rw [Pi.sub_apply, (hΦ u).2.integral_eq, (hΦ v).2.integral_eq, (hΦ u).1, (hΦ v).1, Real.coe_toNNReal r hr0]
        ring
      refine (((h1 u).sub (h1 v)).const_add (u x - v x)).congr (fun r hr => heq r (hs.1.trans hr)) (heq s hs.1)
    have hE := Forced.le_gronwall (E := fun s : ℝ => (Φ u s.toNNReal - Φ v s.toNNReal) ⬝ᵥ (Q *ᵥ (Φ u s.toNNReal - Φ v s.toNNReal)))
      (δ := (u - v) ⬝ᵥ (Q *ᵥ (u - v))) (K := 2 * |K|) (ε := 0) (T := T) (hq.comp ((hr u).sub (hr v))).continuousOn
      (fun s hs => Forced.quad_hasDeriv hQ (hd s hs)) (by simp [(hΦ u).1, (hΦ v).1])
      (fun s _ => by
        have h1 := hK s.toNNReal (Φ u s.toNNReal) (Φ v s.toNNReal)
        have h2 := mul_le_mul_of_nonneg_right (le_abs_self K) (Forced.quad_nonneg hQ (Φ u s.toNNReal - Φ v s.toNNReal))
        linarith only [h1, h2]) t ⟨t.2, ht⟩
    rw [gronwallBound_ε0, Real.toNNReal_coe] at hE
    refine (hcoer _).trans (hE.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Forced.quad_nonneg hQ _)))
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) (by positivity)
  refine continuous_iff_continuousAt.2 fun ⟨u₀, t₀⟩ => ?_
  -- the difference tends to zero, uniformly for bounded times
  have hsq : Filter.Tendsto (fun p : (X → ℝ) × ℝ≥0 => ‖Φ p.1 p.2 - Φ u₀ p.2‖ ^ 2) (nhds (u₀, t₀)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun p : (X → ℝ) × ℝ≥0 => (p.1 - u₀) ⬝ᵥ (Q *ᵥ (p.1 - u₀)) * Real.exp (2 * |K| * (t₀ + 1 : ℝ≥0)) / c) (nhds (u₀, t₀)) (nhds 0) := by
      have h1 : Continuous fun p : (X → ℝ) × ℝ≥0 => (p.1 - u₀) ⬝ᵥ (Q *ᵥ (p.1 - u₀)) * Real.exp (2 * |K| * (t₀ + 1 : ℝ≥0)) / c :=
        ((hq.comp (continuous_fst.sub continuous_const)).mul continuous_const).div_const c
      simpa using h1.tendsto (u₀, t₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Filter.Eventually.of_forall fun p => sq_nonneg _) ?_
    have hT : Iic (t₀ + 1) ∈ nhds t₀ := Iic_mem_nhds (lt_add_one t₀)
    filter_upwards [(continuous_snd (X := X → ℝ) (Y := ℝ≥0)).continuousAt.preimage_mem_nhds hT] with p hp
    exact (le_div_iff₀' hc).2 (hbound (t₀ + 1) p.1 u₀ p.2 hp)
  have hn : Filter.Tendsto (fun p : (X → ℝ) × ℝ≥0 => Φ p.1 p.2 - Φ u₀ p.2) (nhds (u₀, t₀)) (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simpa using hsq.sqrt
  have h2 : Filter.Tendsto (fun p : (X → ℝ) × ℝ≥0 => Φ u₀ p.2) (nhds (u₀, t₀)) (nhds (Φ u₀ t₀)) :=
    ((hΦ u₀).2.continuous.comp continuous_snd).tendsto (u₀, t₀)
  have h3 := hn.add h2
  simp only [sub_add_cancel, zero_add] at h3
  exact h3

/-- The derivative of the solution in the initial value, as a continuous linear map and with a real time. -/
theorem forced_tangent (hb : IsDissipativeDrift b) (hd : ∀ t, Differentiable ℝ (b t))
    (hJ : Continuous fun p : ℝ≥0 × (X → ℝ) => driftJacobian b p.1 p.2) {Φ : (X → ℝ) → ℝ≥0 → X → ℝ}
    (hΦ : ∀ u₀, Φ u₀ 0 = u₀ ∧ IsForcedPath b f (Φ u₀)) :
    ∃ D : (X → ℝ) → ℝ → (X → ℝ) →L[ℝ] X → ℝ, Continuous (uncurry D) ∧
      (∀ u t, 0 ≤ t → HasFDerivAt (fun v => Φ v t.toNNReal) (D u t) u) ∧
      ∀ u t, 0 ≤ t → ∀ w, D u t w = w + ∫ s in (0 : ℝ)..t, driftJacobian b s.toNNReal (Φ u s.toNNReal) *ᵥ D u s w := by
  have hΦc := forced_continuous hb hΦ
  have hτ : Continuous fun p : ℝ × (X → ℝ) => (p.1.toNNReal, p.2) := by fun_prop
  have hUc : Continuous (uncurry fun (p : X → ℝ) (s : ℝ) => Φ p s.toNNReal) :=
    hΦc.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hF' : Continuous (uncurry fun (s : ℝ) (φ : X → ℝ) => fderiv ℝ (b s.toNNReal) φ) := (continuous_fderiv hJ).comp hτ
  obtain ⟨D, hD, hDd, hDe⟩ := flow_tangent (F := fun s => b s.toNNReal) (F' := fun s φ => fderiv ℝ (b s.toNNReal) φ)
    (c := fun t => f t.toNNReal - f 0) (U := fun p s => Φ p s.toNNReal) (hb.continuous.comp hτ) (fun s x => (hd _ x).hasFDerivAt) hF' hUc
    (fun p t ht => by
      have := forced_vector hb.continuous (hΦ p).2 ht
      rwa [(hΦ p).1] at this)
  refine ⟨D, hD, hDd, fun u t ht w => ?_⟩
  have h1 : Continuous fun s : ℝ => (u, s) := by fun_prop
  have hc : Continuous fun s : ℝ => fderiv ℝ (b s.toNNReal) (Φ u s.toNNReal) ∘L D u s :=
    (hF'.comp (continuous_id.prodMk (hUc.comp h1))).clm_comp (hD.comp h1)
  nth_rw 1 [hDe u t ht]
  rw [add_apply, ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_mulVec, ContinuousLinearMap.id_apply]

end Tangent

open Tangent in
/-- **The tangent flow.** -/
theorem forcedEquationTangent : Phi44Eps.ForcedEquation.partTangent.Stmt := by
  intro X _ _ b hb hd hJ f _ Φ hΦ
  obtain ⟨D, hD, hDd, hDe⟩ := forced_tangent hb hd hJ hΦ
  refine ⟨fun u t => Matrix.of fun x y => D u t (Pi.single y 1) x, ?_, fun u t => ?_, fun u t x y => ?_⟩
  · have h1 : Continuous fun p : (X → ℝ) × ℝ≥0 => D p.1 p.2 := hD.comp (continuous_fst.prodMk (NNReal.continuous_coe.comp continuous_snd))
    exact continuous_pi fun x => continuous_pi fun y => (continuous_apply x).comp (h1.clm_apply continuous_const)
  · have h1 : (Matrix.toLin' (Matrix.of fun x y => D u t (Pi.single y 1) x)).toContinuousLinearMap = D u t := by
      refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun y => LinearMap.ext_ring ?_)
      ext x
      simp
    rw [h1]
    simpa using hDd u t t.2
  · have h1 : Continuous fun s : ℝ => (u, s) := by fun_prop
    have hc : Continuous fun s : ℝ => driftJacobian b s.toNNReal (Φ u s.toNNReal) *ᵥ D u s (Pi.single y 1) :=
      (hJ.comp (continuous_real_toNNReal.prodMk ((hΦ u).2.continuous.comp continuous_real_toNNReal))).matrix_mulVec
        ((hD.comp h1).clm_apply continuous_const)
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) x).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
    simp only [ContinuousLinearMap.proj_apply] at h2
    beta_reduce
    rw [Matrix.of_apply, hDe u t t.2, Pi.add_apply, ← h2]
    congr 1
    · simp [Matrix.one_apply, Pi.single_apply]
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Real.coe_toNNReal s hs.1]

end Phi44Eps.Proofs
