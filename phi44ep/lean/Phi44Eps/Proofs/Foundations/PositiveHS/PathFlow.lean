module

public import Phi44Eps.Statements.Foundations.FndB.Stationary
public import Phi44Eps.Proofs.Foundations.PositiveHS.Drift
import Phi44Eps.Proofs.Foundations.Forced.ExistsUnique
import Phi44Eps.Proofs.Foundations.Forced.LinearOrder
import Phi44Eps.Proofs.Foundations.LangevinComparison.Gronwall
import Phi44Eps.Proofs.Foundations.Tangent.First
import Phi44Eps.Proofs.Foundations.PositiveHS.LinearParameter

/-!
# The flow of a positive perturbation for one path of the noise

For a continuous forcing `f` let `Φ(c,k,t)` be the solution of `u(t) = k + ∫₀ᵗ b_c(u) ds + f(t) - f(0)` with the drift `b_c = -D (∂U + c)`, let `J` be its derivative in `k`, and `𝒦 = D Jᵀ D⁻¹`
(paper `paper/phi44eps.tex`, lines 8136–8143). `exists_pathFlow`: `Φ` and `𝒦` are continuous in `(c,k,t)`, `𝒦(t) = 1 + ∫₀ᵗ 𝒦 (D G(Φ) - 1) ds`, and `0 ≤ 𝒦(t) ≤ e^{-t(1-Pbar)}` for every entry.
-/

open MeasureTheory Set Function
open scoped NNReal Matrix Topology

namespace Phi44Eps.Proofs.PositiveHS

variable {X : Type} [Fintype X] [DecidableEq X] {D Pbar : Matrix X X ℝ} {G : (X → ℝ) → Matrix X X ℝ} {U : (X → ℝ) → ℝ} {f : ℝ≥0 → X → ℝ}

/-- `Φ` is the family of solutions, and `K` is `D Jᵀ D⁻¹` with the derivative `J` of the solution in the initial value. -/
public structure IsPathFlow (D Pbar : Matrix X X ℝ) (G : (X → ℝ) → Matrix X X ℝ) (U : (X → ℝ) → ℝ) (f : ℝ≥0 → X → ℝ) (Φ : (X → ℝ) → (X → ℝ) → ℝ≥0 → X → ℝ)
    (K : (X → ℝ) → (X → ℝ) → ℝ≥0 → Matrix X X ℝ) : Prop where
  start : ∀ c k, Φ c k 0 = k
  path : ∀ c k, IsForcedPath (fun _ => shiftedDrift D U c) f (Φ c k)
  continuous : Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => Φ p.1 p.2.1 p.2.2
  continuous_tangent : Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => K p.1 p.2.1 p.2.2
  hasFDerivAt : ∀ c k t, HasFDerivAt (fun v => Φ c v t) (Matrix.toLin' (D * (K c k t)ᵀ * D⁻¹)).toContinuousLinearMap k
  bounds : ∀ c k t x y, 0 ≤ K c k t x y ∧ K c k t x y ≤ NormedSpace.exp ((t : ℝ) • (Pbar - 1)) x y
  equation : ∀ c k (t : ℝ≥0) x y, K c k t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (K c k s.toNNReal * (D * G (Φ c k s.toNNReal) - 1)) x y

/-- The solution is continuous in the shift of the drift, the initial value and the time together. -/
private theorem continuous_solution (h : IsPositivePerturbation D Pbar G U) {Φ : (X → ℝ) → (X → ℝ) → ℝ≥0 → X → ℝ}
    (h0 : ∀ c k, Φ c k 0 = k) (hΦ : ∀ c k, IsForcedPath (fun _ => shiftedDrift D U c) f (Φ c k)) :
    Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => Φ p.1 p.2.1 p.2.2 := by
  let L := Perturbation.lipschitzBound Pbar
  have hL : 0 ≤ L := Perturbation.lipschitzBound_nonneg h
  have hr (c k : X → ℝ) : Continuous fun s : ℝ => Φ c k s.toNNReal := (hΦ c k).continuous.comp continuous_real_toNNReal
  have hbr (c k : X → ℝ) : Continuous fun s : ℝ => shiftedDrift D U c (Φ c k s.toNNReal) := (Perturbation.continuous_drift h c).comp (hr c k)
  have hshift (c c' φ : X → ℝ) : shiftedDrift D U c φ - shiftedDrift D U c' φ = D *ᵥ (c' - c) := by
    rw [shiftedDrift, shiftedDrift, neg_sub_neg, ← Matrix.mulVec_sub]
    congr 1
    abel
  have key (T : ℝ≥0) (c c' k k' : X → ℝ) (t : ℝ≥0) (ht : t ≤ T) : ‖Φ c k t - Φ c' k' t‖ ≤ (‖k - k'‖ + ‖D *ᵥ (c' - c)‖ * T) * Real.exp (L * T) := by
    have hc : Continuous fun s : ℝ => ‖Φ c k s.toNNReal - Φ c' k' s.toNNReal‖ := ((hr c k).sub (hr c' k')).norm
    have h1 := integralGronwall (fun s => ‖Φ c k s.toNNReal - Φ c' k' s.toNNReal‖) (‖k - k'‖ + ‖D *ᵥ (c' - c)‖ * T) L T hL hc.continuousOn.integrableOn_Icc
      (fun r hr0 => ?_) t ⟨t.2, ht⟩
    · beta_reduce at h1
      rw [Real.toNNReal_coe] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht hL)) (by positivity))
    · have hc1 : Continuous (uncurry fun (_ : ℝ≥0) => shiftedDrift D U c) := (Perturbation.continuous_drift h c).comp continuous_snd
      have hc2 : Continuous (uncurry fun (_ : ℝ≥0) => shiftedDrift D U c') := (Perturbation.continuous_drift h c').comp continuous_snd
      rw [Tangent.forced_vector hc1 (hΦ c k) hr0.1, Tangent.forced_vector hc2 (hΦ c' k') hr0.1, h0, h0]
      have e : k + (f r.toNNReal - f 0) + (∫ s in (0 : ℝ)..r, shiftedDrift D U c (Φ c k s.toNNReal)) -
          (k' + (f r.toNNReal - f 0) + ∫ s in (0 : ℝ)..r, shiftedDrift D U c' (Φ c' k' s.toNNReal)) =
          (k - k') + ∫ s in (0 : ℝ)..r, (shiftedDrift D U c (Φ c k s.toNNReal) - shiftedDrift D U c' (Φ c' k' s.toNNReal)) := by
        rw [intervalIntegral.integral_sub ((hbr c k).intervalIntegrable _ _) ((hbr c' k').intervalIntegrable _ _)]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [add_assoc]
      refine add_le_add_right ?_ _
      have h2 : ‖∫ s in (0 : ℝ)..r, (shiftedDrift D U c (Φ c k s.toNNReal) - shiftedDrift D U c' (Φ c' k' s.toNNReal))‖ ≤
          ∫ s in (0 : ℝ)..r, (‖D *ᵥ (c' - c)‖ + L * ‖Φ c k s.toNNReal - Φ c' k' s.toNNReal‖) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hr0.1 (ae_of_all _ fun s _ => ?_) ((continuous_const.add (hc.const_mul L)).intervalIntegrable _ _)
        have e2 : shiftedDrift D U c (Φ c k s.toNNReal) - shiftedDrift D U c' (Φ c' k' s.toNNReal) =
            D *ᵥ (c' - c) + (shiftedDrift D U c' (Φ c k s.toNNReal) - shiftedDrift D U c' (Φ c' k' s.toNNReal)) := by
          rw [← hshift c c' (Φ c k s.toNNReal)]
          abel
        rw [e2]
        exact (norm_add_le _ _).trans (add_le_add_right (Perturbation.norm_drift_sub_le h c' _ _) _)
      refine h2.trans ?_
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((hc.const_mul L).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm r]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hr0.2 (norm_nonneg _)) _
  refine continuous_iff_continuousAt.2 fun ⟨c₀, k₀, t₀⟩ => ?_
  have h1 : Filter.Tendsto (fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => Φ p.1 p.2.1 p.2.2 - Φ c₀ k₀ p.2.2) (𝓝 (c₀, k₀, t₀)) (𝓝 0) := by
    have hb : Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => (‖p.2.1 - k₀‖ + ‖D *ᵥ (c₀ - p.1)‖ * (t₀ + 1 : ℝ≥0)) * Real.exp (L * (t₀ + 1 : ℝ≥0)) := by fun_prop
    have hb0 := hb.tendsto (c₀, k₀, t₀)
    simp only [sub_self, norm_zero, Matrix.mulVec_zero, zero_mul, add_zero] at hb0
    refine squeeze_zero_norm' ?_ hb0
    have hT : Iic (t₀ + 1) ∈ 𝓝 t₀ := Iic_mem_nhds (lt_add_one t₀)
    have hsnd : Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => p.2.2 := by fun_prop
    filter_upwards [hsnd.continuousAt.preimage_mem_nhds (x := (c₀, k₀, t₀)) hT] with p hp
    exact key (t₀ + 1) p.1 c₀ p.2.1 k₀ p.2.2 hp
  have h2 : Filter.Tendsto (fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => Φ c₀ k₀ p.2.2) (𝓝 (c₀, k₀, t₀)) (𝓝 (Φ c₀ k₀ t₀)) :=
    ((hΦ c₀ k₀).continuous.comp (by fun_prop : Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => p.2.2)).tendsto (c₀, k₀, t₀)
  have h3 := h1.add h2
  simp only [sub_add_cancel, zero_add] at h3
  exact h3

/-- The tangent flow, continuous in all variables. -/
private theorem exists_tangent (h : IsPositivePerturbation D Pbar G U) (hf : Continuous f) {Φ : (X → ℝ) → (X → ℝ) → ℝ≥0 → X → ℝ}
    (h0 : ∀ c k, Φ c k 0 = k) (hΦ : ∀ c k, IsForcedPath (fun _ => shiftedDrift D U c) f (Φ c k)) :
    ∃ J : (X → ℝ) → (X → ℝ) → ℝ≥0 → Matrix X X ℝ, (Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => J p.1 p.2.1 p.2.2) ∧
      (∀ c k t, HasFDerivAt (fun v => Φ c v t) (Matrix.toLin' (J c k t)).toContinuousLinearMap k) ∧
      ∀ c k (t : ℝ≥0) x y, J c k t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, ((D * G (Φ c k s.toNNReal) - 1) * J c k s.toNNReal) x y := by
  have hΦc := continuous_solution h h0 hΦ
  have hGc := Perturbation.continuous_G h
  have hJ (c : X → ℝ) := forcedEquationTangent X _ (Perturbation.isDissipative h c) (fun _ => Perturbation.differentiable_drift h c)
    (by simp only [Perturbation.jacobian h c]; fun_prop) f hf (Φ c) fun k => ⟨h0 c k, hΦ c k⟩
  choose J hJc hJd hJe using hJ
  simp only [Perturbation.jacobian h] at hJe
  refine ⟨J, ?_, hJd, hJe⟩
  have hM : Continuous (uncurry fun (p : (X → ℝ) × (X → ℝ)) (s : ℝ) => D * G (Φ p.1 p.2 s.toNNReal) - 1) := by
    have h1 : Continuous fun q : ((X → ℝ) × (X → ℝ)) × ℝ => (q.1.1, q.1.2, q.2.toNNReal) := by fun_prop
    exact (continuous_const.matrix_mul (hGc.comp (hΦc.comp h1))).sub continuous_const
  have h2 := continuous_linear_parameter hM (J := fun p => J p.1 p.2) (fun p => (hJc p.1).comp (continuous_const.prodMk continuous_id)) fun p => hJe p.1 p.2
  have h3 : Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => ((p.1, p.2.1), p.2.2) := by fun_prop
  exact h2.comp h3

/-- The flow for one path of the noise. -/
public theorem exists_pathFlow (h : IsPositivePerturbation D Pbar G U) (hf : Continuous f) :
    ∃ (Φ : (X → ℝ) → (X → ℝ) → ℝ≥0 → X → ℝ) (K : (X → ℝ) → (X → ℝ) → ℝ≥0 → Matrix X X ℝ), IsPathFlow D Pbar G U f Φ K := by
  have hex (c k : X → ℝ) := (forcedEquationExistsUnique X _ (Perturbation.isDissipative h c) f hf k).exists
  choose Φ h0 hΦ using hex
  obtain ⟨J, hJc, hJd, hJe⟩ := exists_tangent h hf h0 hΦ
  have hD := Perturbation.isUnit_det h
  have hDt := Perturbation.transpose_eq h
  have hDi := Perturbation.inv_transpose h
  have hGc := Perturbation.continuous_G h
  let K : (X → ℝ) → (X → ℝ) → ℝ≥0 → Matrix X X ℝ := fun c k t => D * (J c k t)ᵀ * D⁻¹
  have hKc : Continuous fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => K p.1 p.2.1 p.2.2 := by
    simp only [K]
    fun_prop
  have hM (φ : X → ℝ) : D * (D * G φ - 1)ᵀ = (D * G φ - 1) * D := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hDt, Perturbation.G_transpose h, Matrix.transpose_one, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
  have hKe (c k : X → ℝ) (t : ℝ≥0) (x y : X) : K c k t x y = (1 : Matrix X X ℝ) x y + ∫ s in (0 : ℝ)..t, (K c k s.toNNReal * (D * G (Φ c k s.toNNReal) - 1)) x y := by
    have hJs : Continuous fun s : ℝ => J c k s.toNNReal :=
      hJc.comp (g := fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => J p.1 p.2.1 p.2.2) (f := fun s : ℝ => (c, k, s.toNNReal)) (by fun_prop)
    have hΦs : Continuous fun s : ℝ => Φ c k s.toNNReal := (hΦ c k).continuous.comp continuous_real_toNNReal
    have hMJ : Continuous fun s : ℝ => (D * G (Φ c k s.toNNReal) - 1) * J c k s.toNNReal :=
      ((continuous_const.matrix_mul (hGc.comp hΦs)).sub continuous_const).matrix_mul hJs
    have e1 (s : ℝ) : (K c k s.toNNReal * (D * G (Φ c k s.toNNReal) - 1)) x y =
        ∑ b, ∑ a, D x a * ((D * G (Φ c k s.toNNReal) - 1) * J c k s.toNNReal) b a * D⁻¹ b y := by
      have e2 : K c k s.toNNReal * (D * G (Φ c k s.toNNReal) - 1) = D * ((D * G (Φ c k s.toNNReal) - 1) * J c k s.toNNReal)ᵀ * D⁻¹ := by
        have e3 : D⁻¹ * (D * G (Φ c k s.toNNReal) - 1) = (D * G (Φ c k s.toNNReal) - 1)ᵀ * D⁻¹ := by
          have e4 := congrArg (fun A => D⁻¹ * A * D⁻¹) (hM (Φ c k s.toNNReal))
          simp only [← mul_assoc] at e4
          rw [Matrix.nonsing_inv_mul D hD, one_mul, mul_assoc (D⁻¹ * _) D D⁻¹, Matrix.mul_nonsing_inv D hD, mul_one] at e4
          exact e4.symm
        rw [Matrix.transpose_mul]
        simp only [K, mul_assoc]
        rw [e3]
      rw [e2, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    simp only [e1]
    have hent (b a : X) : Continuous fun s : ℝ => ((D * G (Φ c k s.toNNReal) - 1) * J c k s.toNNReal) b a := hMJ.matrix_elem b a
    rw [intervalIntegral.integral_finsetSum fun b _ => (continuous_finsetSum _ fun a _ => ((hent b a).const_mul _).mul_const _).intervalIntegrable _ _]
    simp only [intervalIntegral.integral_finsetSum fun a _ => (((hent _ a).const_mul _).mul_const _).intervalIntegrable _ _, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
    have e5 (b a : X) : ∫ s in (0 : ℝ)..t, ((D * G (Φ c k s.toNNReal) - 1) * J c k s.toNNReal) b a = J c k t b a - (1 : Matrix X X ℝ) b a := by
      rw [hJe c k t b a, add_sub_cancel_left]
    simp only [e5]
    have e6 : ∑ b, ∑ a, D x a * (J c k t b a - (1 : Matrix X X ℝ) b a) * D⁻¹ b y = (D * (J c k t - 1)ᵀ * D⁻¹ : Matrix X X ℝ) x y := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    rw [e6, Matrix.transpose_sub, Matrix.transpose_one, mul_sub, sub_mul, mul_one, Matrix.mul_nonsing_inv D hD, Matrix.sub_apply, add_sub_cancel]
  refine ⟨Φ, K, h0, hΦ, continuous_solution h h0 hΦ, hKc, fun c k t => ?_, fun c k t x y => ?_, hKe⟩
  · have e : D * (K c k t)ᵀ * D⁻¹ = J c k t := by
      simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose, hDt, hDi]
      rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv D hD, one_mul, mul_assoc, Matrix.mul_nonsing_inv D hD, mul_one]
    rw [e]
    exact hJd c k t
  · -- the transposed matrices solve a linear equation with nonnegative entries off the diagonal
    have hKs : Continuous fun s : ℝ≥0 => K c k s := hKc.comp (g := fun p : (X → ℝ) × (X → ℝ) × ℝ≥0 => K p.1 p.2.1 p.2.2) (f := fun s : ℝ≥0 => (c, k, s)) (by fun_prop)
    have hΦs : Continuous fun s : ℝ≥0 => Φ c k s := (hΦ c k).continuous
    obtain ⟨h1, -, h2⟩ := linearFlowOrder X (fun s => (D * G (Φ c k s) - 1)ᵀ) (fun s => (K c k s)ᵀ) (by fun_prop) hKs.matrix_transpose
      (fun s a b hab => by
        rw [Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply_ne hab.symm, sub_zero]
        exact h.nonneg _ _ _)
      (fun s a b => by
        rw [Matrix.transpose_apply, hKe c k s b a]
        congr 1
        · simp only [Matrix.one_apply, eq_comm]
        · simp only [← Matrix.transpose_mul, Matrix.transpose_apply])
    refine ⟨h1 t y x, ?_⟩
    have h3 := h2 (Pbar - 1)ᵀ t (fun s _ a b => by
      rw [Matrix.transpose_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.sub_apply]
      exact sub_le_sub_right (h.le _ _ _) _) y x
    rwa [← Matrix.transpose_smul, Matrix.exp_transpose] at h3

end Phi44Eps.Proofs.PositiveHS
