module

public import Phi44Eps.Defs.P1a.Scaling
public import Phi44Eps.Defs.S1112.SignedMeasures
public import Phi44Eps.Defs.S7.Shapes
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# The local quartic vertex as a function of configurations

Paper `paper/phi44eps.tex`, lines 4231–4238: `Q(z) = ∫ ∏ᵢ qᵢ(x + ℓzᵢ) dx`, here `vertexForm ℓ q z = ∫ ∏ᵢ qᵢ(ℓ(a + zᵢ)) da`. For functions `qᵢ ∈ C_c(ℝ³)` it is a uniform limit of functions of configurations with a finite
Lipschitz constant (`exists_lipschitz_approx`): the approximation is made here, and not in (e.scal.four) as in the paper. Its integral against the law of four independent points is a product (`integral_vertex_star`).
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace Phi44Eps.Proofs.ScalingFour

/-- `∫ ∏ᵢ qᵢ(ℓ(a + zᵢ)) da`. -/
@[expose] noncomputable def vertexForm (ℓ : ℝ) (q : Fin 4 → Space → ℝ) (z : Fin 4 → Space) : ℝ := ∫ a : Space, ∏ i, q i (ℓ • (a + z i))

/-- A difference of products of four numbers of size at most `M`. -/
theorem abs_prod_sub_prod_le {M : ℝ} {u v : Fin 4 → ℝ} (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ M) : |∏ i, u i - ∏ i, v i| ≤ M ^ 3 * ∑ i, |u i - v i| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hu 0)
  have h3 {x y z d : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M) : |d * (x * y * z)| ≤ M ^ 3 * |d| := by
    rw [abs_mul, abs_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg d)
    calc |x| * |y| * |z| ≤ M * M * M := by gcongr
      _ = M ^ 3 := by ring
  rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four]
  have e : u 0 * u 1 * u 2 * u 3 - v 0 * v 1 * v 2 * v 3 =
      (u 0 - v 0) * (u 1 * u 2 * u 3) + (u 1 - v 1) * (v 0 * u 2 * u 3) + (u 2 - v 2) * (v 0 * v 1 * u 3) + (u 3 - v 3) * (v 0 * v 1 * v 2) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h4 := abs_add_le ((u 0 - v 0) * (u 1 * u 2 * u 3) + (u 1 - v 1) * (v 0 * u 2 * u 3)) ((u 2 - v 2) * (v 0 * v 1 * u 3))
  have h5 := abs_add_le ((u 0 - v 0) * (u 1 * u 2 * u 3)) ((u 1 - v 1) * (v 0 * u 2 * u 3))
  have a0 := h3 (d := u 0 - v 0) (hu 1) (hu 2) (hu 3)
  have a1 := h3 (d := u 1 - v 1) (hv 0) (hu 2) (hu 3)
  have a2 := h3 (d := u 2 - v 2) (hv 0) (hv 1) (hu 3)
  have a3 := h3 (d := u 3 - v 3) (hv 0) (hv 1) (hv 2)
  linarith

variable {ℓ A M : ℝ} {q p : Fin 4 → Space → ℝ}

theorem vertexForm_translate (ℓ : ℝ) (q : Fin 4 → Space → ℝ) (z : Fin 4 → Space) (c : Space) : vertexForm ℓ q (fun i => z i + c) = vertexForm ℓ q z := by
  have h := integral_add_right_eq_self (μ := (volume : Measure Space)) (fun a => ∏ i, q i (ℓ • (a + z i))) c
  rw [vertexForm, vertexForm, ← h]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [add_assoc, add_comm c]

private theorem isCc_factor (hℓ : 0 < ℓ) {f : Space → ℝ} (hf : IsCc f) (w : Space) : IsCc fun a => f (ℓ • (a + w)) := by
  refine ⟨hf.1.comp (by fun_prop), ?_⟩
  have h := hf.2.comp_homeomorph ((Homeomorph.addRight w).trans (Homeomorph.smulOfNeZero ℓ hℓ.ne'))
  exact h

theorem integrable_vertex (hℓ : 0 < ℓ) (hq : ∀ i, IsCc (q i)) (z : Fin 4 → Space) : Integrable fun a : Space => ∏ i, q i (ℓ • (a + z i)) := by
  have hc : Continuous fun a : Space => ∏ i, q i (ℓ • (a + z i)) := continuous_finsetProd _ fun i _ => (isCc_factor hℓ (hq i) (z i)).1
  refine hc.integrable_of_hasCompactSupport ?_
  refine (isCc_factor hℓ (hq 0) (z 0)).2.mono fun a ha => ?_
  rw [Function.mem_support] at ha ⊢
  exact fun h => ha (prod_eq_zero (mem_univ 0) h)

/-- The integral of a bounded function that vanishes outside two balls. -/
private theorem abs_integral_le_two_balls {F : Space → ℝ} {B r : ℝ} (c c' : Space) (hB : 0 ≤ B) (hF : ∀ a, |F a| ≤ B)
    (h0 : ∀ a, a ∉ Metric.closedBall c r → a ∉ Metric.closedBall c' r → F a = 0) : |∫ a, F a| ≤ 2 * volume.real (Metric.closedBall (0 : Space) r) * B := by
  have hfin : volume (Metric.closedBall c r ∪ Metric.closedBall c' r) < ⊤ := ((isCompact_closedBall c r).union (isCompact_closedBall c' r)).measure_lt_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall c r ∪ Metric.closedBall c' r) fun a ha => h0 a (fun h => ha (Or.inl h)) fun h => ha (Or.inr h)]
  have h1 := norm_setIntegral_le_of_norm_le_const (f := F) (C := B) hfin fun a _ => (Real.norm_eq_abs _).trans_le (hF a)
  have h2 := measureReal_union_le (μ := (volume : Measure Space)) (Metric.closedBall c r) (Metric.closedBall c' r)
  have h3 (c : Space) : volume.real (Metric.closedBall c r) = volume.real (Metric.closedBall (0 : Space) r) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall_center]
  rw [h3 c, h3 c'] at h2
  calc |∫ a in _, F a| ≤ B * volume.real (Metric.closedBall c r ∪ Metric.closedBall c' r) := h1
    _ ≤ B * (volume.real (Metric.closedBall (0 : Space) r) + volume.real (Metric.closedBall (0 : Space) r)) := mul_le_mul_of_nonneg_left h2 hB
    _ = _ := by ring

private theorem lt_norm_smul (hℓ : 0 < ℓ) {a c : Space} (h : a ∉ Metric.closedBall (-c) (A / ℓ)) : A < ‖ℓ • (a + c)‖ := by
  rw [Metric.mem_closedBall, not_le, dist_eq_norm, sub_neg_eq_add] at h
  rwa [norm_smul, Real.norm_of_nonneg hℓ.le, mul_comm, ← div_lt_iff₀ hℓ]

/-- Two products that are close and vanish outside two balls of radius `A/ℓ` have close integrals. -/
private theorem vertex_sub_le (hℓ : 0 < ℓ) (hq : ∀ i, IsCc (q i)) (hp : ∀ i, IsCc (p i)) (hqA : ∀ i, ∀ x : Space, A < ‖x‖ → q i x = 0) (hpA : ∀ i, ∀ x : Space, A < ‖x‖ → p i x = 0)
    (hqM : ∀ i x, |q i x| ≤ M) (hpM : ∀ i x, |p i x| ≤ M) {z w : Fin 4 → Space} {D : ℝ} (hD : ∀ a : Space, ∑ i, |q i (ℓ • (a + z i)) - p i (ℓ • (a + w i))| ≤ D) :
    |vertexForm ℓ q z - vertexForm ℓ p w| ≤ 2 * volume.real (Metric.closedBall (0 : Space) (A / ℓ)) * (M ^ 3 * D) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hqM 0 0)
  have hD0 : 0 ≤ D := (sum_nonneg fun _ _ => abs_nonneg _).trans (hD 0)
  rw [vertexForm, vertexForm, ← integral_sub (integrable_vertex hℓ hq z) (integrable_vertex hℓ hp w)]
  refine abs_integral_le_two_balls (-z 0) (-w 0) (mul_nonneg (pow_nonneg hM 3) hD0) (fun a => ?_) fun a h h' => ?_
  · exact (abs_prod_sub_prod_le (fun i => hqM i _) fun i => hpM i _).trans (mul_le_mul_of_nonneg_left (hD a) (pow_nonneg hM 3))
  · have h1 : ∏ i, q i (ℓ • (a + z i)) = 0 := prod_eq_zero (mem_univ 0) (hqA 0 _ (lt_norm_smul hℓ h))
    have h2 : ∏ i, p i (ℓ • (a + w i)) = 0 := prod_eq_zero (mem_univ 0) (hpA 0 _ (lt_norm_smul hℓ h'))
    rw [h1, h2, sub_zero]

/-- The vertex is a uniform limit of functions of configurations with a finite Lipschitz constant. -/
theorem exists_lipschitz_approx (hℓ : 0 < ℓ) (hq : ∀ i, IsCc (q i)) {η : ℝ} (hη : 0 < η) :
    ∃ (L : ℝ) (f : (Fin 4 → Space) → ℝ), 0 < L ∧ IsLipschitzTest f ∧ ∀ z, |vertexForm ℓ q z - L * f z| ≤ η := by
  -- bounds for the functions
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ i, ∀ x : Space, A < ‖x‖ → q i x = 0 := by
    choose r hr using fun i => (hq i).2.isCompact.isBounded.exists_norm_le
    refine ⟨∑ i, |r i|, fun i x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    exact (((hr i x h).trans (le_abs_self _)).trans (single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _) (mem_univ i))).not_gt hx
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, |q i x| ≤ M := by
    choose r hr using fun i => (hq i).1.bounded_above_of_compact_support (hq i).2
    refine ⟨∑ i, |r i|, sum_nonneg fun _ _ => abs_nonneg _, fun i x => ?_⟩
    exact ((hr i x).trans (le_abs_self _)).trans (single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _) (mem_univ i))
  set v := volume.real (Metric.closedBall (0 : Space) (A / ℓ))
  have hv : 0 ≤ v := measureReal_nonneg
  -- the approximation
  set δ := min 1 (η / (2 * v * ((M + 1) ^ 3 * 4) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  choose p hp1 hp2 hp3 using fun i => (hq i).1.exists_contDiff_approx ⊤ (ε := fun _ => δ) continuous_const fun _ => hδ0
  have hpc (i : Fin 4) : IsCc (p i) := ⟨(hp1 i).continuous, (hq i).2.mono (hp3 i)⟩
  have hpA (i : Fin 4) (x : Space) (hx : A < ‖x‖) : p i x = 0 := by
    by_contra h
    exact hp3 i h (hA i x hx)
  have hclose (i : Fin 4) (x : Space) : |q i x - p i x| ≤ δ := by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact (hp2 i x).le
  have hpM (i : Fin 4) (x : Space) : |p i x| ≤ M + 1 := by
    have h1 := hclose i x
    have h2 := hM i x
    have h3 := abs_sub_abs_le_abs_sub (p i x) (q i x)
    rw [abs_sub_comm] at h3
    have h4 : δ ≤ 1 := min_le_left _ _
    linarith
  choose K hK using fun i => ContDiff.lipschitzWith_of_hasCompactSupport (hpc i).2 (hp1 i) (by simp)
  set K' : ℝ := ∑ i, (K i : ℝ)
  have hK' (i : Fin 4) : (K i : ℝ) ≤ K' := single_le_sum (f := fun i => (K i : ℝ)) (fun _ _ => NNReal.coe_nonneg _) (mem_univ i)
  have hK0 : 0 ≤ K' := sum_nonneg fun _ _ => NNReal.coe_nonneg _
  set L := 2 * v * ((M + 1) ^ 3 * (K' * ℓ)) + 1
  have hL : 0 < L := by positivity
  refine ⟨L, fun z => L⁻¹ * vertexForm ℓ p z, hL, ⟨fun z c => by simp only [vertexForm_translate], fun z w => ?_⟩, fun z => ?_⟩
  · have hD (a : Space) : ∑ i, |p i (ℓ • (a + z i)) - p i (ℓ • (a + w i))| ≤ K' * ℓ * ∑ i, ‖z i - w i‖ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h := (hK i).dist_le_mul (ℓ • (a + z i)) (ℓ • (a + w i))
      rw [Real.dist_eq, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg hℓ.le, ← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK' i) hℓ.le) (norm_nonneg _))
    have h := vertex_sub_le hℓ hpc hpc hpA hpA hpM hpM hD
    have hs : 0 ≤ ∑ i, ‖z i - w i‖ := sum_nonneg fun _ _ => norm_nonneg _
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL]
    refine h.trans ?_
    have e : 2 * v * ((M + 1) ^ 3 * (K' * ℓ * ∑ i, ‖z i - w i‖)) = (L - 1) * ∑ i, ‖z i - w i‖ := by
      simp only [L]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hs
  · rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
    have hD (a : Space) : ∑ i, |q i (ℓ • (a + z i)) - p i (ℓ • (a + z i))| ≤ 4 * δ := by
      refine (sum_le_sum fun i _ => hclose i _).trans (le_of_eq ?_)
      simp
    refine (vertex_sub_le hℓ hq hpc hA hpA (fun i x => (hM i x).trans (by linarith)) hpM hD).trans ?_
    have hB : 0 < 2 * v * ((M + 1) ^ 3 * 4) + 1 := by positivity
    have h1 : δ * (2 * v * ((M + 1) ^ 3 * 4) + 1) ≤ η := (le_div_iff₀ hB).1 (min_le_right _ _)
    calc 2 * v * ((M + 1) ^ 3 * (4 * δ)) = δ * (2 * v * ((M + 1) ^ 3 * 4) + 1) - δ := by ring
      _ ≤ η := by linarith

theorem stronglyMeasurable_vertex (hq : ∀ i, IsCc (q i)) (ℓ : ℝ) : StronglyMeasurable (vertexForm ℓ q) := by
  have hc : Continuous fun y : (Fin 4 → Space) × Space => ∏ i, q i (ℓ • (y.2 + y.1 i)) := continuous_finsetProd _ fun i _ => (hq i).1.comp (by fun_prop)
  exact hc.stronglyMeasurable.integral_prod_right'

/-- The vertex against the law of four independent points with the law `P` (line 4238). -/
theorem integral_vertex_star (hℓ : 0 < ℓ) (hq : ∀ i, IsCc (q i)) (P : Measure Space) [IsProbabilityMeasure P] :
    ∫ z, vertexForm ℓ q z ∂starConfig (fun _ : Fin 4 => P) = ∫ a : Space, ∏ i, ∫ w, q i (ℓ • (a + w)) ∂P := by
  have hm : Measurable (pinConfig : (Fin 4 → Space) → Fin 4 → Space) := by unfold pinConfig; fun_prop
  have hpin (z : Fin 4 → Space) : vertexForm ℓ q (pinConfig z) = vertexForm ℓ q z := by
    have e : pinConfig z = fun i => z i + -z 0 := by
      funext i
      rw [pinConfig, sub_eq_add_neg]
    rw [e]
    exact vertexForm_translate ℓ q z (-z 0)
  rw [starConfig, integral_map hm.aemeasurable (stronglyMeasurable_vertex hq ℓ).aestronglyMeasurable]
  simp only [hpin]
  have hc : Continuous fun y : (Fin 4 → Space) × Space => ∏ i, q i (ℓ • (y.2 + y.1 i)) := continuous_finsetProd _ fun i _ => (hq i).1.comp (by fun_prop)
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, |q i x| ≤ M := by
    choose r hr using fun i => (hq i).1.bounded_above_of_compact_support (hq i).2
    refine ⟨∑ i, |r i|, sum_nonneg fun _ _ => abs_nonneg _, fun i x => ?_⟩
    exact ((hr i x).trans (le_abs_self _)).trans (single_le_sum (f := fun i => |r i|) (fun _ _ => abs_nonneg _) (mem_univ i))
  have hint : Integrable (fun y : (Fin 4 → Space) × Space => ∏ i, q i (ℓ • (y.2 + y.1 i))) ((Measure.pi fun _ : Fin 4 => P).prod volume) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨ae_of_all _ fun z => integrable_vertex hℓ hq z, ?_⟩
    have hq0 (z : Fin 4 → Space) : Integrable fun a : Space => M ^ 3 * |q 0 (ℓ • (a + z 0))| :=
      (((isCc_factor hℓ (hq 0) (z 0)).1.integrable_of_hasCompactSupport (isCc_factor hℓ (hq 0) (z 0)).2).abs).const_mul _
    refine Integrable.mono' (integrable_const (∫ a : Space, M ^ 3 * |q 0 (ℓ • a)|)) hc.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_mono (integrable_vertex hℓ hq z).norm (hq0 z) fun a => ?_).trans_eq (integral_add_right_eq_self (μ := (volume : Measure Space)) (fun a => M ^ 3 * |q 0 (ℓ • a)|) (z 0))
    dsimp only
    rw [Real.norm_eq_abs, abs_prod, Fin.prod_univ_four]
    calc _ = |q 1 (ℓ • (a + z 1))| * |q 2 (ℓ • (a + z 2))| * |q 3 (ℓ • (a + z 3))| * |q 0 (ℓ • (a + z 0))| := by ring
      _ ≤ M * M * M * |q 0 (ℓ • (a + z 0))| := by gcongr <;> exact hM _ _
      _ = _ := by ring
  have h := integral_integral_swap (f := fun (z : Fin 4 → Space) (a : Space) => ∏ i, q i (ℓ • (a + z i))) hint
  simp only [vertexForm]
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun a => integral_fintype_prod_eq_prod fun i w => q i (ℓ • (a + w)))

end Phi44Eps.Proofs.ScalingFour
