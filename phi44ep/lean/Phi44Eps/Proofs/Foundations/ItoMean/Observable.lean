module

public import Phi44Eps.Proofs.Foundations.ItoMean.Moments
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Functions of polynomial growth along a process

Steps of `ItoMean.Stmt`: the function `G` is jointly continuous and of polynomial growth, since its derivatives are; and the means of such functions along a continuous process with
bounded moments are continuous in the time.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44Eps.Proofs.MeanIto

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G Gt : ℝ → E → ℝ} {G₁ : ℝ → E → E →L[ℝ] ℝ} {T C : ℝ} {p : ℕ}

omit [NormedSpace ℝ E] in
/-- A slice of a jointly continuous function is continuous. -/
public theorem slice_continuous {F : Type*} [TopologicalSpace F] {H : ℝ → E → F} (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ)) {u : ℝ} (hu : u ∈ Icc 0 T) :
    Continuous (H u) :=
  hH.comp_continuous (f := fun z => (u, z)) (by fun_prop) fun _ => ⟨hu, mem_univ _⟩

private theorem space_diff (hC : 0 ≤ C) {t : ℝ} (hG₁ : ∀ z, HasFDerivAt (G t) (G₁ t z) z) (hgr : ∀ z, ‖G₁ t z‖ ≤ C * (1 + ‖z‖) ^ p) (z w : E) :
    |G t z - G t w| ≤ C * (1 + (‖w‖ + ‖z - w‖)) ^ p * ‖z - w‖ := by
  refine (convex_closedBall w ‖z - w‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := G t) (f' := G₁ t) (fun y _ => (hG₁ y).hasFDerivWithinAt) (fun y hy => ?_)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [dist_eq_norm])
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have : ‖y‖ ≤ ‖w‖ + ‖z - w‖ := by
    calc
      ‖y‖ = ‖w + (y - w)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  exact (hgr y).trans (by gcongr)

/-- `G` has polynomial growth. -/
public theorem growth_of_deriv (hT : 0 ≤ T) (hC : 0 ≤ C) (hGt : ∀ t ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun s => G s z) (Gt t z) (Icc 0 T) t)
    (hG₁ : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (G t) (G₁ t z) z) (hgt : ∀ t ∈ Icc 0 T, ∀ z, |Gt t z| ≤ C * (1 + ‖z‖) ^ p)
    (hg₁ : ∀ t ∈ Icc 0 T, ∀ z, ‖G₁ t z‖ ≤ C * (1 + ‖z‖) ^ p) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t ∈ Icc 0 T, ∀ z, ‖G t z‖ ≤ C' * (1 + ‖z‖) ^ (p + 1) := by
  refine ⟨|G 0 0| + C * T + C, by positivity, fun t ht z => ?_⟩
  have h1 := space_diff hC (hG₁ t ht) (hg₁ t ht) z 0
  have h2 : |G t 0 - G 0 0| ≤ C * T := by
    have h := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => G s 0) (fun s hs => hGt s hs 0) (C := C)
      (fun s hs => by simpa using hgt s hs 0) (left_mem_Icc.2 hT) ht
    rw [sub_zero, Real.norm_of_nonneg ht.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 hC)
  simp only [norm_zero, zero_add, sub_zero] at h1
  have h3 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (p + 1) := one_le_pow₀ (by linarith [norm_nonneg z])
  have h4 : C * (1 + ‖z‖) ^ p * ‖z‖ ≤ C * (1 + ‖z‖) ^ (p + 1) := by
    rw [pow_succ, ← mul_assoc]
    gcongr
    linarith
  have h5 : |G 0 0| + C * T ≤ (|G 0 0| + C * T) * (1 + ‖z‖) ^ (p + 1) := le_mul_of_one_le_right (by positivity) h3
  have h6 : G t z = (G t z - G t 0) + (G t 0 - G 0 0) + G 0 0 := by ring
  rw [Real.norm_eq_abs, h6, add_mul]
  exact (abs_add_three _ _ _).trans (by linarith)

/-- `G` is jointly continuous. -/
public theorem continuousOn_of_deriv (hC : 0 ≤ C) (hGt : ∀ t ∈ Icc 0 T, ∀ z, HasDerivWithinAt (fun s => G s z) (Gt t z) (Icc 0 T) t)
    (hG₁ : ∀ t ∈ Icc 0 T, ∀ z, HasFDerivAt (G t) (G₁ t z) z) (hg₁ : ∀ t ∈ Icc 0 T, ∀ z, ‖G₁ t z‖ ≤ C * (1 + ‖z‖) ^ p) :
    ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ) := by
  rintro ⟨s, w⟩ ⟨hs, -⟩
  have h1 : Tendsto (fun q : ℝ × E => G q.1 q.2 - G q.1 w) (𝓝[Icc 0 T ×ˢ univ] (s, w)) (𝓝 0) := by
    have hc : Continuous fun q : ℝ × E => C * (1 + (‖w‖ + ‖q.2 - w‖)) ^ p * ‖q.2 - w‖ := by fun_prop
    have h0 := hc.tendsto (s, w)
    simp only [sub_self, norm_zero, mul_zero] at h0
    refine squeeze_zero_norm' ?_ (h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact space_diff hC (hG₁ q.1 hq.1) (hg₁ q.1 hq.1) q.2 w
  have h2 : Tendsto (fun q : ℝ × E => G q.1 w) (𝓝[Icc 0 T ×ˢ univ] (s, w)) (𝓝 (G s w)) :=
    (hGt s hs w).continuousWithinAt.tendsto.comp
      (continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun q (hq : q ∈ Icc 0 T ×ˢ (univ : Set E)) => hq.1))
  have h := h1.add h2
  simp only [sub_add_cancel, zero_add] at h
  exact h

end Deterministic

section Means

variable {Ω V F : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  [NormedAddCommGroup F] {T C : ℝ} {p : ℕ} {Z : ℝ → Ω → V}

/-- The increments in time of a function of polynomial growth along the process tend to zero, also with a weight. -/
public theorem tendsto_diff {H : ℝ → V → F} (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ))
    (hgr : ∀ t ∈ Icc 0 T, ∀ z, ‖H t z‖ ≤ C * (1 + ‖z‖) ^ p) (mZ : ∀ t, Measurable (Z t)) (hZ : BddMoments P (Icc 0 T) Z)
    (cZ : ∀ ω, Continuous fun t => Z t ω) {W : ℝ → Ω → ℝ} (mW : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (W t) P) (hW : BddMoments P (Icc 0 T) W) {s : ℝ} (hs : s ∈ Icc 0 T) :
    BddMoments P (Icc 0 T) (fun u ω => ‖H u (Z u ω) - H s (Z s ω)‖) ∧
      Tendsto (fun u => ∫ ω, ‖H u (Z u ω) - H s (Z s ω)‖ * |W u ω| ∂P) (𝓝[Icc 0 T] s) (𝓝 0) := by
  have mρ (u : ℝ) (hu : u ∈ Icc 0 T) : AEStronglyMeasurable (fun ω => ‖H u (Z u ω) - H s (Z s ω)‖) P := by
    have hc : Continuous fun q : V × V => ‖H u q.1 - H s q.2‖ :=
      (((hH.comp_continuous (f := fun z : V => (u, z)) (by fun_prop) fun _ => ⟨hu, mem_univ _⟩).comp continuous_fst).sub
        ((hH.comp_continuous (f := fun z : V => (s, z)) (by fun_prop) fun _ => ⟨hs, mem_univ _⟩).comp continuous_snd)).norm
    exact (hc.measurable.comp ((mZ u).prodMk (mZ s))).aestronglyMeasurable
  have mP (u : ℝ) : AEStronglyMeasurable (fun ω => C * (1 + ‖Z u ω‖) ^ p) P := (((mZ u).norm.const_add 1).pow_const p |>.const_mul C).aestronglyMeasurable
  have hρ : BddMoments P (Icc 0 T) (fun u ω => ‖H u (Z u ω) - H s (Z s ω)‖) := by
    have hp := hZ.poly (fun u _ => (mZ u).aestronglyMeasurable) C p
    refine (hp.add (hp.comp (J' := Icc 0 T) (f := fun _ => s) fun _ _ => hs) (fun u _ => mP u) fun _ _ => mP s).mono mρ fun u hu => ae_of_all _ fun ω => ?_
    rw [norm_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hgr u hu _) (hgr s hs _)).trans (Real.le_norm_self _))
  refine ⟨hρ, ?_⟩
  have h := tendsto_integral_mul (l := 𝓝[Icc 0 T] s) self_mem_nhdsWithin mρ mW hρ hW (ae_of_all _ fun ω => by
    have h1 : Tendsto (fun u => (u, Z u ω)) (𝓝[Icc 0 T] s) (𝓝[Icc 0 T ×ˢ univ] (s, Z s ω)) :=
      (continuous_id.prodMk (cZ ω)).continuousWithinAt.tendsto_nhdsWithin (fun u hu => ⟨hu, mem_univ _⟩)
    exact tendsto_iff_norm_sub_tendsto_zero.1 ((hH (s, Z s ω) ⟨hs, mem_univ _⟩).tendsto.comp h1))
  simpa only [abs_norm] using h

/-- A function of polynomial growth along the process has bounded moments. -/
public theorem bddMoments_comp {H : ℝ → V → F} (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ))
    (hgr : ∀ t ∈ Icc 0 T, ∀ z, ‖H t z‖ ≤ C * (1 + ‖z‖) ^ p) (mZ : ∀ t, Measurable (Z t)) (hZ : BddMoments P (Icc 0 T) Z) :
    BddMoments P (Icc 0 T) (fun u ω => ‖H u (Z u ω)‖) :=
  (hZ.poly (fun u _ => (mZ u).aestronglyMeasurable) C p).mono
    (fun u hu => ((hH.comp_continuous (f := fun z : V => (u, z)) (by fun_prop) fun _ => ⟨hu, mem_univ _⟩).norm.measurable.comp (mZ u)).aestronglyMeasurable)
    fun u hu => ae_of_all _ fun ω => by
      rw [norm_norm]
      exact (hgr u hu _).trans (Real.le_norm_self _)

/-- The means of a real function of polynomial growth along the process exist and are continuous in the time. -/
public theorem mean_continuousOn {H : ℝ → V → ℝ} (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ))
    (hgr : ∀ t ∈ Icc 0 T, ∀ z, ‖H t z‖ ≤ C * (1 + ‖z‖) ^ p) (mZ : ∀ t, Measurable (Z t)) (hZ : BddMoments P (Icc 0 T) Z)
    (cZ : ∀ ω, Continuous fun t => Z t ω) :
    (∀ t ∈ Icc 0 T, Integrable (fun ω => H t (Z t ω)) P) ∧ ContinuousOn (fun t => ∫ ω, H t (Z t ω) ∂P) (Icc 0 T) := by
  have mH (u : ℝ) (hu : u ∈ Icc 0 T) : AEStronglyMeasurable (fun ω => H u (Z u ω)) P :=
    ((hH.comp_continuous (f := fun z : V => (u, z)) (by fun_prop) fun _ => ⟨hu, mem_univ _⟩).measurable.comp (mZ u)).aestronglyMeasurable
  have hi (u : ℝ) (hu : u ∈ Icc 0 T) : Integrable (fun ω => H u (Z u ω)) P :=
    (integrable_norm_iff (mH u hu)).1 ((bddMoments_comp hH hgr mZ hZ).integrable hu (mH u hu).norm)
  refine ⟨hi, fun s hs => ?_⟩
  have h := (tendsto_diff hH hgr mZ hZ cZ (W := fun _ _ => 1) (fun _ _ => aestronglyMeasurable_const) (BddMoments.const 1) hs).2
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [← integral_sub (hi u hu) (hi s hs)]
  simpa only [abs_one, mul_one] using norm_integral_le_integral_norm (μ := P) fun ω => H u (Z u ω) - H s (Z s ω)

end Means

end Phi44Eps.Proofs.MeanIto
