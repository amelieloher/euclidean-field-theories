module

public import Mathlib.Probability.BrownianMotion.Basic
import Phi44Eps.Proofs.Foundations.Noise.CubeModification
import Phi44Eps.Proofs.Foundations.Noise.ProjectiveLimit
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A continuous Brownian process

Extend the finite-dimensional Gaussian Brownian laws, use the fourth moment of
the increments to get continuous versions on bounded intervals, and glue them
using agreement on countable dense subsets.
-/

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Phi44Eps.Proofs.Noise

private noncomputable def radius (n : ℕ) : ℝ := n + 1

private def box {k : ℕ} (n : ℕ) : Set (Fin k → ℝ) :=
  Icc (fun _ => -radius n) (fun _ => radius n)

private noncomputable def rescale {k : ℕ} (n : ℕ) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (2 * radius n) * u i - radius n

private noncomputable def unscale {k : ℕ} (n : ℕ) (x : Fin k → ℝ) : Fin k → ℝ :=
  fun i => (x i + radius n) / (2 * radius n)

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem rescale_unscale {k : ℕ} (n : ℕ) (x : Fin k → ℝ) :
    rescale n (unscale n x) = x := by
  ext i
  have hn := (radius_pos n).ne'
  simp [rescale, unscale, div_eq_mul_inv, mul_comm, mul_left_comm, hn]

private theorem rescale_mem {k : ℕ} (n : ℕ) {u : Fin k → ℝ} (hu : u ∈ Icc 0 1) :
    rescale n u ∈ box n := by
  have hn := radius_pos n
  exact ⟨fun i => by have := hu.1 i; simp only [Pi.zero_apply] at this
                     dsimp [rescale]; nlinarith,
         fun i => by have := hu.2 i; simp only [Pi.one_apply] at this
                     dsimp [rescale]; nlinarith⟩

private theorem unscale_mem {k : ℕ} (n : ℕ) {x : Fin k → ℝ} (hx : x ∈ box n) :
    unscale n x ∈ Icc 0 1 := by
  have hn : 0 < 2 * radius n := by have := radius_pos n; positivity
  exact ⟨fun i => div_nonneg (by have := hx.1 i; linarith) hn.le,
    fun i => (div_le_one hn).2 (by have := hx.2 i; linarith)⟩

private theorem box_mono {k : ℕ} {n m : ℕ} (h : n ≤ m) :
    (box n : Set (Fin k → ℝ)) ⊆ box m := by
  have hr : radius n ≤ radius m := by unfold radius; gcongr
  exact Icc_subset_Icc (fun _ => neg_le_neg hr) (fun _ => hr)

private theorem box_nhds {k : ℕ} (x : Fin k → ℝ) :
    ∃ n, (box n : Set (Fin k → ℝ)) ∈ 𝓝 x := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hnr : ‖x‖ < radius n := by unfold radius; linarith
  refine ⟨n, mem_of_superset (Metric.ball_mem_nhds x (sub_pos.mpr hnr)) fun y hy => ?_⟩
  have hnorm : ‖y‖ ≤ radius n := by
    have := norm_le_insert' y x
    rw [Metric.mem_ball, dist_eq_norm] at hy
    linarith
  have hb (i : Fin k) := (norm_le_pi_norm y i).trans hnorm
  exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩

private theorem rescale_dist {k : ℕ} (n : ℕ) (u w : Fin k → ℝ) :
    dist (rescale n u) (rescale n w) = (2 * radius n) * dist u w := by
  rw [dist_eq_norm, dist_eq_norm, show rescale n u - rescale n w =
      (2 * radius n) • (u - w) by ext i; simp [rescale]; ring, norm_smul,
    Real.norm_of_nonneg (by have := radius_pos n; positivity)]

/-- A local Kolmogorov moment estimate on each centered box gives a global modification. -/
private theorem exists_globalContinuousModification {k : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : (Fin k → ℝ) → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hM : ∀ n : ℕ, ∃ M ≥ 0, ∀ s ∈ (box n : Set (Fin k → ℝ)), ∀ t ∈ box n,
      ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P ≤ ENNReal.ofReal (M * dist s t ^ ((k : ℝ) + q))) :
    ∃ Y : (Fin k → ℝ) → Ω → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ t, Y t =ᵐ[P] X t) ∧ ∀ ω, Continuous (fun t => Y t ω) := by
  classical
  have hlocal (n : ℕ) : ∃ Y : (Fin k → ℝ) → Ω → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ t ∈ box n, Y t =ᵐ[P] X t) ∧
      ∀ ω, ContinuousOn (fun t => Y t ω) (box n) := by
    obtain ⟨M, hM₀, hMn⟩ := hM n
    have hr : 0 ≤ 2 * radius n := by have := radius_pos n; positivity
    obtain ⟨Z, hZm, hZe, hZc⟩ :=
      exists_cubeContinuousModification (P := P) (X := fun u => X (rescale n u))
        (fun _ => hX _) hp hq (M := M * (2 * radius n) ^ ((k : ℝ) + q)) (by positivity) (by
          intro u hu w hw
          have h := hMn _ (rescale_mem n hu) _ (rescale_mem n hw)
          rwa [rescale_dist, Real.mul_rpow hr dist_nonneg, ← mul_assoc] at h)
    refine ⟨fun x => Z (unscale n x), fun _ => hZm _, ?_, ?_⟩
    · intro x hx
      simpa only [rescale_unscale] using hZe (unscale n x) (unscale_mem n hx)
    · intro ω
      have hc : Continuous (unscale (k := k) n) :=
        continuous_pi fun i => ((continuous_apply i).add_const _).div_const _
      exact (hZc ω).comp hc.continuousOn (fun _ => unscale_mem n)
  choose Y hYm hYe hYc using hlocal
  let (n : ℕ) : Nonempty (box n : Set (Fin k → ℝ)) :=
    ⟨⟨0, fun _ => neg_nonpos.mpr (radius_pos n).le, fun _ => (radius_pos n).le⟩⟩
  let D (n i : ℕ) : Fin k → ℝ := (denseSeq (box n : Set (Fin k → ℝ)) i).val
  have hD (n i : ℕ) : D n i ∈ box n := (denseSeq (box n : Set (Fin k → ℝ)) i).property
  let G := {ω | ∀ n m i : ℕ, n ≤ m → Y n (D n i) ω = Y m (D n i) ω}
  have hG : MeasurableSet G := by
    unfold G
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_eq_fun (hYm _ _) (hYm _ _)
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    apply ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 fun i => ?_
    by_cases h : n ≤ m
    · filter_upwards [hYe n _ (hD n i), hYe m _ (box_mono h (hD n i))] with ω h₁ h₂ _
      exact h₁.trans h₂.symm
    · exact Eventually.of_forall fun _ hnm => (h hnm).elim
  have hagree {ω : Ω} (hω : ω ∈ G) {n m : ℕ} (hnm : n ≤ m) {x : Fin k → ℝ}
      (hx : x ∈ box n) : Y n x ω = Y m x ω := by
    let A := (box n : Set (Fin k → ℝ))
    have h₁ : Continuous (fun x : A => Y n x ω) := (hYc n ω).domRestrict
    have h₂ : Continuous (fun x : A => Y m x ω) :=
      ((hYc m ω).mono (box_mono hnm)).domRestrict
    have he : ∀ a : A, Y n a ω = Y m a ω := fun a =>
      (denseRange_denseSeq A).induction_on a (isClosed_eq h₁ h₂) (fun i => hω n m i hnm)
    exact he ⟨x, hx⟩
  have hex (x : Fin k → ℝ) : ∃ n, x ∈ box n := by
    obtain ⟨n, hn⟩ := box_nhds x
    exact ⟨n, mem_of_mem_nhds hn⟩
  let j (x : Fin k → ℝ) := (hex x).choose
  have hj (x : Fin k → ℝ) : x ∈ box (j x) := (hex x).choose_spec
  let Z (x : Fin k → ℝ) (ω : Ω) := if ω ∈ G then Y (j x) x ω else 0
  refine ⟨Z, fun _ => (hYm _ _).ite hG measurable_const, ?_, ?_⟩
  · intro x
    filter_upwards [hGae, hYe (j x) x (hj x)] with ω hw he
    simpa only [Z, ite_eq_left hw] using he
  · intro ω
    by_cases hω : ω ∈ G
    · apply continuous_iff_continuousAt.2
      intro x
      obtain ⟨n, hn⟩ := box_nhds x
      refine ((hYc n ω x (mem_of_mem_nhds hn)).continuousAt hn).congr ?_
      filter_upwards [hn] with y hy
      rw [show Z y ω = Y (j y) y ω from ite_eq_left hω]
      rcases le_total n (j y) with h | h
      · exact hagree hω h hy
      · exact (hagree hω h (hj y)).symm
    · simpa only [Z, ite_eq_right hω] using (continuous_const : Continuous fun _ : Fin k → ℝ => (0 : ℝ))

private noncomputable def standardFourth : ℝ :=
  ∫ x, x ^ 4 ∂gaussianReal 0 1

private theorem standardFourth_nonneg : 0 ≤ standardFourth :=
  integral_nonneg fun x => by positivity

private theorem gaussianFourth {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂P = ENNReal.ofReal (standardFourth * (v : ℝ) ^ 2) := by
  have h4 : MemLp X 4 P := hX.memLp (memLp_id_gaussianReal' 4 (by norm_num))
  have hi : Integrable (fun ω => X ω ^ 4) P := by
    have hnonneg (ω : Ω) : 0 ≤ X ω ^ 4 := by positivity
    simpa only [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (hnonneg _)] using
      h4.integrable_norm_pow (p := 4) (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
  let Q := gaussianReal 0 1
  let a := Real.sqrt (v : ℝ)
  have ha : a ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have hscale : HasLaw (fun x : ℝ => a * x) (gaussianReal 0 v) Q := by
    have hstd : HasLaw (id : ℝ → ℝ) Q Q := ⟨measurable_id.aemeasurable, Measure.map_id⟩
    have h := gaussianReal_const_mul hstd a
    rw [mul_zero, mul_one] at h
    have hv : NNReal.mk (a ^ 2) (sq_nonneg a) = v := NNReal.eq ha
    rwa [hv] at h
  have hx4 : (∫ ω, X ω ^ 4 ∂P) = ∫ x, x ^ 4 ∂gaussianReal 0 v :=
    hX.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
  have hs4 : (∫ x, (a * x) ^ 4 ∂Q) = ∫ x, x ^ 4 ∂gaussianReal 0 v :=
    hscale.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)
  rw [hx4, ← hs4]
  simp only [mul_pow, integral_const_mul, Q, standardFourth]
  rw [show a ^ 4 = (v : ℝ) ^ 2 by rw [← ha]; ring, mul_comm]

private theorem preBrownian_fourth {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    ∫⁻ ω, edist (B s ω) (B t ω) ^ (4 : ℝ) ∂P =
      ENNReal.ofReal (standardFourth * dist (s : ℝ) (t : ℝ) ^ 2) := by
  have h (ω : Ω) : edist (B s ω) (B t ω) ^ (4 : ℝ) =
      ENNReal.ofReal ((B s ω - B t ω) ^ 4) := by
    rw [edist_dist, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow dist_nonneg, Real.dist_eq, ← abs_pow,
      abs_of_nonneg (by positivity)]
  simp_rw [h]
  exact gaussianFourth (hB.hasLaw_sub s t)

private theorem dist_toNNReal_le (s t : ℝ) :
    dist (s.toNNReal : ℝ) (t.toNNReal : ℝ) ≤ dist s t := by
  simpa only [Real.dist_eq, Real.coe_toNNReal', max_comm 0] using
    abs_max_sub_max_le_abs s t 0

/-- A measurable Brownian process whose paths are continuous at every sample. -/
public theorem exists_continuousBrownian :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ IsBrownianReal B P ∧
        (∀ t, Measurable (B t)) ∧ ∀ ω, Continuous (fun t => B t ω) := by
  obtain ⟨P, hP, hlim⟩ := exists_polishProjectiveLimit _ BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  let B₀ (t : ℝ≥0) (ω : ℝ≥0 → ℝ) := ω t
  have hpre : IsPreBrownianReal B₀ P :=
    ⟨fun I => ⟨I.measurable_restrict.aemeasurable, hlim I⟩⟩
  let X (s : Fin 1 → ℝ) := B₀ (s 0).toNNReal
  have hXm (s : Fin 1 → ℝ) : Measurable (X s) := measurable_pi_apply _
  have hbound (n : ℕ) : ∃ M ≥ 0, ∀ s ∈ (box n : Set (Fin 1 → ℝ)), ∀ t ∈ box n,
      ∫⁻ ω, edist (X s ω) (X t ω) ^ (4 : ℝ) ∂P ≤
        ENNReal.ofReal (M * dist s t ^ ((1 : ℝ) + 1)) := by
    refine ⟨standardFourth, standardFourth_nonneg, fun s _ t _ => ?_⟩
    change ∫⁻ ω, edist (B₀ (s 0).toNNReal ω) (B₀ (t 0).toNNReal ω) ^ (4 : ℝ) ∂P ≤ _
    rw [preBrownian_fourth hpre, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    have hdist : dist (s 0) (t 0) ≤ dist s t := dist_le_pi_dist s t 0
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg ((dist_toNNReal_le _ _).trans hdist) 2) standardFourth_nonneg)
  obtain ⟨Y, hYm, hYae, hYc⟩ := exists_globalContinuousModification P X hXm
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1) (by
      simpa only [Nat.cast_one] using hbound)
  let B (t : ℝ≥0) := Y (fun _ => (t : ℝ))
  have hc (ω : ℝ≥0 → ℝ) : Continuous (fun t => B t ω) :=
    (hYc ω).comp (continuous_pi fun _ => NNReal.continuous_coe)
  have hae (t : ℝ≥0) : B₀ t =ᵐ[P] B t := by
    simpa only [B, X, Real.toNNReal_coe] using (hYae (fun _ => (t : ℝ))).symm
  exact ⟨P, B, hP, ⟨hpre.congr hae, ae_of_all _ hc⟩, fun _ => hYm _, hc⟩

end Phi44Eps.Proofs.Noise
