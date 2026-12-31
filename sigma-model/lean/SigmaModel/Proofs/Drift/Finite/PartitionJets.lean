module

public import SigmaModel.Proofs.Drift.Finite.PartitionLaplace
public import SigmaModel.Defs.Spins
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Uniform chart derivatives for DriftPartitionCoeffBounds, L2188–L2199 and L2467–L2470 -/

public section

open Finset MeasureTheory Asymptotics Filter
open scoped Topology

namespace SigmaModel.DriftFinite

noncomputable section

@[expose] def clipped (x : ℝ) : ℝ := x * Real.smoothTransition (2 - 4 * x)

private theorem clipped_lt (x : ℝ) : clipped x < 1 := by
  by_cases h : 1 / 2 ≤ x
  · have hz : Real.smoothTransition (2 - 4 * x) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [clipped, hz]
  · unfold clipped
    rcases le_or_gt 0 x with hx | hx
    · exact (mul_le_of_le_one_right hx (Real.smoothTransition.le_one _)).trans_lt
        (lt_trans (lt_of_not_ge h) (by norm_num))
    · exact (mul_nonpos_of_nonpos_of_nonneg hx.le
        (Real.smoothTransition.nonneg _)).trans_lt zero_lt_one

private theorem clipped_smooth {k : ℕ∞} : ContDiff ℝ k clipped := by
  unfold clipped
  have h : ContDiff ℝ k (fun x : ℝ => 2 - 4 * x) := by fun_prop
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp h)

@[expose] def height (x : ℝ) : ℝ := Real.sqrt (1 - clipped x)

private theorem height_smooth {k : ℕ∞} : ContDiff ℝ k height := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (contDiff_const.sub clipped_smooth).contDiffAt.sqrt (sub_pos.mpr (clipped_lt x)).ne'

@[expose] def areaLog (x : ℝ) : ℝ := Real.log (1 - clipped x)

private theorem areaLog_smooth {k : ℕ∞} : ContDiff ℝ k areaLog := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (contDiff_const.sub clipped_smooth).contDiffAt.log (sub_pos.mpr (clipped_lt x)).ne'

@[expose] def scaledChord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (t : ℝ) : ℝ :=
  inner ℝ u v - ‖u‖ ^ 2 * height (t * ‖v‖ ^ 2) / (1 + height (t * ‖u‖ ^ 2)) -
    ‖v‖ ^ 2 / (1 + height (t * ‖v‖ ^ 2))

theorem scaledChord_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ∞} :
    ContDiff ℝ k (fun x : (E × E) × ℝ => scaledChord x.1.1 x.1.2 x.2) := by
  have hu : ContDiff ℝ k (fun x : (E × E) × ℝ => ‖x.1.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (by fun_prop)
  have hv : ContDiff ℝ k (fun x : (E × E) × ℝ => ‖x.1.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (by fun_prop)
  have hx : ContDiff ℝ k (fun x : (E × E) × ℝ => height (x.2 * ‖x.1.1‖ ^ 2)) :=
    height_smooth.comp (contDiff_snd.mul hu)
  have hy : ContDiff ℝ k (fun x : (E × E) × ℝ => height (x.2 * ‖x.1.2‖ ^ 2)) :=
    height_smooth.comp (contDiff_snd.mul hv)
  have hp (x : ℝ) : 1 + height x ≠ 0 := by unfold height; positivity
  exact ((contDiff_fst.fst.inner ℝ contDiff_fst.snd).sub
    ((hu.mul hy).div (contDiff_const.add hx) fun _ => hp _)).sub
    (hv.div (contDiff_const.add hy) fun _ => hp _)

theorem scaledChord_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (r t : ℝ) :
    scaledChord (r • u) (r • v) t = r ^ 2 * scaledChord u v (r ^ 2 * t) := by
  have hn (x : E) : ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold scaledChord
  simp only [real_inner_smul_left, real_inner_smul_right, hn]
  rw [show t * (r ^ 2 * ‖u‖ ^ 2) = r ^ 2 * t * ‖u‖ ^ 2 by ring,
    show t * (r ^ 2 * ‖v‖ ^ 2) = r ^ 2 * t * ‖v‖ ^ 2 by ring]
  ring

theorem scaled_template_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E × ℝ → ℝ) (j m : ℕ) (hf : ContDiff ℝ j f)
    (hscale : ∀ p (r : ℝ), 0 < r → ∀ t, f (r • p, t) = r ^ m * f (p, r ^ 2 * t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p,
      |iteratedDeriv j (fun t => f (p, t)) 0| ≤ C * (1 + ‖p‖) ^ (m + 2 * j) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (continuous_parameter_jet f j hf).continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun p => ?_⟩
  let R := 1 + ‖p‖
  have hR : 0 < R := by dsimp [R]; positivity
  let u := R⁻¹ • p
  have hu : u ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), ← div_eq_inv_mul,
      div_le_one hR]
    dsimp [R]
    linarith
  have hs : (fun t => f (p, t)) = fun t => R ^ m * f (u, R ^ 2 * t) := by
    funext t
    rw [← hscale u R hR t]
    simp [u, smul_smul, mul_inv_cancel₀ hR.ne']
  have h₀ : ContDiff ℝ j (fun t => f (u, t)) := hf.comp (by fun_prop)
  have hDer := iteratedDeriv_comp_const_mul h₀ (R ^ 2)
  have hComp : ContDiff ℝ j (fun t => f (u, R ^ 2 * t)) := h₀.comp (by fun_prop)
  rw [hs, iteratedDeriv_const_mul _ hComp.contDiffAt, congrFun hDer 0, mul_zero,
    abs_mul, abs_mul]
  rw [abs_of_pos (pow_pos hR m), abs_of_pos (pow_pos (pow_pos hR 2) j),
    ← mul_assoc, ← pow_mul, ← pow_add, mul_comm (max 0 B)]
  have hb := (hB u hu).trans (le_max_right 0 B)
  rw [Real.norm_eq_abs] at hb
  exact mul_le_mul_of_nonneg_left hb (by positivity)

@[expose] def scaledTangent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o u v : E) (t : ℝ) : ℝ :=
  scaledChord u v t - scaledChord o u t - scaledChord o v t -
    t * (scaledChord o u t * scaledChord o v t)

theorem scaledTangent_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ∞} :
    ContDiff ℝ k (fun x : (E × E × E) × ℝ => scaledTangent x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have huv : ContDiff ℝ k (fun x : (E × E × E) × ℝ => scaledChord x.1.2.1 x.1.2.2 x.2) :=
    (scaledChord_smooth (k := k)).comp
      (show ContDiff ℝ k (fun x : (E × E × E) × ℝ => ((x.1.2.1, x.1.2.2), x.2)) by fun_prop)
  have hou : ContDiff ℝ k (fun x : (E × E × E) × ℝ => scaledChord x.1.1 x.1.2.1 x.2) :=
    (scaledChord_smooth (k := k)).comp
      (show ContDiff ℝ k (fun x : (E × E × E) × ℝ => ((x.1.1, x.1.2.1), x.2)) by fun_prop)
  have hov : ContDiff ℝ k (fun x : (E × E × E) × ℝ => scaledChord x.1.1 x.1.2.2 x.2) :=
    (scaledChord_smooth (k := k)).comp
      (show ContDiff ℝ k (fun x : (E × E × E) × ℝ => ((x.1.1, x.1.2.2), x.2)) by fun_prop)
  exact ((huv.sub hou).sub hov).sub (contDiff_snd.mul (hou.mul hov))

private theorem scaledTangent_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o u v : E) (r t : ℝ) :
    scaledTangent (r • o) (r • u) (r • v) t = r ^ 2 * scaledTangent o u v (r ^ 2 * t) := by
  unfold scaledTangent
  simp only [scaledChord_smul]
  ring

@[expose] def tangentProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℕ} (p : E × (Fin h → E × E)) (t : ℝ) : ℝ :=
  ∏ i, scaledTangent p.1 (p.2 i).1 (p.2 i).2 t

private theorem tangentProduct_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (fun x : (E × (Fin h → E × E)) × ℝ => tangentProduct x.1 x.2) := by
  unfold tangentProduct
  refine contDiff_prod (fun i _ => ?_)
  exact (scaledTangent_smooth (k := k)).comp
    (show ContDiff ℝ k (fun x : (E × (Fin h → E × E)) × ℝ =>
      ((x.1.1, (x.1.2 i).1, (x.1.2 i).2), x.2)) by fun_prop)

private theorem tangentProduct_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℕ} (p : E × (Fin h → E × E)) (r t : ℝ) :
    tangentProduct (r • p) t = r ^ (2 * h) * tangentProduct p (r ^ 2 * t) := by
  unfold tangentProduct
  simp [scaledTangent_smul, Finset.prod_mul_distrib, pow_mul]

theorem areaLog_template_smooth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ∞} :
    ContDiff ℝ k (fun x : E × ℝ => areaLog (x.2 * ‖x.1‖ ^ 2)) :=
  areaLog_smooth.comp (contDiff_snd.mul ((contDiff_norm_sq ℝ).comp contDiff_fst))

@[expose] def poweredTangentProduct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℕ} (j : ℕ) (p : (E × (Fin h → E × E)) × ℝ) (t : ℝ) : ℝ :=
  (p.2 ^ 2 * t) ^ j * tangentProduct p.1 t

theorem poweredTangentProduct_smooth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h j : ℕ) {k : ℕ∞} :
    ContDiff ℝ k (fun x : ((E × (Fin h → E × E)) × ℝ) × ℝ =>
      poweredTangentProduct j x.1 x.2) := by
  unfold poweredTangentProduct
  let P := E × (Fin h → E × E)
  let f : (P × ℝ) × ℝ → ℝ := fun x => (x.1.2 ^ 2 * x.2) ^ j
  let g : (P × ℝ) × ℝ → P × ℝ := fun x => (x.1.1, x.2)
  have hf : ContDiff ℝ k f := by
    unfold f
    fun_prop
  have hg : ContDiff ℝ k g := by
    unfold g
    fun_prop
  change ContDiff ℝ k (fun x => f x * ((fun y : P × ℝ => tangentProduct y.1 y.2) ∘ g) x)
  exact hf.mul ((tangentProduct_smooth h (k := k)).comp hg)

private theorem poweredTangentProduct_smul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℕ} (j : ℕ) (p : (E × (Fin h → E × E)) × ℝ) (r t : ℝ) :
    poweredTangentProduct j (r • p) t = r ^ (2 * h) * poweredTangentProduct j p (r ^ 2 * t) := by
  unfold poweredTangentProduct
  change ((r * p.2) ^ 2 * t) ^ j * tangentProduct (r • p.1) t = _
  rw [tangentProduct_smul, show (r * p.2) ^ 2 * t = p.2 ^ 2 * (r ^ 2 * t) by ring]
  ac_rfl

theorem tangent_product_jet_uniform (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h j k : ℕ), h ≤ 3 → j ≤ 2 → k ≤ 2 →
      ∀ p : (E × (Fin h → E × E)) × ℝ,
        |iteratedDeriv k (poweredTangentProduct j p) 0| ≤ C * (1 + ‖p‖) ^ 10 := by
  classical
  have hbound (i : Fin 4 × Fin 3 × Fin 3) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : (E × (Fin i.1.val → E × E)) × ℝ,
        |iteratedDeriv i.2.2.val (poweredTangentProduct i.2.1.val p) 0| ≤
          C * (1 + ‖p‖) ^ (2 * i.1.val + 2 * i.2.2.val) :=
    scaled_template_bound _ _ _ (poweredTangentProduct_smooth _ _) (fun p r _ t =>
      poweredTangentProduct_smul _ p r t)
  choose B hB₀ hB using hbound
  refine ⟨∑ i, B i, sum_nonneg fun i _ => hB₀ i, fun h j k hh hj hk p => ?_⟩
  let i : Fin 4 × Fin 3 × Fin 3 := (⟨h, by omega⟩, ⟨j, by omega⟩, ⟨k, by omega⟩)
  have hBi : B i ≤ ∑ i, B i := single_le_sum (fun i _ => hB₀ i) (mem_univ i)
  have he : 2 * h + 2 * k ≤ 10 := by omega
  have hn : 1 ≤ 1 + ‖p‖ := le_add_of_nonneg_right (norm_nonneg _)
  exact (hB i p).trans (mul_le_mul hBi (pow_le_pow_right₀ hn he)
    (by positivity) (sum_nonneg fun i _ => hB₀ i))


theorem small_parameter_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E × ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ), j ≤ 2 → ∀ p, ‖p‖ ≤ 1 →
      |iteratedDeriv j (fun t => f (p, t)) 0| ≤ C := by
  classical
  have h (j : Fin 3) := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (continuous_parameter_jet f j.val (hf.of_le (by exact_mod_cast
      (show j.val ≤ 2 by omega)))).continuousOn
  choose B hB using h
  refine ⟨∑ j, max 0 (B j), sum_nonneg fun _ _ => le_max_left _ _, ?_⟩
  intro j hj p hp
  let i : Fin 3 := ⟨j, by omega⟩
  have hb := hB i p (by simpa [Metric.mem_closedBall] using hp)
  rw [Real.norm_eq_abs] at hb
  exact hb.trans ((le_max_right _ _).trans
    (single_le_sum (fun j _ => le_max_left 0 (B j)) (mem_univ i)))

theorem abs_iteratedDeriv_sum_le {I : Type*} (S : Finset I) (f : I → ℝ → ℝ)
    (k : ℕ) (hf : ∀ i ∈ S, ContDiff ℝ k (f i)) (B : I → ℝ)
    (hB : ∀ i ∈ S, |iteratedDeriv k (f i) 0| ≤ B i) :
    |iteratedDeriv k (fun t => ∑ i ∈ S, f i t) 0| ≤ ∑ i ∈ S, B i := by
  have he : (fun t => ∑ i ∈ S, f i t) = ∑ i ∈ S, f i := by
    funext t
    simp only [Finset.sum_apply]
  rw [he, iteratedDeriv_sum (fun i hi => (hf i hi).contDiffAt)]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum hB)

theorem abs_iteratedDeriv_const_mul_le (k : ℕ) (a : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ k f) {B : ℝ} (hB : |iteratedDeriv k f 0| ≤ B) :
    |iteratedDeriv k (fun t => a * f t) 0| ≤ |a| * B := by
  rw [iteratedDeriv_const_mul _ hf.contDiffAt, abs_mul]
  exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)

theorem chord_jets (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ), k ≤ 2 → ∀ u v : Amb n, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      |iteratedDeriv k (scaledChord u v) 0| ≤ C := by
  obtain ⟨C, hC, hb⟩ := small_parameter_jets
    (fun p : (Amb n × Amb n) × ℝ => scaledChord p.1.1 p.1.2 p.2)
    (scaledChord_smooth (k := 2))
  exact ⟨C, hC, fun k hk u v hu hv => hb k hk (u,v) (max_le hu hv)⟩

theorem area_jets (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (k : ℕ), k ≤ 2 → ∀ u : Amb n, ‖u‖ ≤ 1 →
      |iteratedDeriv k (fun t => areaLog (t * ‖u‖ ^ 2)) 0| ≤ C := by
  exact small_parameter_jets (fun p : Amb n × ℝ => areaLog (p.2 * ‖p.1‖ ^ 2))
    (areaLog_template_smooth (k := 2))

theorem tangent_product_jets (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (h j k : ℕ), h ≤ 3 → j ≤ 2 → k ≤ 2 →
      ∀ (v : Amb n) (u : Fin h → Amb n × Amb n), ‖v‖ ≤ 1 →
        (∀ i, ‖(u i).1‖ ≤ 1 ∧ ‖(u i).2‖ ≤ 1) →
      |iteratedDeriv k (fun t => t ^ j * tangentProduct (v,u) t) 0| ≤ C := by
  obtain ⟨C, hC, hb⟩ := tangent_product_jet_uniform (Amb n)
  refine ⟨C * 2 ^ 10, by positivity, ?_⟩
  intro h j k hh hj hk v u hv hu
  have hp : ‖((v,u), (1 : ℝ))‖ ≤ 1 := by
    apply max_le _ (by simp)
    exact max_le hv ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (fun i => max_le (hu i).1 (hu i).2))
  have hjt := hb h j k hh hj hk ((v,u), 1)
  have he : poweredTangentProduct j ((v,u), 1) =
      (fun t => t ^ j * tangentProduct (v,u) t) := by
    funext t
    simp [poweredTangentProduct]
  rw [he] at hjt
  exact hjt.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)

theorem tangentProduct_path_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℕ} (j : ℕ) (p : E × (Fin h → E × E)) {k : ℕ∞} :
    ContDiff ℝ k (fun t => t ^ j * tangentProduct p t) := by
  have h₀ : ContDiff ℝ k (fun t => poweredTangentProduct j (p,1) t) :=
    (poweredTangentProduct_smooth h j).comp ((contDiff_const (c := (p, (1 : ℝ)))).prodMk
      contDiff_id)
  simpa only [poweredTangentProduct, one_pow, one_mul] using h₀

theorem chord_path_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {k : ℕ∞} : ContDiff ℝ k (scaledChord u v) :=
  (scaledChord_smooth (k := k)).comp ((contDiff_const (c := (u, v))).prodMk contDiff_id)

theorem area_path_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) {k : ℕ∞} : ContDiff ℝ k (fun t => areaLog (t * ‖u‖ ^ 2)) :=
  (areaLog_template_smooth (k := k)).comp ((contDiff_const (c := u)).prodMk contDiff_id)

end
end SigmaModel.DriftFinite
