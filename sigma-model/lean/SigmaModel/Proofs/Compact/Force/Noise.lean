module

public import SigmaModel.Proofs.Compact.Force.Quadratic
public import SigmaModel.Proofs.Compact.Force.Remainder
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The normalized-mean correction (P2:L1035–1047)

The noise term differs from its ambient quadratic by a smooth scalar function of
two squared defects. That scalar function has zero first derivative at the origin.
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

namespace SigmaModel.CompactForce

open Compact

noncomputable section

theorem smooth_gradient_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {f : E → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x ∈ Metric.closedBall 0 r, ContDiffAt ℝ 2 f x)
    (hzero : fderiv ℝ f 0 = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Metric.closedBall 0 r,
      ‖fderiv ℝ f x‖ ≤ M * ‖x‖ ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := by
  have hc : ContinuousOn (fun x => ‖fderiv ℝ (fderiv ℝ f) x‖) (Metric.closedBall 0 r) := by
    intro x hx
    exact (((hf x hx).fderiv_right (m := 1) (by decide)).fderiv_right (m := 0)
      (by decide)).continuousAt.norm.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) r).bddAbove_image hc
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hbound (x : E) (hx : x ∈ Metric.closedBall 0 r) :
      ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ max 1 M :=
    (hM (Set.mem_image_of_mem _ hx)).trans (le_max_right _ _)
  intro x hx
  refine ⟨?_, hbound x hx⟩
  have he := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => ((hf y hy).fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    hbound (Metric.mem_closedBall_self hr) hx
  simpa [hzero] using he

theorem second_apply_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (z v w : E) :
    |iteratedFDeriv ℝ 2 f z ![v,w]| ≤ ‖fderiv ℝ (fderiv ℝ f) z‖ * ‖v‖ * ‖w‖ := by
  rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Real.norm_eq_abs]
  exact ((fderiv ℝ (fderiv ℝ f) z v).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) z).le_opNorm v) (norm_nonneg _))

@[expose] def noiseCorrection (u : ℝ × ℝ) : ℝ :=
  u.1 * u.2 / (Real.sqrt (1 - u.1) * (1 + Real.sqrt (1 - u.1))) -
  u.1 ^ 2 / (2 * Real.sqrt (1 - u.1) * (1 + Real.sqrt (1 - u.1)) ^ 2)

theorem noiseCorrection_smooth (u : ℝ × ℝ) (hu : u.1 < 1) :
    ContDiffAt ℝ 2 noiseCorrection u := by
  unfold noiseCorrection
  have hp : ContDiffAt ℝ 2 (fun u : ℝ × ℝ => Real.sqrt (1 - u.1)) u :=
    (contDiffAt_const.sub contDiffAt_fst).sqrt (by linarith)
  have hs := Real.sqrt_pos.mpr (by linarith : 0 < 1 - u.1)
  have ha : ContDiffAt ℝ 2 (fun u : ℝ × ℝ => 1 + Real.sqrt (1 - u.1)) u :=
    contDiffAt_const.add hp
  exact ((contDiffAt_fst.mul contDiffAt_snd).div (hp.mul ha) (by positivity)).sub
    ((contDiffAt_fst.pow 2).div ((contDiffAt_const.mul hp).mul (ha.pow 2)) (by positivity))

theorem noiseCorrection_zero : fderiv ℝ noiseCorrection 0 = 0 := by
  let s := fun u : ℝ × ℝ => Real.sqrt (1 - u.1)
  let f := fun u : ℝ × ℝ => (s u * (1 + s u))⁻¹
  let h := fun u : ℝ × ℝ => (2 * s u * (1 + s u) ^ 2)⁻¹
  have hs : ContDiffAt ℝ 2 s 0 := (contDiffAt_const.sub contDiffAt_fst).sqrt (by norm_num)
  have hf : DifferentiableAt ℝ f 0 := by
    apply ContDiffAt.differentiableAt (n := 2) _ (by decide)
    exact (hs.mul (contDiffAt_const.add hs)).inv (by norm_num [s])
  have hh : DifferentiableAt ℝ h 0 := by
    apply ContDiffAt.differentiableAt (n := 2) _ (by decide)
    exact ((contDiffAt_const.mul hs).mul ((contDiffAt_const.add hs).pow 2)).inv
      (by norm_num [s])
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))
  have h1 := (hfst.mul hsnd).mul hf.hasFDerivAt
  have h2 := (hfst.pow 2).mul hh.hasFDerivAt
  have he : noiseCorrection = _ := show noiseCorrection =
      (Prod.fst * Prod.snd : ℝ × ℝ → ℝ) * f - (fun u : ℝ × ℝ => u.1 ^ 2) * h by
    funext u
    simp [noiseCorrection, s, f, h, div_eq_mul_inv]
  rw [he, (h1.sub h2).fderiv]
  simp

theorem noiseCorrection_identity {n : ℕ} (m : Amb n) (V : Sph n) (hm : m ≠ 0) :
    ‖(V : Amb n) - hat m‖ ^ 2 / 2 = ‖m - (V : Amb n)‖ ^ 2 / 2 +
      noiseCorrection (1 - ‖m‖ ^ 2, ‖m - (V : Amb n)‖ ^ 2 / 2) := by
  have h : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hV : ‖(V : Amb n)‖ = 1 := by simp
  have hh : ‖hat m‖ = 1 := by
    rw [hat, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']
  rw [norm_sub_sq_real, norm_sub_sq_real, hV, hh]
  unfold noiseCorrection
  simp only [sub_sub_cancel, Real.sqrt_sq (norm_nonneg m), hat, real_inner_smul_right]
  rw [real_inner_comm m (V : Amb n)]
  field_simp [h.ne', show 1 + ‖m‖ ≠ 0 by positivity]
  ring

section Defects

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

@[expose] def meanDefects (a : F) (m : E → F) (z : E) : ℝ × ℝ :=
  (1 - ‖m z‖ ^ 2, ‖m z - a‖ ^ 2 / 2)

theorem meanDefects_smooth (a : F) (m : E → F) (z : E) (hm : ContDiffAt ℝ 2 m z) :
    ContDiffAt ℝ 2 (meanDefects a m) z :=
  (contDiffAt_const.sub (hm.norm_sq ℝ)).prodMk
    (((hm.sub contDiffAt_const).norm_sq ℝ).div_const 2)

theorem norm_sq_first {m : E → F} {z : E} (hm : DifferentiableAt ℝ m z) (v : E) :
    fderiv ℝ (fun z => ‖m z‖ ^ 2) z v = 2 * inner ℝ (m z) (fderiv ℝ m z v) := by
  rw [hm.hasFDerivAt.norm_sq.fderiv]
  simp

theorem norm_sq_second {m : E → F} {z : E} (hm : ContDiffAt ℝ 2 m z) (v w : E) :
    iteratedFDeriv ℝ 2 (fun z => ‖m z‖ ^ 2) z ![v,w] =
      2 * (inner ℝ (fderiv ℝ m z v) (fderiv ℝ m z w) +
        inner ℝ (m z) (iteratedFDeriv ℝ 2 m z ![v,w])) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [second_inner_apply hm hm, real_inner_comm (fderiv ℝ m z w),
    real_inner_comm (iteratedFDeriv ℝ 2 m z ![v,w])]
  ring

theorem meanDefects_first (a : F) {m : E → F} {z : E} (hm : ContDiffAt ℝ 2 m z)
    (v : E) :
    fderiv ℝ (meanDefects a m) z v =
      (-2 * inner ℝ (m z) (fderiv ℝ m z v),
        inner ℝ (m z - a) (fderiv ℝ m z v)) := by
  have hd := hm.differentiableAt (by decide)
  have h₁ := (hasFDerivAt_const (1 : ℝ) z).sub hd.hasFDerivAt.norm_sq
  have h₂ := ((hd.hasFDerivAt.sub (hasFDerivAt_const a z)).norm_sq).const_smul (1 / 2 : ℝ)
  have h := (h₁.prodMk h₂).fderiv
  have he : meanDefects a m =
      fun z => ((fun _ : E => 1) z - ‖m z‖ ^ 2,
        (1 / 2 : ℝ) • ‖m z - a‖ ^ 2) := by
    funext z
    simp [meanDefects, div_eq_mul_inv, mul_comm]
  rw [he]
  have h' : fderiv ℝ (fun z : E => ((fun _ : E => 1) z - ‖m z‖ ^ 2,
        (1 / 2 : ℝ) • ‖m z - a‖ ^ 2)) z = _ := h
  rw [h']
  simp [inner_sub_left]

theorem meanDefects_second (a : F) {m : E → F} {z : E} (hm : ContDiffAt ℝ 2 m z)
    (v w : E) :
    iteratedFDeriv ℝ 2 (meanDefects a m) z ![v,w] =
      (-2 * (inner ℝ (fderiv ℝ m z v) (fderiv ℝ m z w) +
          inner ℝ (m z) (iteratedFDeriv ℝ 2 m z ![v,w])),
        inner ℝ (fderiv ℝ m z v) (fderiv ℝ m z w) +
          inner ℝ (m z - a) (iteratedFDeriv ℝ 2 m z ![v,w])) := by
  rw [second_apply_eq (meanDefects_smooth a m z hm)]
  have he : (fun t => fderiv ℝ (meanDefects a m) t w) =ᶠ[𝓝 z] (fun t =>
      (-2 * inner ℝ (m t) (fderiv ℝ m t w),
        inner ℝ (m t - a) (fderiv ℝ m t w))) := by
    filter_upwards [hm.eventually (by decide)] with t ht
    exact meanDefects_first a ht w
  rw [he.fderiv_eq]
  have hd := hm.differentiableAt (by decide)
  have hd' := (hm.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hw := hd'.clm_apply (differentiableAt_const w)
  have h₁ := (hd.hasFDerivAt.inner ℝ hw.hasFDerivAt).const_smul (-2 : ℝ)
  have h₂ := (hd.hasFDerivAt.sub (hasFDerivAt_const a z)).inner ℝ hw.hasFDerivAt
  have h := (h₁.prodMk h₂).fderiv
  have h' : fderiv ℝ (fun t =>
      (-2 * inner ℝ (m t) (fderiv ℝ m t w),
        inner ℝ (m t - a) (fderiv ℝ m t w))) z = _ := h
  rw [h']
  simp only [prod_apply, smul_apply, smul_eq_mul, comp_apply, fderivInnerCLM_apply,
    sub_zero, Pi.sub_apply]
  rw [← second_apply_eq hm]
  congr 1 <;> ring

end Defects

section Mean

variable {g : Grid} {n : ℕ} {T : Config g.X n} {φ : ℝ → ℝ}

def meanMap (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) :
    (g.X → Amb n) →L[ℝ] Amb n :=
  ∑ x, g.Q φ Y x • proj x

@[expose] def graphMean (T : Config g.X n) (φ : ℝ → ℝ) (Y : g.Y) : TangentCoords T → Amb n :=
  meanMap g φ Y ∘ movingChart

theorem meanMap_apply (Y : g.Y) (q : g.X → Amb n) :
    meanMap g φ Y q = ∑ x, g.Q φ Y x • q x := by simp [meanMap]

theorem graphMean_smooth (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1) (Y : g.Y) :
    ContDiffAt ℝ 2 (graphMean T φ Y) z :=
  (meanMap g φ Y).contDiff.contDiffAt.comp z (graph_smooth hz)

theorem graphMean_velocity (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1) (Y : g.Y)
    (x : g.X) (v : Bg.SpinTangent (T x)) :
    fderiv ℝ (graphMean T φ Y) z (Pi.single x v) =
      g.Q φ Y x • ((v : Amb n) -
        (inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)) • (T x : Amb n)) := by
  unfold graphMean
  rw [fderiv_comp z (meanMap g φ Y).differentiableAt
    ((graph_smooth hz).differentiableAt (by decide)), comp_apply,
    ContinuousLinearMap.fderiv, graph_single_velocity z hz, meanMap_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem graphMean_acceleration (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ 1 / 2) (Y : g.Y)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∃ a : ℝ, |a| ≤ 4 ∧
      iteratedFDeriv ℝ 2 (graphMean T φ Y) z ![Pi.single x v, Pi.single y w] =
        if x = y then g.Q φ Y x • (a • (T x : Amb n)) else 0 := by
  obtain ⟨a, ha, hacc⟩ := graph_single_acceleration z hz x y v w hv hw
  refine ⟨a, ha, ?_⟩
  unfold graphMean
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ (graph_smooth
    (fun x => (hz x).trans_lt (by norm_num))) (by decide)]
  change meanMap g φ Y (iteratedFDeriv ℝ 2 movingChart z ![Pi.single x v, Pi.single y w]) = _
  rw [hacc]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, ite_eq_left rfl, meanMap_apply, Finset.sum_eq_single x]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

end Mean
end
end SigmaModel.CompactForce
