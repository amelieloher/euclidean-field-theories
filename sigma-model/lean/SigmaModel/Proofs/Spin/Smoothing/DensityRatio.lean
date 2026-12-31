module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationPath
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationMeasure
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Density variation for SpinActionSmoothing

Use the first rotation derivative bound along short arcs, one site at a time,
in the density-ratio argument at L3282.
-/

public section

namespace SigmaModel.SpinSmoothing

open Bg ZonalWeighted Set

private theorem graph_target {n : ℕ} (e v : Sph n) {δ : ℝ}
    (hδ : 0 < δ) (hd : dist e v ≤ δ) (hsmall : δ ≤ 1 / 2) :
    let y := δ⁻¹ • spinProj (e : Amb n) (v : Amb n)
    ‖y‖ ≤ 1 ∧ height e y = 0 ∧ graphPath e y δ = (v : Amb n) := by
  intro y
  have hdist := dist_sq_sph e v
  have hheight : 0 ≤ height e v := by
    have hsq : dist e v ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ dist_nonneg hd _
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hsmall)]
  have hp := norm_sq_proj e (v : Amb n)
  rw [norm_eq_of_mem_sphere, one_pow] at hp
  have hnorm : ‖spinProj (e : Amb n) (v : Amb n)‖ ≤ δ := by
    apply le_of_sq_le_sq _ hδ.le
    exact (show ‖spinProj (e : Amb n) (v : Amb n)‖ ^ 2 ≤ dist e v ^ 2 by
      nlinarith [sq_nonneg (1 - height e v)]).trans (pow_le_pow_left₀ dist_nonneg hd _)
  refine ⟨?_, ?_, ?_⟩
  · rw [show y = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
      ← div_eq_inv_mul, div_le_one hδ]
    exact hnorm
  · simp [y, height, spinProj, inner_sub_right, real_inner_smul_right]
  · rw [graphPath_eq_graph, show y = _ from rfl, smul_smul, mul_inv_cancel₀ hδ.ne',
      one_smul, graph_proj e v hheight]

private theorem graphSpeed_le_four {n : ℕ} {y : Amb n} (hy : ‖y‖ ≤ 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) : graphSpeed y s ≤ 4 := by
  have hss : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hs.1 hs.2 _
  have hyy : ‖y‖ ^ 2 ≤ 1 := by simpa using (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  have hprod := mul_le_mul hss hyy (sq_nonneg _) (by norm_num : 0 ≤ (1 / 2 : ℝ) ^ 2)
  have hsqrt : 1 / 2 ≤ Real.sqrt (1 - s ^ 2 * ‖y‖ ^ 2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  rw [graphSpeed, div_le_iff₀ (by linarith)]
  linarith

private theorem action_single_site {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (F : (ι → Amb n) → ℝ) (hF : Differentiable ℝ F) {B : ℝ} (_hB : 0 ≤ B)
    (hjet : ∀ q : Config ι n, ∀ x A, SpinSkew A → ‖A‖ ≤ 1 →
      |rotDeriv x A F (ambientConfig q)| ≤ B)
    (q : Config ι n) (x : ι) (v : Sph n) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ 1 / 2) (hd : dist (q x) v ≤ δ) :
    |F (ambientConfig (Function.update q x v)) - F (ambientConfig q)| ≤ 4 * B * δ := by
  let e := q x
  let y := δ⁻¹ • spinProj (e : Amb n) (v : Amb n)
  obtain ⟨hy, ho, ht⟩ := graph_target e v hδ hd hsmall
  change ‖y‖ ≤ 1 at hy
  change height e y = 0 at ho
  change graphPath e y δ = (v : Amb n) at ht
  let A := (1 / 2 : ℝ) • spinGenerator (e : Amb n) y
  let path (s : ℝ) := Function.update (ambientConfig q) x (graphPath e y s)
  have hp0 : path 0 = ambientConfig q := by
    simp only [path, graphPath_zero]
    exact Function.update_eq_self x (ambientConfig q)
  have hpδ : path δ = ambientConfig (Function.update q x v) := by
    funext j
    by_cases hj : j = x <;> simp [path, ht, ambientConfig, hj]
  have hder (s : ℝ) (hs : s ∈ Icc 0 δ) :
      HasDerivAt path (graphSpeed y s • siteGenerator x A (path s)) s := by
    have hs' : |s| < 1 := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j = x
    · subst j
      simpa [path, A, siteGenerator, ContinuousLinearMap.single_apply] using
        hasDerivAt_graphPath e hy ho hs'
    · simpa [path, siteGenerator, ContinuousLinearMap.single_apply, Pi.single_eq_of_ne, hj] using
        hasDerivAt_const s (ambientConfig q j)
  let d (s : ℝ) := graphSpeed y s * rotDeriv x A F (path s)
  have hd' (s : ℝ) (hs : s ∈ Icc 0 δ) : HasDerivAt (F ∘ path) (d s) s := by
    simpa only [d, rotDeriv, map_smul, smul_eq_mul] using
      (hF (path s)).hasFDerivAt.comp_hasDerivAt s (hder s hs)
  have hb (s : ℝ) (hs : s ∈ Icc 0 δ) : ‖d s‖ ≤ 4 * B := by
    have hs' : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    let q' := Function.update q x ⟨graphPath e y s, by simp [graphPath_norm e hy ho hs']⟩
    have hq' : path s = ambientConfig q' := by
      funext j
      by_cases hj : j = x <;> simp [path, q', ambientConfig, hj]
    have hspeed := graphSpeed_le_four hy ⟨hs.1, hs.2.trans hsmall⟩
    have hnon : 0 ≤ graphSpeed y s := by unfold graphSpeed; positivity
    change ‖graphSpeed y s * rotDeriv x A F (path s)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnon, hq']
    exact mul_le_mul hspeed
      (hjet q' x A (halfSpinGenerator_skew e y) (halfSpinGenerator_norm e hy))
      (abs_nonneg _) (by norm_num)
  simpa only [Function.comp_apply, hpδ, hp0, Real.norm_eq_abs, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s hs => (hd' s hs).hasDerivWithinAt)
      (fun s hs => hb s ⟨hs.1, hs.2.le⟩) δ (right_mem_Icc.mpr hδ.le)

theorem action_patch_variation {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (F : (ι → Amb n) → ℝ) (hF : Differentiable ℝ F) {B : ℝ} (hB : 0 ≤ B)
    (hjet : ∀ q : Config ι n, ∀ x A, SpinSkew A → ‖A‖ ≤ 1 →
      |rotDeriv x A F (ambientConfig q)| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : δ ≤ 1 / 2)
    (S : Finset ι) (q v : Config ι n)
    (heq : ∀ x ∉ S, q x = v x) (hd : ∀ x ∈ S, dist (q x) (v x) ≤ δ) :
    |F (ambientConfig v) - F (ambientConfig q)| ≤ 4 * B * δ * S.card := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    have h : q = v := funext fun x => heq x (Finset.notMem_empty x)
    simp [h]
  | insert x S hx ih =>
    let q' := Function.update q x (v x)
    have hb := action_single_site F hF hB hjet q x (v x) hδ hsmall
      (hd x (Finset.mem_insert_self x S))
    have heq' (j : ι) (hj : j ∉ S) : q' j = v j := by
      by_cases hjx : j = x
      · subst j
        simp [q']
      · simpa [q', hjx] using heq j (by simp [hj, hjx])
    have hd' (j : ι) (hj : j ∈ S) : dist (q' j) (v j) ≤ δ := by
      have hjx : j ≠ x := fun hh => hx (hh ▸ hj)
      simpa [q', hjx] using hd j (Finset.mem_insert_of_mem hj)
    have ha := ih q' heq' hd'
    calc
      _ ≤ |F (ambientConfig v) - F (ambientConfig q')| +
          |F (ambientConfig q') - F (ambientConfig q)| := abs_sub_le _ _ _
      _ ≤ 4 * B * δ * S.card + 4 * B * δ := add_le_add ha hb
      _ = _ := by rw [Finset.card_insert_of_notMem hx, Nat.cast_succ]; ring

end SigmaModel.SpinSmoothing
