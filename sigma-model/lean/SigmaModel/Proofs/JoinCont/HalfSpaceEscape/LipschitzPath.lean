module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Connected.Clopen

/-! # Lipschitz paths in open connected sets
A general fact used for `JoinContHalfSpaceEscape` (C3, P2:L4094–4127): two points of an
open preconnected subset of a real normed space are joined inside it by a path on `[0,1]` with
a finite Lipschitz constant. The path is polygonal; only its Lipschitz property is recorded.
-/

public section

open Set Metric Filter Topology

namespace SigmaModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A segment contained in `S` is a Lipschitz path in `S`. -/
private theorem lipschitzPath_of_segment {S : Set E} {a b : E} (h : segment ℝ a b ⊆ S) :
    ∃ (p : ℝ → E) (L : ℝ), 0 ≤ L ∧ p 0 = a ∧ p 1 = b ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ S) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (p s) (p t) ≤ L * |s - t| := by
  refine ⟨AffineMap.lineMap a b, dist a b, dist_nonneg, AffineMap.lineMap_apply_zero a b,
    AffineMap.lineMap_apply_one a b, fun t ht => h ?_, fun s _ t _ => ?_⟩
  · rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  · rw [dist_lineMap_lineMap, Real.dist_eq, mul_comm]

omit [NormedSpace ℝ E] in
/-- Concatenation of two Lipschitz paths in `S`, each run at double speed. -/
private theorem lipschitzPath_trans {S : Set E} {a b c : E}
    (h₁ : ∃ (p : ℝ → E) (L : ℝ), 0 ≤ L ∧ p 0 = a ∧ p 1 = b ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ S) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (p s) (p t) ≤ L * |s - t|)
    (h₂ : ∃ (p : ℝ → E) (L : ℝ), 0 ≤ L ∧ p 0 = b ∧ p 1 = c ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ S) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (p s) (p t) ≤ L * |s - t|) :
    ∃ (p : ℝ → E) (L : ℝ), 0 ≤ L ∧ p 0 = a ∧ p 1 = c ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ S) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (p s) (p t) ≤ L * |s - t| := by
  obtain ⟨p, L, hL, hp0, hp1, hpS, hp⟩ := h₁
  obtain ⟨q, M, hM, hq0, hq1, hqS, hq⟩ := h₂
  set r : ℝ → E := fun t => if t ≤ 1 / 2 then p (2 * t) else q (2 * t - 1) with hr
  have hrl : ∀ t : ℝ, t ≤ 1 / 2 → r t = p (2 * t) := fun t ht => ite_eq_left ht
  have hrr : ∀ t : ℝ, ¬ t ≤ 1 / 2 → r t = q (2 * t - 1) := fun t ht => ite_eq_right ht
  have hmem1 : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 := fun t ht h =>
    ⟨by linarith [ht.1], by linarith⟩
  have hmem2 : ∀ t ∈ Icc (0 : ℝ) 1, ¬ t ≤ 1 / 2 → 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun t ht h =>
    ⟨by linarith [not_le.1 h], by linarith [ht.2]⟩
  have hK : 0 ≤ 2 * max L M := by positivity
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      dist (r s) (r t) ≤ 2 * max L M * (t - s) := by
    intro s hs t ht hst
    have hLm : L ≤ max L M := le_max_left _ _
    have hMm : M ≤ max L M := le_max_right _ _
    by_cases ht2 : t ≤ 1 / 2
    · have hs2 : s ≤ 1 / 2 := hst.trans ht2
      rw [hrl s hs2, hrl t ht2]
      refine (hp _ (hmem1 s hs hs2) _ (hmem1 t ht ht2)).trans ?_
      rw [abs_of_nonpos (by linarith)]
      nlinarith
    · by_cases hs2 : s ≤ 1 / 2
      · rw [hrl s hs2, hrr t ht2]
        have h1 := hp _ (hmem1 s hs hs2) 1 (right_mem_Icc.2 zero_le_one)
        have h2 := hq 0 (left_mem_Icc.2 zero_le_one) _ (hmem2 t ht ht2)
        rw [hp1, abs_of_nonpos (by linarith)] at h1
        rw [hq0, zero_sub, abs_neg, abs_of_nonneg (by linarith [not_le.1 ht2])] at h2
        refine (dist_triangle _ b _).trans ?_
        have h3 : L * -(2 * s - 1) ≤ max L M * (1 - 2 * s) := by
          rw [neg_sub]
          exact mul_le_mul_of_nonneg_right hLm (by linarith)
        have h4 : M * (2 * t - 1) ≤ max L M * (2 * t - 1) :=
          mul_le_mul_of_nonneg_right hMm (by linarith [not_le.1 ht2])
        linarith
      · rw [hrr s hs2, hrr t ht2]
        refine (hq _ (hmem2 s hs hs2) _ (hmem2 t ht ht2)).trans ?_
        rw [abs_of_nonpos (by linarith)]
        nlinarith
  refine ⟨r, 2 * max L M, hK, ?_, ?_, fun t ht => ?_, fun s hs t ht => ?_⟩
  · rw [hrl 0 (by norm_num), mul_zero, hp0]
  · rw [hrr 1 (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, hq1]
  · by_cases h : t ≤ 1 / 2
    · rw [hrl t h]
      exact hpS _ (hmem1 t ht h)
    · rw [hrr t h]
      exact hqS _ (hmem2 t ht h)
  · rcases le_total s t with hst | hst
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      exact key s hs t ht hst
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      exact key t ht s hs hst

/-- Two points of an open preconnected set in a real normed space are joined inside the set by
a Lipschitz path parametrized by `[0,1]`. -/
theorem exists_lipschitz_path_of_isOpen_isPreconnected {S : Set E} (hS : IsOpen S)
    (hc : IsPreconnected S) {a b : E} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ (p : ℝ → E) (L : ℝ), 0 ≤ L ∧ p 0 = a ∧ p 1 = b ∧ (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ S) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (p s) (p t) ≤ L * |s - t| := by
  refine hc.induction₂' (fun a b => ∃ (p : ℝ → E) (L : ℝ), 0 ≤ L ∧ p 0 = a ∧ p 1 = b ∧
    (∀ t ∈ Icc (0 : ℝ) 1, p t ∈ S) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (p s) (p t) ≤ L * |s - t|)
    (fun x hx => ?_) (fun x y z _ _ _ h₁ h₂ => lipschitzPath_trans h₁ h₂) ha hb
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
  have hseg : segment ℝ x y ⊆ S :=
    ((convex_ball x r).segment_subset (mem_ball_self hr) hy).trans hball
  exact ⟨lipschitzPath_of_segment hseg,
    lipschitzPath_of_segment (segment_symm ℝ x y ▸ hseg)⟩

end SigmaModel
