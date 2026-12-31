module

public import Phi44.Statements.Foundations.Fnd.Inequalities
import Phi44.Proofs.Foundations.Fnd.SobHardy.Torus
import Phi44.Proofs.Foundations.Fnd.SobHardy.TorusHardy
import Mathlib.Analysis.SpecificLimits.Basic

/-! The infinite-lattice inequality of paper line 696 by reduction modulo growing periods. -/

open Finset Filter
open scoped Topology

namespace Phi44.Proofs

private def project (N : ℕ) (x : Site) : TorusSite N := fun k => (x k : ZMod N)

private theorem project_add_unit (N : ℕ) (x : Site) (k : Fin 4) :
    project N (x + unitVec k) = project N x + unitSite k := by
  ext j
  simp only [project, Pi.add_apply, Int.cast_add, unitVec, unitSite, Pi.single_apply]
  split <;> simp

private theorem minAbs_sub_of_bound {N R : ℕ} [NeZero N] (hN : 4 * R < N)
    {x y : Site} (hx : ∀ k, (x k).natAbs ≤ R) (hy : ∀ k, (y k).natAbs ≤ R) (k : Fin 4) :
    ZMod.valMinAbs (project N x k - project N y k) = x k - y k := by
  apply (ZMod.valMinAbs_spec _ _).2
  refine ⟨by simp only [project, Int.cast_sub], ?_⟩
  have hx' := hx k
  have hy' := hy k
  change -(N : ℤ) < (x k - y k) * 2 ∧ (x k - y k) * 2 ≤ N
  omega

private theorem project_distance {N R : ℕ} [NeZero N] (hN : 4 * R < N)
    {x y : Site} (hx : ∀ k, (x k).natAbs ≤ R) (hy : ∀ k, (y k).natAbs ≤ R) :
    torusDist (project N x) (project N y) = siteNorm (x - y) := by
  unfold torusDist siteNorm
  congr 1
  apply sum_congr rfl
  intro k _
  change (cdist (project N x k) (project N y k) : ℝ)^2 = ((x k - y k : ℤ) : ℝ)^2
  rw [cdist_eq_natAbs, minAbs_sub_of_bound hN hx hy, Nat.cast_natAbs, Int.cast_abs, sq_abs]

private theorem sum_image_support {N : ℕ} [NeZero N] {T : Finset Site}
    (hi : Set.InjOn (project N) T) (G : TorusSite N → ℝ)
    (hG : ∀ y ∉ T.image (project N), G y = 0) :
    (∑ y, G y) = ∑ x ∈ T, G (project N x) := by
  classical
  rw [← sum_image (f := G) (fun x hx y hy => hi hx hy)]
  exact (sum_subset (subset_univ _) fun y _ hy => hG y hy).symm

public theorem latticeSobolevHardy : LatticeSobolevHardy.Stmt := by
  classical
  obtain ⟨C, hC⟩ := torusSobolevHardy
  refine ⟨C, ?_⟩
  intro f S hf o
  let T := S ∪ univ.biUnion (fun k : Fin 4 => S.image (· - unitVec k))
  let B := insert o (T ∪ univ.biUnion (fun k : Fin 4 => T.image (· + unitVec k)))
  let R := B.sup fun x => univ.sup fun k : Fin 4 => (x k).natAbs
  have hB (x) (hx : x ∈ B) (k : Fin 4) : (x k).natAbs ≤ R :=
    le_sup_of_le hx (le_sup (f := fun j : Fin 4 => (x j).natAbs) (mem_univ k))
  have hST : S ⊆ T := subset_union_left
  have hTB : T ⊆ B := fun x hx => mem_insert_of_mem (mem_union_left _ hx)
  have hPlus (x) (hx : x ∈ T) (k : Fin 4) : x + unitVec k ∈ B :=
    mem_insert_of_mem (mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ _, mem_image_of_mem _ hx⟩))
  have hMinus (x) (hx : x ∈ S) (k : Fin 4) : x - unitVec k ∈ T :=
    mem_union_right _ (mem_biUnion.2 ⟨k, mem_univ _, mem_image_of_mem _ hx⟩)
  let E := fun x : Site => ∑ k, (f (x + unitVec k) - f x)^2
  have hsE : HasSum E (∑ x ∈ T, E x) := by
    apply hasSum_sum_of_ne_finset_zero
    intro x hx
    apply sum_eq_zero
    intro k _
    rw [hf x (fun h => hx (hST h)), hf (x + unitVec k) ?_, sub_self, zero_pow (by decide : 2 ≠ 0)]
    intro h
    exact hx (by simpa only [add_sub_cancel_right] using hMinus _ h k)
  refine ⟨hsE.summable, ?_⟩
  let M := ∑ x ∈ S, f x ^ 2
  let L := Real.sqrt (∑ x ∈ S, f x ^ 4) + ∑ x ∈ S, f x ^ 2 / (1 + siteNorm (x - o))^2
  have hfinite (N : ℕ) (hN : 4 * R < N) : L ≤ C * ((∑ x ∈ T, E x) + ((N : ℝ)^2)⁻¹ * M) := by
    let : NeZero N := ⟨by omega⟩
    let p := project N
    have inj : Set.InjOn p B := by
      intro x hx y hy he
      ext k
      have hh := minAbs_sub_of_bound hN (hB x hx) (hB y hy) k
      change ZMod.valMinAbs (p x k - p y k) = x k - y k at hh
      rw [he, sub_self, ZMod.valMinAbs_zero] at hh
      exact sub_eq_zero.mp hh.symm
    let g : TorusField N := fun y => ∑ x ∈ S, if p x = y then f x else 0
    have hgzero (y) (hy : y ∉ S.image p) : g y = 0 := by
      apply sum_eq_zero
      intro x hx
      rw [ite_eq_right]
      intro he
      exact hy (mem_image.2 ⟨x, hx, he⟩)
    have hg (x) (hx : x ∈ B) : g (p x) = f x := by
      by_cases h : x ∈ S
      · unfold g
        rw [sum_eq_single_of_mem x h, ite_eq_left rfl]
        intro y hy hne
        exact ite_eq_right (fun he => hne (inj (hTB (hST hy)) hx he))
      · rw [hf x h, hgzero]
        rintro hmem
        obtain ⟨y, hy, he⟩ := mem_image.1 hmem
        exact h ((inj (hTB (hST hy)) hx he) ▸ hy)
    have hsum (A : TorusSite N → ℝ → ℝ) (hA : ∀ y, A y 0 = 0) :
        (∑ y, A y (g y)) = ∑ x ∈ S, A (p x) (f x) := by
      rw [sum_image_support (T := S) (hi := fun _ hx _ hy he =>
        inj (hTB (hST hx)) (hTB (hST hy)) he) (G := fun y => A y (g y))]
      · exact sum_congr rfl fun x hx => by rw [hg x (hTB (hST hx))]
      · intro y hy
        rw [hgzero y hy, hA]
    have h4 : (∑ y, g y ^ 4) = ∑ x ∈ S, f x ^ 4 := hsum (fun _ z => z ^ 4) (by simp)
    have h2 : (∑ y, g y ^ 2) = M := hsum (fun _ z => z ^ 2) (by simp)
    have hw : (∑ y, g y ^ 2 / (1 + torusDist y (p o)) ^ 2) =
        ∑ x ∈ S, f x ^ 2 / (1 + siteNorm (x - o)) ^ 2 := by
      rw [hsum (fun y z => z ^ 2 / (1 + torusDist y (p o)) ^ 2) (by simp)]
      exact sum_congr rfl fun x hx => by
        rw [project_distance hN (hB x (hTB (hST hx))) (hB o (mem_insert_self _ _))]
    have hgrad : gradEnergy g = ∑ x ∈ T, E x := by
      unfold gradEnergy
      rw [sum_image_support (T := T) (hi := fun _ hx _ hy he => inj (hTB hx) (hTB hy) he)]
      · refine sum_congr rfl fun x hx => sum_congr rfl fun k _ => ?_
        rw [← project_add_unit, hg _ (hPlus x hx k), hg _ (hTB hx)]
      · intro y hy
        have h0 := hgzero y (fun h => by
          obtain ⟨z, hz, he⟩ := mem_image.1 h
          exact hy (mem_image.2 ⟨z, hST hz, he⟩))
        refine sum_eq_zero fun k _ => ?_
        have h1 : g (y + unitSite k) = 0 := by
          apply hgzero
          intro h
          obtain ⟨z, hz, he⟩ := mem_image.1 h
          apply hy
          refine mem_image.2 ⟨z - unitVec k, hMinus z hz k, ?_⟩
          have hh := project_add_unit N (z - unitVec k) k
          change project N z = y + unitSite k at he
          rw [sub_add_cancel, he] at hh
          exact add_right_cancel hh.symm
        rw [h0, h1, sub_self, zero_pow (by decide : 2 ≠ 0)]
    have hh := hC N N (by omega) le_rfl g (p o)
    rw [torus_massive_form, sbForm, h4, hw, hgrad, h2] at hh
    exact hh
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ)^2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hlim : Tendsto (fun N : ℕ => C * ((∑ x ∈ T, E x) + ((N : ℝ)^2)⁻¹ * M))
      atTop (𝓝 (C * ∑ x ∈ T, E x)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds.add (hinv.mul_const M)).const_mul C
  rw [hsE.tsum_eq]
  exact ge_of_tendsto hlim ((eventually_gt_atTop (4 * R)).mono hfinite)

end Phi44.Proofs
