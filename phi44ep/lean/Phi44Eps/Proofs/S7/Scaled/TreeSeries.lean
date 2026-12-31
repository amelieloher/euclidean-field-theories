module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S7.Scaled.ProfileBound
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Differentiating the sums over the centres

The products of profile weights in the trees of lines 1862–1871 are
differentiated under the sum, using the local summable bound.
-/

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.Scaled

/-- The product of two absolutely summable families is absolutely summable. -/
public theorem summable_mul_pair {I J : Type} {f : I → ℝ} {g : J → ℝ}
    (hf : Summable f) (hg : Summable g) :
    Summable fun a : I × J => f a.1 * g a.2 := by
  let F (a : I × J) := ‖f a.1‖ * ‖g a.2‖
  have hF0 (a : I × J) : 0 ≤ F a := mul_nonneg (norm_nonneg (f a.1)) (norm_nonneg (g a.2))
  have hi (i : I) : Summable (fun j => F (i, j)) := hg.norm.mul_left ‖f i‖
  have ho : Summable (fun i => ∑' j, F (i, j)) := by
    simp only [F, tsum_mul_left]
    exact hf.norm.mul_right (∑' j, ‖g j‖)
  have hF : Summable F := (summable_prod_of_nonneg hF0).2 ⟨hi, ho⟩
  exact Summable.of_norm_bounded hF fun a => (norm_mul (f a.1) (g a.2)).le

section Series

variable {ι J : Type} [Fintype ι] [DecidableEq ι]

theorem norm_prod_le_erase (q : ι → Site → ℝ) (hq : ∀ i, Summable (q i))
    (i : ι) (z : ι → Site) :
    ‖∏ j, q j (z j)‖ ≤ (∏ j ∈ univ.erase i, ∑' w : Site, ‖q j w‖) * ‖q i (z i)‖ := by
  rw [norm_prod, ← prod_erase_mul _ _ (mem_univ i)]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => (hq j).norm.le_tsum (z j) (fun _ _ => norm_nonneg _)))
    (norm_nonneg _)

/-- The series over one centre, with at least one incident edge. -/
public theorem summable_star_at (i : ι) (x : ι → Site) (q : ι → Site → ℝ)
    (hq : ∀ i, Summable (q i)) :
    Summable fun w : Site => ∏ j, q j (x j - w) := by
  let c := ∏ j ∈ univ.erase i, ∑' w : Site, ‖q j w‖
  have h := (Equiv.subLeft (x i)).summable_iff.2 (hq i).norm
  exact Summable.of_norm_bounded (h.mul_left c) fun w => norm_prod_le_erase q hq i (fun j => x j - w)

/-- The series over two centres, with one incident edge and a bridge. -/
public theorem summable_pair_at (i : ι) (x : ι → Site) (B : Finset ι) (q₀ : Site → ℝ)
    (q : ι → Site → ℝ) (h₀ : Summable q₀) (hq : ∀ i, Summable (q i)) :
    Summable fun p : Site × Site =>
      q₀ (p.2 - p.1) * ∏ j, q j (x j - if j ∈ B then p.1 else p.2) := by
  let c := ∏ j ∈ univ.erase i, ∑' w : Site, ‖q j w‖
  let F (p : Site × Site) := (p.2 - p.1, x i - if i ∈ B then p.1 else p.2)
  have hF : Function.Injective F := by
    intro p p' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    by_cases hi : i ∈ B
    · simp only [ite_eq_left hi] at h₂
      have hh := sub_right_inj.mp h₂
      rw [hh] at h₁
      exact Prod.ext hh (sub_left_inj.mp h₁)
    · simp only [ite_eq_right hi] at h₂
      have hh := sub_right_inj.mp h₂
      rw [hh] at h₁
      exact Prod.ext (sub_right_inj.mp h₁) hh
  have h := (summable_mul_pair h₀.norm (hq i).norm).comp_injective hF
  refine Summable.of_norm_bounded (h.mul_left c) fun p => ?_
  rw [norm_mul]
  calc
    _ ≤ ‖q₀ (p.2 - p.1)‖ * (c * ‖q i (x i - if i ∈ B then p.1 else p.2)‖) :=
      mul_le_mul_of_nonneg_left (norm_prod_le_erase q hq i _) (norm_nonneg _)
    _ = _ := by simp only [F, Function.comp_apply]; ring

public theorem update_product (P D : Site → ℝ) (z : ι → Site) (i : ι) :
    (∏ j, Function.update (fun _ : ι => P) i D j (z j)) =
      (∏ j ∈ univ.erase i, P (z j)) * D (z i) := by
  rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.1 hj).1]

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The product rule for a sum over centres, in terms of edge replacements. -/
public theorem profile_product_deriv (hp : IsFlowParam ε g lam) (hR : 0 < R)
    (hχ : cutSusceptibility ε g lam R < ⊤) (z : J → ι → Site)
    (hs : ∀ q : ι → Site → ℝ, (∀ i, Summable (q i)) → Summable fun j => ∏ i, q i (z j i))
    (D : Site → ℝ) (hd : ∀ w, HasDerivAt (fun r => profileWeight ε g lam r w) (R⁻¹ * D w) R) :
    HasDerivAt (fun r => ∑' j, ∏ i, profileWeight ε g lam r (z j i))
      (R⁻¹ * ∑ i, ∑' j, ∏ k, Function.update (fun _ : ι => profileWeight ε g lam R) i D k (z j k)) R := by
  obtain ⟨a, b, B, hmem, hB, hb⟩ := profile_local_bound hp hR hχ
  let P (r : ℝ) := profileWeight ε g lam r
  let F (j : J) (r : ℝ) := ∏ i, P r (z j i)
  let L (j : J) (r : ℝ) := ∑ i, (∏ k ∈ univ.erase i, P r (z j k)) * deriv (fun t => P t (z j i)) r
  let A (j : J) := (Fintype.card ι : ℝ) * ∏ i, B (z j i)
  have hA : Summable A := (hs (fun _ => B) fun _ => hB).mul_left _
  have hB0 (w : Site) : 0 ≤ B w := (norm_nonneg _).trans (hb R hmem w).1
  have hf (j : J) (r : ℝ) (hr : r ∈ Set.Ioo a b) : HasDerivAt (F j) (L j r) r := by
    simpa only [F, L, smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u := (univ : Finset ι)) (fun i _ => (hb r hr (z j i)).2.2.hasDerivAt))
  have hl (j : J) (r : ℝ) (hr : r ∈ Set.Ioo a b) : ‖L j r‖ ≤ A j := by
    unfold L A
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_prod, ← prod_erase_mul _ _ hi]
    exact mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => (hb r hr (z j k)).1))
      (hb r hr (z j i)).2.1 (norm_nonneg _) (prod_nonneg fun k _ => hB0 (z j k))
  have hP : Summable (P R) := Summable.of_norm_bounded hB fun w => (hb R hmem w).1
  have hD : Summable D := by
    refine (Summable.of_norm_bounded hB (fun w => (hb R hmem w).2.1) |>.mul_left R).congr fun w => ?_
    rw [(hd w).deriv, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  refine (hasDerivAt_tsum_of_isPreconnected hA isOpen_Ioo isPreconnected_Ioo hf hl hmem
    (hs (fun _ => P R) fun _ => hP) hmem).congr_deriv ?_
  have hterm (j : J) : L j R = R⁻¹ * ∑ i, ∏ k, Function.update (fun _ : ι => P R) i D k (z j k) := by
    unfold L
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [update_product, (hd (z j i)).deriv]
    ring
  simp only [hterm, tsum_mul_left]
  congr 1
  exact Summable.tsum_finsetSum (fun i _ => hs _ (fun k => by
    by_cases h : k = i
    · subst k
      simpa only [Function.update_self] using hD
    · simpa only [Function.update_of_ne h] using hP))

end Series

end Phi44Eps.Proofs.Scaled
