module

public import Phi44Eps.Defs.S7.Shapes
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.Sources.Test
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The sums over the trees converge

Paper `paper/phi44eps.tex`, lines 1856–1872: the measures `Π_R`, `Π_R^B` and the same with one of the laws `P_R` replaced by `η_R`. If every edge has weights with an exponential moment, then the sum over all configurations
and all positions of the vertices converges with an exponential weight in the size of the configuration: it is at most the product of the sums over the edges.

* `summable_star`: one vertex.
* `summable_pair`: two vertices, joined by an edge.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.FlowSeries

private theorem tsum_prod_fin {X : Type*} {m : ℕ} (f : Fin m → X → ℝ≥0∞) : ∑' x : Fin m → X, ∏ i, f i (x i) = ∏ i, ∑' y, f i y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ => X).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun y => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

private theorem summable_of_ne_top {T : Type*} {f : T → ℝ} (h : ∑' t, ENNReal.ofReal |f t| ≠ ⊤) : Summable f :=
  summable_abs_iff.1 ((ENNReal.summable_toReal h).congr fun _ => ENNReal.toReal_ofReal (abs_nonneg _))

private theorem edge_ne_top {f : Site → ℝ} {c : ℝ} (h : Summable fun y => f y * Real.exp (c * siteNorm y)) :
    ∑' y, ENNReal.ofReal (|f y| * Real.exp (c * siteNorm y)) ≠ ⊤ := by
  have h1 := h.abs.tsum_ofReal_ne_top
  simpa only [abs_mul, Real.abs_exp] using h1

private theorem term_le {m : ℕ} (f : Fin m → Site → ℝ) (y : Fin m → Site) {c r t : ℝ} (A : ℝ) (h : r ≤ t + ∑ i, c * siteNorm (y i)) :
    ENNReal.ofReal |A * (∏ i, f i (y i)) * Real.exp r| ≤ ENNReal.ofReal (|A| * Real.exp t) * ∏ i, ENNReal.ofReal (|f i (y i)| * Real.exp (c * siteNorm (y i))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, ← ENNReal.ofReal_mul (by positivity), prod_mul_distrib, ← Real.exp_sum, abs_mul, abs_mul,
    Real.abs_exp, abs_prod]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |A| * (∏ i, |f i (y i)|) * Real.exp r ≤ |A| * (∏ i, |f i (y i)|) * Real.exp (t + ∑ i, c * siteNorm (y i)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (mul_nonneg (abs_nonneg _) (prod_nonneg fun _ _ => abs_nonneg _))
    _ = _ := by
        rw [Real.exp_add]
        ring

variable {m : ℕ} {f : Fin m → Site → ℝ} {c : ℝ}

/-- Two vertices `w`, `w'` with an edge of weights `f₀`; the point `x_i` hangs on `w` for `i ∈ B`, on `w'` for `i ∉ B`. -/
theorem summable_pair (hm : 1 ≤ m) (hc : 0 ≤ c) (B : Finset (Fin m)) {f₀ : Site → ℝ} (h₀ : Summable fun y => f₀ y * Real.exp (c * siteNorm y))
    (hf : ∀ i, Summable fun y => f i y * Real.exp (c * siteNorm y)) :
    Summable fun p : PinnedFamily Site m × Site × Site =>
      f₀ (p.2.2 - p.2.1) * (∏ i, f i (p.1.1 i - if i ∈ B then p.2.1 else p.2.2)) * Real.exp (c / 2 * familyNorm p.1.1) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have : Nonempty (Fin m) := ⟨i₀⟩
  let Φ : PinnedFamily Site m × Site × Site → Site × (Fin m → Site) := fun p => (p.2.2 - p.2.1, fun i => p.1.1 i - if i ∈ B then p.2.1 else p.2.2)
  have hΦ : Function.Injective Φ := by
    rintro ⟨x, w, w'⟩ ⟨x', v, v'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only at h1 h2
    have h3 := congrFun h2 i₀
    simp only [x.2 i₀ rfl, x'.2 i₀ rfl, zero_sub, neg_inj] at h3
    have h4 : w = v ∧ w' = v' := by
      split_ifs at h3
      · subst h3
        exact ⟨rfl, sub_left_injective h1⟩
      · subst h3
        exact ⟨sub_right_injective h1, rfl⟩
    obtain ⟨rfl, rfl⟩ := h4
    refine Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
    exact sub_left_injective (congrFun h2 i)
  refine summable_of_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top (edge_ne_top h₀) (ENNReal.prod_ne_top (s := univ) fun i _ => edge_ne_top (hf i))) ?_)
  rw [← tsum_prod_fin]
  let F : Site × (Fin m → Site) → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (|f₀ u.1| * Real.exp (c * siteNorm u.1)) * ∏ i, ENNReal.ofReal (|f i (u.2 i)| * Real.exp (c * siteNorm (u.2 i)))
  calc _ ≤ ∑' p, F (Φ p) := by
        refine ENNReal.tsum_le_tsum fun p => term_le f (Φ p).2 _ ?_
        obtain ⟨x, w, w'⟩ := p
        have hy (i : Fin m) : siteNorm ((Φ (x, w, w')).2 i) ≤ ∑ i, siteNorm ((Φ (x, w, w')).2 i) :=
          single_le_sum (f := fun i => siteNorm ((Φ (x, w, w')).2 i)) (fun _ _ => FiniteSet.siteNorm_nonneg _) (mem_univ i)
        have hd := FiniteSet.siteNorm_nonneg (w' - w)
        have key : familyNorm x.1 ≤ 2 * (siteNorm (w' - w) + ∑ i, siteNorm ((Φ (x, w, w')).2 i)) := by
          refine ciSup_le fun i => ?_
          let W (i : Fin m) : Site := if i ∈ B then w else w'
          have e : x.1 i = (x.1 i - W i) + ((W i - W i₀) + (0 - (x.1 i₀ - W i₀))) := by
            rw [x.2 i₀ rfl]
            abel
          have h1 := Sources.siteNorm_add_le (x.1 i - W i) ((W i - W i₀) + (0 - (x.1 i₀ - W i₀)))
          have h2 := Sources.siteNorm_add_le (W i - W i₀) (0 - (x.1 i₀ - W i₀))
          rw [← e] at h1
          rw [Sources.siteNorm_sub_comm 0, sub_zero] at h2
          have h3 : siteNorm (W i - W i₀) ≤ siteNorm (w' - w) := by
            simp only [W]
            split_ifs
            · rwa [sub_self, FiniteSet.siteNorm_zero]
            · rw [Sources.siteNorm_sub_comm]
            · exact le_rfl
            · rwa [sub_self, FiniteSet.siteNorm_zero]
          have h4 : siteNorm (x.1 i - W i) ≤ _ := hy i
          have h5 : siteNorm (x.1 i₀ - W i₀) ≤ _ := hy i₀
          linarith
        rw [← mul_sum, ← mul_add]
        calc c / 2 * familyNorm x.1 ≤ c / 2 * (2 * (siteNorm (w' - w) + ∑ i, siteNorm ((Φ (x, w, w')).2 i))) := mul_le_mul_of_nonneg_left key (by positivity)
          _ = _ := by ring
    _ ≤ ∑' u, F u := ENNReal.tsum_comp_le_tsum_of_injective hΦ F
    _ = _ := by
        rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
        refine tsum_congr fun u => ?_
        simp only [F]
        rw [ENNReal.tsum_mul_left]

/-- One vertex `w`: the sum with two vertices for `B = {1,…,m}`, restricted to `w' = w`. -/
theorem summable_star (hm : 1 ≤ m) (hc : 0 ≤ c) (hf : ∀ i, Summable fun y => f i y * Real.exp (c * siteNorm y)) :
    Summable fun p : PinnedFamily Site m × Site => (∏ i, f i (p.1.1 i - p.2)) * Real.exp (c / 2 * familyNorm p.1.1) := by
  have h := summable_pair hm hc univ (f₀ := fun y => if y = 0 then 1 else 0)
    (summable_of_ne_finset_zero (s := {0}) fun y hy => by simp [mem_singleton.not.1 hy]) hf
  refine (h.comp_injective (i := fun p : PinnedFamily Site m × Site => (p.1, p.2, p.2)) fun p p' hp => ?_).congr fun p => by simp
  obtain ⟨h1, h2⟩ := Prod.mk.inj hp
  exact Prod.ext h1 (Prod.mk.inj h2).1

end Phi44Eps.Proofs.FlowSeries
