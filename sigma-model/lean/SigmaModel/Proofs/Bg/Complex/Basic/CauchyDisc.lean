module

public import SigmaModel.Statements.Bg.Complex.CauchyDisc
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Weighted Cauchy difference bound (L6949–L6962, L7030–L7040). -/

public section

open Metric Set
open scoped BigOperators

namespace SigmaModel.Bg

theorem CauchyDisc.proof : CauchyDisc.Stmt := by
  classical
  intro ι Y _ f w s r B hs hr hB hw hf hb x hx x' hx'
  have key : ∀ A : Finset ι, ∀ y : ∀ i : A, Y i,
      ∑ i : A, w i * ‖f x' i (y i) - f x i (y i)‖ ≤ B / r * |x' - x| := by
    intro A y
    choose ε hε1 hε2 using fun i : A =>
      RCLike.exists_norm_eq_mul_self (f x' i (y i) - f x i (y i))
    let g : ℂ → ℂ := fun z => ∑ i : A, (w i : ℂ) * ε i * f z i (y i)
    have hgd : ∀ u ∈ s, DiffContOnCl ℂ g (ball (u : ℂ) r) := by
      intro u hu
      have h1 : ∀ i : A, DiffContOnCl ℂ (fun z => (w i : ℂ) * ε i * f z i (y i)) (ball (u : ℂ) r) :=
        fun i => (hf u hu i (y i)).const_smul ((w i : ℂ) * ε i)
      exact ⟨DifferentiableOn.fun_sum fun i _ => (h1 i).1,
        continuousOn_finsetSum _ fun i _ => (h1 i).2⟩
    have hgb : ∀ u ∈ s, ‖deriv g u‖ ≤ B / r := by
      intro u hu
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hgd u hu) fun z hz => ?_
      refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) (hb u hu z hz A y))
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, norm_mul, hε1, mul_one, Complex.norm_real, Real.norm_of_nonneg (hw _)]
    have hd : ∀ u ∈ s, HasDerivWithinAt (fun t : ℝ => g t) (deriv g u) s u := fun u hu =>
      (((hgd u hu).1.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt.comp_ofReal).hasDerivWithinAt
    have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le hd hgb hx hx'
    rw [Real.norm_eq_abs] at h
    refine le_trans ?_ h
    have h2 : g x' - g x = ((∑ i : A, w i * ‖f x' i (y i) - f x i (y i)‖ : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      have hphase : ((‖f x' i (y i) - f x i (y i)‖ : ℝ) : ℂ) =
          ε i * (f x' i (y i) - f x i (y i)) := hε2 i
      rw [hphase]
      ring
    rw [h2, Complex.norm_real]
    exact le_abs_self _
  set C := B / r * |x' - x|
  intro values
  have hbd : ∀ i, BddAbove (values i) := by
    intro i
    refine ⟨C, ?_⟩
    rintro _ ⟨y, rfl⟩
    let ys := Function.update (fun j => Classical.arbitrary (Y j)) i y
    have h := key {i} (fun j => ys j)
    rw [Finset.sum_coe_sort {i} (fun j => w j * ‖f x' j (ys j) - f x j (ys j)‖)] at h
    simpa [ys] using h
  have hne : ∀ i, (values i).Nonempty := fun i => range_nonempty _
  have h0 : ∀ i, 0 ≤ sSup (values i) := fun i => by
    obtain ⟨_, y, rfl⟩ := hne i
    exact (mul_nonneg (hw i) (norm_nonneg _)).trans (le_csSup (hbd i) ⟨y, rfl⟩)
  have hfin : ∀ A : Finset ι, ∑ i ∈ A, sSup (values i) ≤ C := by
    intro A
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hδ' : 0 < δ / (A.card + 1) := by positivity
    have : ∀ i : A, ∃ y : Y i,
        sSup (values i) - δ / (A.card + 1) < w i * ‖f x' i y - f x i y‖ := by
      intro i
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
        exists_lt_of_lt_csSup (hne i) (sub_lt_self (sSup (values i)) hδ')
      exact ⟨y, hy⟩
    choose y hy using this
    have h1 := key A y
    rw [← Finset.sum_coe_sort A]
    have h2 : ∑ i : A, sSup (values i) ≤
        ∑ i : A, (w i * ‖f x' i (y i) - f x i (y i)‖ + δ / (A.card + 1)) :=
      Finset.sum_le_sum fun i _ => by linarith [hy i]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul] at h2
    have h3 : (A.card : ℝ) * (δ / (A.card + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  exact ⟨hbd, summable_of_sum_le h0 hfin, Real.tsum_le_of_sum_le h0 hfin⟩

end SigmaModel.Bg
