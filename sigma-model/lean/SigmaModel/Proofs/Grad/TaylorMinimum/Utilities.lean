module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Grad.CoordinateMoments.Geometry
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry

/-!
# General lemmas used for GradTaylorMinimum (P2:L3122–3133)
`StepRegular` with a constant bound, the chord majorant against the edge average, and the
Euclidean norm against the sum of the entries.
-/

public section

namespace SigmaModel.GradTaylorMinimum

open Finset
open SigmaModel.Compact SigmaModel.Grad

/-- `StepRegular` reads `M` only at the orders four to eight. -/
theorem stepRegular_const {R n : ℕ} [NeZero R] {τ rate b M' p : ℝ} {M : ℕ → ℝ}
    {U : Config (Site R R) n → ℝ} {K : Matrix (Site R R) (Site R R) ℝ}
    (h : Pred.StepRegular τ rate b M M' p U K) :
    Pred.StepRegular τ rate b (fun _ => 1 + ∑ i ∈ range 9, |M i|) M' p U K := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun m hm hm' I v hv q hq => ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2.2 m hm hm' I v hv q hq
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)), h2⟩
  have : |M (max 4 m)| ≤ ∑ i ∈ range 9, |M i| :=
    single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (mem_range.mpr (by omega))
  linarith [le_abs_self (M (max 4 m))]

/-- The chord majorant is bounded by the edge average at any smaller rate. -/
theorem majorant_le_edgeAverage {g : Grid} {n : ℕ} {α s : ℝ} (hα : 0 ≤ α) (h : α ≤ s)
    (V : Config g.Y n) (x : g.X) :
    g.majorant s V x ≤
      4 * Real.exp s * edgeAverage α (Bg.ambientConfig V) (g.index x) := by
  have hterm (y : g.Y) (μ : Fin 2) :
      Real.exp (-s * bondDistance (g.index x) (y, μ)) * chord V (y, μ) ≤
        Real.exp s * (Real.exp (-α * siteDist (g.index x) y) *
          edgeVariation (Bg.ambientConfig V) y) := by
    have hd : (siteDist (g.index x) y : ℝ) ≤ bondDistance (g.index x) (y, μ) + 1 := by
      exact_mod_cast CompactMargins.site_dist_tip (g.index x) (y, μ)
    have hc : chord V (y, μ) ≤ edgeVariation (Bg.ambientConfig V) y := by
      rw [chord, norm_sub_rev]
      exact GradCoordinateMoments.norm_sub_le_edgeVariation (Bg.ambientConfig V) _ _
        (Bg.PathGeometry.dist_step_le (y, μ))
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) hc (norm_nonneg _) (Real.exp_nonneg _)
    have hs : 0 ≤ s := hα.trans h
    nlinarith [mul_le_mul_of_nonneg_left hd hs,
      mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (siteDist (g.index x) y))]
  unfold Grid.majorant edgeAverage
  change (∑ e : g.Y × Fin 2, Real.exp (-s * bondDistance (g.index x) e) * chord V e) ≤ _
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun y _ => (sum_le_sum fun μ _ => hterm y μ).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_of_eq_of_le (show _ = 2 * Real.exp s * (Real.exp (-α * siteDist (g.index x) y) *
    edgeVariation (Bg.ambientConfig V) y) by push_cast; ring) ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))
  linarith [Real.exp_pos s]

/-- The Euclidean norm is at most the sum of the absolute values of the entries. -/
theorem norm_le_sum_abs {d : ℕ} (v : Amb d) : ‖v‖ ≤ ∑ k, |v k| := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun k _ => ?_)
  rw [norm_smul, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 k, mul_one,
    Real.norm_eq_abs, EuclideanSpace.basisFun_repr]

end SigmaModel.GradTaylorMinimum
