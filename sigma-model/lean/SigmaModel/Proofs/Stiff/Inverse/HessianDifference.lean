module

public import SigmaModel.Proofs.Stiff.Inverse.CoordinateJets
public import SigmaModel.Proofs.Stiff.Inverse.Segment
public import SigmaModel.Proofs.Stiff.Inverse.Weights

/-!
# ConditionalInverse: regular Hessian variation on a coupled segment
P2:L2574–2577.
-/

public section

namespace SigmaModel.ConditionalInverse

open MeasureTheory Compact Stiff
open scoped ENNReal NNReal

noncomputable section

variable {g : Grid} {d : ℕ}

/-- The scalar evaluation of a site difference inherits its moment bound. -/
theorem site_eval_difference
    {ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d)} {p : ℝ≥0}
    {x : g.X} {i : Fin d} {A : ℝ}
    (h : MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun z => euclidSite (z.2-z.1) x) ≤ A) :
    MemLp (fun z => z.2 (x,i) - z.1 (x,i)) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun z => z.2 (x,i) - z.1 (x,i)) ≤ A := by
  have hh := h.1.eval_piLp i
  refine ⟨hh, ?_⟩
  refine (lpNorm_mono_real h.1.norm (fun z => ?_)).trans ?_
  · change ‖euclidSite (z.2-z.1) x i‖ ≤ ‖euclidSite (z.2-z.1) x‖
    exact PiLp.norm_apply_le _ _
  · rw [lpNorm_norm h.1.aestronglyMeasurable]
    exact h.2

/-- Summable bounds on third derivatives give local Hessian comparison in finite moments. -/
theorem hessian_difference_lp {W : EuclidCoords g.X d → ℝ}
    {ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d)} {p : ℝ≥0}
    (hp : 1 ≤ p) (hW : Bg.HasPolynomialJets W) {r C A : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 ≤ A) (hg : g.Legal)
    (hderiv : ∀ z x y w (i j k : Fin d),
      |Bg.coordDeriv (w,k) (fun z => euclidHess W z (x,i) (y,j)) z| ≤
        C * Real.exp (-r * siteDist (g.index x) (g.index y)) *
          Real.exp (-r * siteDist (g.index x) (g.index w)))
    (hz : ∀ x, MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun z => euclidSite (z.2-z.1) x) ≤ A) (x y : g.X) :
    MemLp (fun t => euclidHessianBlock W t.2 x y - euclidHessianBlock W t.1 x y) (p : ℝ≥0∞) ν ∧
    euclidLp ν p (fun t => euclidHessianBlock W t.2 x y - euclidHessianBlock W t.1 x y) ≤
      (d : ℝ)^3 * C * (((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum r) *
      Real.exp (-r * siteDist (g.index x) (g.index y)) * A := by
  let B := C * Real.exp (-r * siteDist (g.index x) (g.index y))
  let S := ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum r
  let F := fun t : EuclidCoords g.X d × EuclidCoords g.X d =>
    euclidHessianBlock W t.2 x y - euclidHessianBlock W t.1 x y
  have hF (j : Fin d × Fin d) :
      MemLp (fun t => F t j) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun t => F t j) ≤ (d : ℝ) * B * S * A := by
    rcases j with ⟨i,j⟩
    let f := fun z => euclidHess W z (x,i) (y,j)
    have hf : Differentiable ℝ f := ((Bg.Homotopy.jets_coordDeriv
      (Bg.Homotopy.jets_coordDeriv hW (x,i)) (y,j)).1.differentiable (by simp))
    let b := fun c : EuclidCoord g.X d =>
      B * Real.exp (-r * siteDist (g.index x) (g.index c.1))
    have hb (z : EuclidCoords g.X d) (c : EuclidCoord g.X d) :
        ‖fderiv ℝ f z (Pi.single c 1)‖ ≤ b c := hderiv z x y c.1 i j c.2
    obtain ⟨hm, hle⟩ := coordinate_difference_lp hf b hb Prod.fst Prod.snd
      measurable_fst measurable_snd hp (fun _ => A)
      (fun ⟨w,k⟩ => site_eval_difference (i := k) (hz w))
    refine ⟨hm, hle.trans ?_⟩
    have hBA : 0 ≤ B*A := by dsimp [B]; positivity
    calc
      _ = (d : ℝ) * (B*A) * ∑ w : g.X, Real.exp (-r * siteDist (g.index x) (g.index w)) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ (d : ℝ) * (B*A) * S := mul_le_mul_of_nonneg_left
        (block_exp_sum hg r hr (g.index x)) (mul_nonneg (Nat.cast_nonneg _) hBA)
      _ = _ := by ring
  have hh := block_lp_of_components hp F (fun _ => (d : ℝ) * B * S * A) hF
  refine ⟨hh.1, hh.2.trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, B, S]
  ring

end

end SigmaModel.ConditionalInverse
