module

public import SigmaModel.Proofs.Stiff.Inverse.HessianDifference

/-!
# ConditionalInverse: segment bounds for the response source
P2:L2574–2578.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

noncomputable section

/-- A localized bound for the derivative of a response source yields its moment difference
along a coupled segment. -/
theorem response_difference_lp {g : Grid} {d : ℕ}
    {f : EuclidCoords g.X d → EuclidCoords g.X d} {w : g.X → ℝ}
    {ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d)} {p : ℝ≥0}
    (hp : 1 ≤ p) (hf : ∀ c, Differentiable ℝ (fun z => f z c)) {r C A : ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (hg : g.Legal)
    (hderiv : ∀ z (x y : g.X) (i j : Fin d),
      |Bg.coordDeriv (y,j) (fun z => f z (x,i)) z| ≤
        C * w x * Real.exp (-r * siteDist (g.index x) (g.index y)))
    (hz : ∀ x, MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun z => euclidSite (z.2-z.1) x) ≤ A)
    (x : g.X) :
    let F := fun z => euclidSite (f z.2 - f z.1) x
    let S := ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum r
    MemLp F (p : ℝ≥0∞) ν ∧ euclidLp ν p F ≤ (d : ℝ)^2 * C * S * A * w x := by
  let B := C * w x
  let S := ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum r
  let F := fun z : EuclidCoords g.X d × EuclidCoords g.X d => euclidSite (f z.2-f z.1) x
  have hs (i : Fin d) : MemLp (fun t => F t i) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun t => F t i) ≤ (d : ℝ) * B * S * A := by
    let b := fun c : EuclidCoord g.X d => B * Real.exp (-r * siteDist (g.index x) (g.index c.1))
    have hg' : ∀ z c, ‖fderiv ℝ (fun z => f z (x,i)) z (Pi.single c 1)‖ ≤ b c :=
      fun z c => hderiv z x c.1 i c.2
    obtain ⟨hm, hl⟩ := coordinate_difference_lp (hf (x,i)) b hg' Prod.fst Prod.snd
      measurable_fst measurable_snd hp (fun _ => A)
      (fun ⟨y,j⟩ => site_eval_difference (i := j) (hz y))
    refine ⟨hm, hl.trans ?_⟩
    calc
      _ = (d : ℝ) * (B*A) * ∑ y : g.X, Real.exp (-r * siteDist (g.index x) (g.index y)) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ (d : ℝ) * (B*A) * S := mul_le_mul_of_nonneg_left (block_exp_sum hg r hr (g.index x))
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hC (hw x)) hA))
      _ = _ := by ring
  obtain ⟨hm, hl⟩ := block_lp_of_components hp F (fun _ => (d : ℝ)*B*S*A) hs
  refine ⟨hm, hl.trans_eq ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B, S]
  ring

end

end SigmaModel.ConditionalInverse
