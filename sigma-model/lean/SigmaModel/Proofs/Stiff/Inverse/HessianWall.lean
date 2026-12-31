module

public import SigmaModel.Proofs.Stiff.Inverse.WallTransfer
public import SigmaModel.Proofs.Stiff.Inverse.HessianDifference

/-!
# ConditionalInverse: combine the wall perturbation with the regular Hessian variation
P2:L2574–2576.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff MeasureTheory
open scoped ENNReal NNReal

noncomputable section

private theorem coordDeriv_sub {I : Type} [Fintype I] [DecidableEq I]
    {f g : (I → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : I) :
    Bg.coordDeriv i (f-g) = Bg.coordDeriv i f - Bg.coordDeriv i g := by
  funext z
  unfold Bg.coordDeriv
  rw [fderiv_sub (hf z) (hg z)]
  rfl

private theorem hessianBlock_sub {ι : Type} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {W M : EuclidCoords ι d → ℝ} (hW : Bg.HasPolynomialJets W)
    (hM : Bg.HasPolynomialJets M) (z : EuclidCoords ι d) (x y : ι) :
    euclidHessianBlock (M-W) z x y =
      euclidHessianBlock M z x y - euclidHessianBlock W z x y := by
  ext ij
  rcases ij with ⟨i,j⟩
  change Bg.coordDeriv (y,j) (Bg.coordDeriv (x,i) (M-W)) z =
    Bg.coordDeriv (y,j) (Bg.coordDeriv (x,i) M) z -
      Bg.coordDeriv (y,j) (Bg.coordDeriv (x,i) W) z
  have hf := (Bg.Homotopy.jets_coordDeriv hM (x,i)).1.differentiable (by simp)
  have hg := (Bg.Homotopy.jets_coordDeriv hW (x,i)).1.differentiable (by simp)
  rw [coordDeriv_sub (hM.1.differentiable (by simp)) (hW.1.differentiable (by simp)),
    coordDeriv_sub hf hg]
  rfl

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}
  {V : Config g.Y (d+1)} {E : Frame d g.X} {m : ℕ}
  {ν : Measure (EuclidCoords g.X d × EuclidCoords g.X d)}

/-- A Hessian moment of the modified law can be read at the right point of any coupling. -/
theorem modified_hessian_on_coupling {p : ℝ≥0} {A : ℝ}
    (hν : Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E m)) ν)
    (x y : g.X)
    (h : let μ := euclidLaw D.b (D.WM V E m)
         let f := fun z => euclidHessianBlock (D.WM V E m - D.W V E) z x y
         MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ A) :
    let f := fun z => euclidHessianBlock (D.WM V E m - D.W V E) z.2 x y
    MemLp f (p : ℝ≥0∞) ν ∧ euclidLp ν p f ≤ A := by
  let f := fun z => euclidHessianBlock (D.WM V E m - D.W V E) z x y
  have hf : MemLp f (p : ℝ≥0∞) (ν.map Prod.snd) := hν.2 ▸ h.1
  refine ⟨hf.comp_of_map measurable_snd.aemeasurable, ?_⟩
  have he := eLpNorm_map_measure hf.aestronglyMeasurable
    measurable_snd.aemeasurable (p := (p : ℝ≥0∞))
  rw [hν.2] at he
  unfold euclidLp at h
  change (eLpNorm (f ∘ Prod.snd) (p : ℝ≥0∞) ν).toReal ≤ A
  rw [← he]
  exact h.2

/-- The sum of the wall Hessian error and the change of the regular Hessian is the
Hessian difference in the response comparison. -/
theorem coupled_hessian_moment {p : ℝ≥0} {A B : ℝ} (hp : 1 ≤ p)
    (hW : Bg.HasPolynomialJets (D.W V E)) (hM : Bg.HasPolynomialJets (D.WM V E m))
    (hν : Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E m)) ν)
    (x y : g.X)
    (h1 : let μ := euclidLaw D.b (D.WM V E m)
          let f := fun z => euclidHessianBlock (D.WM V E m - D.W V E) z x y
          MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ A)
    (h2 : let f := fun z => euclidHessianBlock (D.W V E) z.2 x y -
            euclidHessianBlock (D.W V E) z.1 x y
          MemLp f (p : ℝ≥0∞) ν ∧ euclidLp ν p f ≤ B) :
    let f := fun z => euclidHessianBlock (D.WM V E m) z.2 x y -
      euclidHessianBlock (D.W V E) z.1 x y
    MemLp f (p : ℝ≥0∞) ν ∧ euclidLp ν p f ≤ A+B := by
  let f := fun z : EuclidCoords g.X d × EuclidCoords g.X d =>
    euclidHessianBlock (D.WM V E m - D.W V E) z.2 x y
  let g' := fun z : EuclidCoords g.X d × EuclidCoords g.X d =>
    euclidHessianBlock (D.W V E) z.2 x y - euclidHessianBlock (D.W V E) z.1 x y
  obtain ⟨hfm, hf⟩ := modified_hessian_on_coupling hν x y h1
  have he : (fun z : EuclidCoords g.X d × EuclidCoords g.X d =>
      euclidHessianBlock (D.WM V E m) z.2 x y - euclidHessianBlock (D.W V E) z.1 x y) =
      f+g' := by
    funext z
    change _ = euclidHessianBlock (D.WM V E m - D.W V E) z.2 x y + _
    rw [hessianBlock_sub hW hM]
    dsimp only [g']
    abel
  dsimp only
  rw [he]
  refine ⟨hfm.add h2.1, ?_⟩
  exact (lpNorm_add_le hfm (g := g') (by exact_mod_cast hp)).trans (add_le_add hf h2.2)

/-- The coupled Hessian bound, with separate prefactors for the wall and coordinate errors. -/
theorem hessian_comparison {p : ℝ≥0} {A C R r : ℝ}
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hC : 0 ≤ C) (hR : 0 ≤ R) (hr : 0 < r)
    (hg : g.Legal) (hE : Stiff.IsFrame (D.pred V) E)
    (hW : Bg.HasPolynomialJets (D.W V E)) (hM : Bg.HasPolynomialJets (D.WM V E m))
    (hν : Bg.IsCoupling (euclidLaw D.b (D.W V E)) (euclidLaw D.b (D.WM V E m)) ν)
    (hwall : WallJetMoments D V E m p A r)
    (hderiv : ∀ z x y w (i j k : Fin d),
      |Bg.coordDeriv (w,k) (fun z => euclidHess (D.W V E) z (x,i) (y,j)) z| ≤
        C * Real.exp (-r * siteDist (g.index x) (g.index y)) *
          Real.exp (-r * siteDist (g.index x) (g.index w)))
    (hz : ∀ x, MemLp (fun z => euclidSite (z.2-z.1) x) (p : ℝ≥0∞) ν ∧
      euclidLp ν p (fun z => euclidSite (z.2-z.1) x) ≤ R) (x y : g.X) :
    let f := fun z => euclidHessianBlock (D.WM V E m) z.2 x y -
      euclidHessianBlock (D.W V E) z.1 x y
    let S := ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum r
    MemLp f (p : ℝ≥0∞) ν ∧ euclidLp ν p f ≤
      ((d : ℝ)^2 * A + (d : ℝ)^3 * C * S * R) *
        Real.exp (-r * siteDist (g.index x) (g.index y)) := by
  obtain ⟨hm, hl⟩ := coupled_hessian_moment hp hW hM hν x y
    (wall_hessian_moment hp hA hr.le hE hwall x y)
    (hessian_difference_lp hp hW hr hC hR hg hderiv hz x y)
  exact ⟨hm, hl.trans_eq (by ring)⟩

end

end SigmaModel.ConditionalInverse
