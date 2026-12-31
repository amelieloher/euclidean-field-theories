module

public import SigmaModel.Proofs.Cost.PathMoments.Uniform

/-!
# Identification with the two matrices in CostPathMoments.Stmt (L5041, L5047)
-/

public section

open MeasureTheory
open scoped ENNReal Matrix
open Classical

namespace SigmaModel.CostPathMoments

open CostPathLength CostPathLength.HistoryPath

theorem path_pair_eq {n J : ℕ} {X : TorusChain} (W : HistoryPath X n J)
    (E : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) (i : ℕ) (hi : i < W.levels.length)
    (g : ℕ → StepGrid) (hg : W.g = g) :
    let path := fun ω x => costPath (fun k => costAncestorSpin g ω k x) E W.levels
    let val := fun (f : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ →
        Matrix (Fin n) (Fin n) ℝ) x ω =>
      if x ∈ W.S then
        let v := ((path ω x)[i]?).getD (0, 0, 0)
        Real.sqrt (W.B v.1 / W.B W.m) * Real.sqrt (soNormSq (f v.2))
      else 0
    costSpatialMoment W.μ p W.Q (val Prod.fst) + costSpatialMoment W.μ p W.Q (val Prod.snd) =
      costSpatialMoment W.μ p W.Q (W.size E i) +
        costSpatialMoment W.μ p W.Q (discardedSize W E i) := by
  intro path val
  have hf : val Prod.fst = W.size E i := by
    funext x ω
    have hp := path_entry_retained (fun k => W.spin ω x k) E hi
    unfold val path HistoryPath.size HistoryPath.R
    have hspin : (fun k => costAncestorSpin W.g ω k x) = (fun k => W.spin ω x k) := rfl
    rw [← hg, hspin]
    simp only [hp.1, hp.2]
  have hs : val Prod.snd = discardedSize W E i := by
    funext x ω
    simp only [val, path, discardedSize, spin, hg]
  rw [hf, hs]

end SigmaModel.CostPathMoments
