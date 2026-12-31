module

public import SigmaModel.Defs.Euclid.Basic
public import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Shortest paths in sitewise Lp
The path estimate used in CalBondStep, P2:L4840–4846.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalBondStep

open Bg

/-- The Lp cost of a site difference is at most the bond bound times the torus distance. -/
theorem path_lp {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {R : ℕ} {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (f : Ω → Site R R → F) {B : ℝ}
    (hmem : ∀ (x : Site R R) (j : Fin 2),
      MemLp (fun q => f q x - f q (x + step R R j)) (p : ℝ≥0∞) μ)
    (hbound : ∀ (x : Site R R) (j : Fin 2),
      euclidLp μ p (fun q => f q x - f q (x + step R R j)) ≤ B)
    (x y : Site R R) :
    MemLp (fun q => f q y - f q x) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun q => f q y - f q x) ≤ (siteDist x y : ℝ) * B := by
  let I := Fin (coordinatePath (centeredSite (y - x))).length
  let F' (j : I) (q : Ω) := pathIncrement (f q) x y j
  have hterm (j : I) : MemLp (F' j) (p : ℝ≥0∞) μ ∧ euclidLp μ p (F' j) ≤ B := by
    let e := pathBond x y j
    let G (q : Ω) := f q e.1 - f q (e.1 + step R R e.2)
    have hm : MemLp G (p : ℝ≥0∞) μ := hmem e.1 e.2
    have hB : euclidLp μ p G ≤ B := hbound e.1 e.2
    by_cases hj : ((coordinatePath (centeredSite (y - x))).get j).2 = true
    · have he : F' j = -G := by
        funext q
        change (if _ then _ else _) = -(G q)
        rw [ite_eq_left hj]
        exact (neg_sub _ _).symm
      rw [he]
      exact ⟨hm.neg, by simpa only [euclidLp, toReal_eLpNorm, lpNorm_neg] using hB⟩
    · have he : F' j = G := by
        funext q
        change (if _ then _ else _) = G q
        rw [ite_eq_right hj]
        exact neg_sub _ _
      exact he.symm ▸ ⟨hm,hB⟩
  have hsum : (fun q => f q y - f q x) = ∑ j, F' j := by
    funext q
    rw [Finset.sum_apply]
    exact (PathGeometry.sum_pathIncrement (f q) x y).symm
  rw [hsum]
  refine ⟨?_, ?_⟩
  · rw [show (∑ j, F' j) = (fun q => ∑ j, F' j q) from
      funext fun q => Finset.sum_apply q Finset.univ F']
    exact memLp_finsetSum Finset.univ fun j _ => (hterm j).1
  · simp only [euclidLp, toReal_eLpNorm] at hterm ⊢
    refine (lpNorm_sum_le (fun j _ => (hterm j).1) (by exact_mod_cast hp)).trans ?_
    calc
      _ ≤ ∑ _j : I, B := Finset.sum_le_sum fun j _ => (hterm j).2
      _ = _ := by simp [I, PathGeometry.path_length, nsmul_eq_mul]

end SigmaModel.CalBondStep

