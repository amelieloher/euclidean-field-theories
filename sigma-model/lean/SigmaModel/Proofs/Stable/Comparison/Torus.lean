module

public import SigmaModel.Statements.Stable.Comparison
import SigmaModel.Proofs.Stable.Comparison.Polynomial
import SigmaModel.Proofs.Stable.Comparison.CoefficientNorm
import SigmaModel.Proofs.Stable.Positivity.TorusLaw

/-!
# TorusPolynomialComparison (L6502–L6509, L6572)

Transport the graph covariance estimate to legal tori by injective renaming.


-/

public section

namespace SigmaModel

open MvPolynomial MeasureTheory StableComparison

theorem TorusPolynomialComparison.proof : TorusPolynomialComparison.Stmt := by
  intro m
  obtain ⟨C, hC, hb⟩ := PolynomialComparison.proof m
  refine ⟨C, hC, ?_⟩
  intro n hn t w _ _ ht hw β hβ I J _ _ a b ha hbi hab 𝕜 _ p q hp hq
  classical
  obtain ⟨hg, hlaw⟩ := RotorTorusLaw.proof n (by omega) t w ht hw β hβ
  let A : Finset (Site t w) := Finset.univ.image a
  let B : Finset (Site t w) := Finset.univ.image b
  let ea : I × Fin n → A × Fin n :=
    fun x => (⟨a x.1, Finset.mem_image_of_mem a (Finset.mem_univ x.1)⟩, x.2)
  let eb : J × Fin n → B × Fin n :=
    fun x => (⟨b x.1, Finset.mem_image_of_mem b (Finset.mem_univ x.1)⟩, x.2)
  have hea : Function.Injective ea := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    simp only [ea, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext (ha h.1) h.2
  have heb : Function.Injective eb := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    simp only [eb, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Prod.ext (hbi h.1) h.2
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hy
    exact hab i j h.symm
  have h := hb n hn (Site t w) (torusSpinGraph β t w) hg A B hAB 𝕜 (rename ea p) (rename eb q)
    ((totalDegree_rename_le _ _).trans hp) ((totalDegree_rename_le _ _).trans hq)
  have hf (ω : Config (Site t w) n) : Bg.spinPolynomial A (rename ea p) ω =
      p.eval fun xi => (RCLike.ofReal ((ω (a xi.1) : Amb n) xi.2) : 𝕜) := by
    rw [Bg.spinPolynomial, eval_rename]; rfl
  have hh (ω : Config (Site t w) n) : Bg.spinPolynomial B (rename eb q) ω =
      q.eval fun xi => (RCLike.ofReal ((ω (b xi.1) : Amb n) xi.2) : 𝕜) := by
    rw [Bg.spinPolynomial, eval_rename]; rfl
  simp only [hf, hh, rotorCoeffNorm_rename _ hea, rotorCoeffNorm_rename _ heb,
    SpinGraph.correlation, hlaw, A, B, Finset.sum_image fun x _ y _ h => ha h,
    Finset.sum_image fun x _ y _ h => hbi h] at h
  exact h

end SigmaModel
