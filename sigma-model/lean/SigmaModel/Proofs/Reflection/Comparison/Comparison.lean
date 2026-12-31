module

public import SigmaModel.Statements.Reflection.Comparison
public import SigmaModel.Proofs.Stable.Comparison.Torus
public import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
public import SigmaModel.Proofs.Point.Limit.Geometry
public import SigmaModel.Proofs.Reflection.Neighbour.Gibbs

/-!
# PlanePolynomialComparison (L6502–L6509, L6612)

Pass the torus comparison along the dyadic subsequence, using eventual
injectivity on the union of the two supports. The limit argument adapts this
repository's earlier proof.
-/

public section

open MvPolynomial MeasureTheory Filter
open scoped Topology

namespace SigmaModel

open ReflectionNeighbour in
theorem PlanePolynomialComparison.proof : PlanePolynomialComparison.Stmt := by
  intro m
  obtain ⟨C, hC, hb⟩ := TorusPolynomialComparison.proof m
  refine ⟨C, hC, ?_⟩
  intro n hn β hβ μ hμ A B hAB p q hp hq
  obtain ⟨R, hR, -, hlim⟩ := hμ
  have hf := Bg.PolyDense.continuous_spinPolynomial A p
  have hh := Bg.PolyDense.continuous_spinPolynomial B q
  have hL := ((tendsto_lifted_integral hlim ⟨_, hf.mul hh⟩).sub
    ((tendsto_lifted_integral hlim ⟨_, hf⟩).mul (tendsto_lifted_integral hlim ⟨_, hh⟩))).abs
  have hcorr (x y : Site 0 0) : Continuous fun ω : Config (Site 0 0) n =>
      (inner ℝ (ω x : Amb n) (ω y) : ℝ) := by fun_prop
  have hS : Tendsto (fun j => C / (n : ℝ) * rotorCoeffNorm p * rotorCoeffNorm q *
      ∑ x ∈ A, ∑ y ∈ B, ∫ ω, inner ℝ (unfold ω x : Amb n) (unfold ω y : Amb n)
        ∂torusLaw β (R j + 3) (R j + 3) n) atTop (𝓝 (C / (n : ℝ) * rotorCoeffNorm p *
          rotorCoeffNorm q * ∑ x ∈ A, ∑ y ∈ B, ∫ ω, inner ℝ (ω x : Amb n) (ω y) ∂μ.1)) :=
    (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      tendsto_lifted_integral hlim ⟨_, hcorr x y⟩).const_mul _
  refine le_of_tendsto_of_tendsto hL hS ?_
  filter_upwards [hR.tendsto_atTop.eventually (PointLimit.eventually_injOn_toTorus (A ∪ B))]
    with j hj
  have ha (x : A) : (x : Site 0 0) ∈ (↑(A ∪ B) : Set (Site 0 0)) :=
    Finset.mem_union_left _ x.2
  have hb' (y : B) : (y : Site 0 0) ∈ (↑(A ∪ B) : Set (Site 0 0)) :=
    Finset.mem_union_right _ y.2
  have h := hb n hn (R j + 3) (R j + 3) (by omega) (by omega) β hβ A B
    (fun x => toTorus (R j + 3) x) (fun y => toTorus (R j + 3) y)
    (fun x y hxy => Subtype.ext (hj (ha x) (ha y) hxy))
    (fun x y hxy => Subtype.ext (hj (hb' x) (hb' y) hxy))
    (fun x y hxy => (Finset.disjoint_left.mp hAB x.2) (hj (ha x) (hb' y) hxy ▸ y.2))
    ℝ p q hp hq
  simp only [star_trivial, Real.norm_eq_abs] at h
  rw [← Finset.sum_coe_sort A]
  simp_rw [← Finset.sum_coe_sort B]
  exact h

end SigmaModel
