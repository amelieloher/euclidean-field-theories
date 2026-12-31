module

public import SigmaModel.Statements.Reflection.Comparison
import SigmaModel.Statements.Stable.Assembly
import SigmaModel.Proofs.Bg.Complex.Roots.Hurwitz
import SigmaModel.Proofs.Bg.Complex.Basic.NormEquiv
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.Derivative
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.LeonovShiryaev
import SigmaModel.Proofs.Bg.Gauss2.Cumulants.LinearCombination
import SigmaModel.Proofs.Bg.Laws.Poly.PolyDense
import SigmaModel.Proofs.Bg.Sphere.Group.Uniform
import SigmaModel.Proofs.Reflection.Neighbour.Gibbs
import SigmaModel.Proofs.Stable.Initial.Roots
import SigmaModel.Proofs.Stable.Initial.Heat
import SigmaModel.Proofs.Stable.Lines.AxisStable
import SigmaModel.Proofs.Stable.Lines.DeformationLeading
import SigmaModel.Proofs.Stable.Flow.RotorDeformationContinuous
import SigmaModel.Proofs.Stable.Flow.RotorDeformationEven
import SigmaModel.Proofs.Stable.Collision.Collision
import SigmaModel.Proofs.Stable.Collision.UndoDeformation
import SigmaModel.Proofs.Stable.Translate.Limit
import SigmaModel.Proofs.Stable.Equation.Product
import SigmaModel.Proofs.Stable.Equation.Conjugation
import SigmaModel.Proofs.Stable.Quadratic.Collision
import SigmaModel.Proofs.Stable.Cone.Wave
import SigmaModel.Proofs.Stable.Cone.Collision
import SigmaModel.Proofs.Stable.Free.Convergence
import SigmaModel.Proofs.Stable.Transform.GraphTransform
import SigmaModel.Proofs.Stable.Restriction.Fields
import SigmaModel.Proofs.Stable.Logarithm.OneSide
import SigmaModel.Proofs.Stable.Logarithm.PolynomialBounds
import SigmaModel.Proofs.Stable.Logarithm.MixedDerivatives
import SigmaModel.Proofs.Stable.Cumulants.Directional
import SigmaModel.Proofs.Stable.Cumulants.Coordinate
import SigmaModel.Proofs.Stable.Covariance.Monomial
import SigmaModel.Proofs.Stable.Covariance.Polynomial
import SigmaModel.Proofs.Stable.Positivity.Correlation
import SigmaModel.Proofs.Stable.Positivity.TorusLaw

/-!
# Plane covariance comparison for PlanePolynomialRayleigh (L6502–L6509, L6612)

Assemble the checked finite-graph comparison, then pass it to the plane along
the defining dyadic subsequence. The torus and plane transport follows this
repository's earlier stable comparison proof in `sigma-model`.

-/

public section

open MvPolynomial MeasureTheory Filter
open scoped ENNReal Topology

namespace SigmaModel.ReflectionRayleigh

private theorem polynomial_stability : RotorPolynomialStability.Stmt :=
  assembleRotorPolynomialStability Bg.HurwitzTube.proof RotorInitialRoots.proof
    RotorAxisHeat.proof RotorAxisStable.proof RotorDeformationLeading.proof
    RotorDeformationContinuous.proof RotorCollision.proof RotorUndoDeformation.proof
    RotorTranslateLimit.proof RotorLimitProductEquation.proof RotorPDE.proof
    RotorCollisionQuadratic.proof RotorWaveNonnegative.proof RotorCollisionLowerBound.proof
    RotorDeformationEven.proof

private theorem graph_comparison : PolynomialComparison.Stmt := by
  have hlimit := assembleRotorTransformLimit Bg.HurwitzTube.proof polynomial_stability
    RotorTransformConvergence.proof RotorTransformAnalytic.proof
  exact assemblePolynomialComparison polynomial_stability hlimit
    RotorTransformNormalization.proof RotorRestrictFields.proof RotorLogOneSide.proof
    RotorLogPolynomialBounds.proof RotorMixedDerivatives.proof RotorDirectionalCumulants.proof
    RotorCoordinateCumulants.proof RotorMonomialCovariance.proof RotorPolynomialReduction.proof
    RotorCorrelationNonnegative.proof Bg.SphereUniform.proof Bg.JointCumulantDerivative.proof
    Bg.JointCumulantLinearCombination.proof Bg.NormEquiv.proof Bg.LeonovShiryaev.proof

/-- Injective renaming preserves the sum of the absolute coefficients. -/
theorem rotorCoeffNorm_rename {σ τ 𝕜 : Type*} [RCLike 𝕜] (e : σ → τ)
    (he : Function.Injective e) (p : MvPolynomial σ 𝕜) :
    rotorCoeffNorm (rename e p) = rotorCoeffNorm p := by
  classical
  unfold rotorCoeffNorm
  rw [support_rename_of_injective he,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective he h]
  exact Finset.sum_congr rfl fun x _ => by rw [coeff_rename_mapDomain e he]

private theorem torus_polynomial_comparison :
    TorusPolynomialComparison.Stmt := by
  intro m
  obtain ⟨C, hC, hb⟩ := graph_comparison m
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

private theorem eventually_toTorus_ne {R : ℕ → ℕ} (hR : StrictMono R) {x y : Site 0 0} (h : x ≠ y) :
    ∀ᶠ j in atTop, toTorus (R j + 3) x ≠ toTorus (R j + 3) y := by
  have hz (a b : ℤ) (hab : a ≠ b) :
      ∀ᶠ j in atTop, (a : ZMod (R j + 3)) ≠ (b : ZMod (R j + 3)) := by
    filter_upwards [eventually_ge_atTop (a - b).natAbs] with j hj he
    have h0 : ((a - b : ℤ) : ZMod (R j + 3)) = 0 := by push_cast; rw [he, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have h1 := Int.natAbs_dvd_natAbs.mpr h0
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hab)) h1
    have h3 := hR.id_le j
    simp only [id_eq] at h3
    have h4 : (((R j + 3 : ℕ) : ℤ)).natAbs = R j + 3 := Int.natAbs_natCast _
    omega
  by_cases h1 : coordInt x.1 = coordInt y.1
  · have h2 : coordInt x.2 ≠ coordInt y.2 := fun h2 => h (Prod.ext h1 h2)
    filter_upwards [hz _ _ h2] with j hj he
    exact hj (congrArg Prod.snd he)
  · filter_upwards [hz _ _ h1] with j hj he
    exact hj (congrArg Prod.fst he)

open ReflectionNeighbour in
/-- Polynomial covariance comparison on every dyadic plane limit. -/
theorem plane_polynomial_comparison : PlanePolynomialComparison.Stmt := by
  intro m
  obtain ⟨C, hC, hb⟩ := torus_polynomial_comparison m
  refine ⟨C, hC, ?_⟩
  intro n hn β hβ μ hμ A B hAB p q hp hq
  obtain ⟨R, hR, -, hlim⟩ := hμ
  have hf := Bg.PolyDense.continuous_spinPolynomial (n := n) A p
  have hh := Bg.PolyDense.continuous_spinPolynomial (n := n) B q
  have hL := (((tendsto_lifted_integral hlim ⟨_, hf.mul hh⟩).sub
    ((tendsto_lifted_integral hlim ⟨_, hf⟩).mul (tendsto_lifted_integral hlim ⟨_, hh⟩)))).abs
  have hcorr (x y : Site 0 0) : Continuous fun ω : Config (Site 0 0) n =>
      (inner ℝ (ω x : Amb n) (ω y : Amb n) : ℝ) := by fun_prop
  have hS : Tendsto (fun j => C / (n : ℝ) * rotorCoeffNorm p * rotorCoeffNorm q *
      ∑ x ∈ A, ∑ y ∈ B, ∫ ω, inner ℝ (unfold ω x : Amb n) (unfold ω y : Amb n)
        ∂torusLaw β (R j + 3) (R j + 3) n) atTop (𝓝 (C / (n : ℝ) * rotorCoeffNorm p *
          rotorCoeffNorm q * ∑ x ∈ A, ∑ y ∈ B, ∫ ω, inner ℝ (ω x : Amb n) (ω y) ∂μ.1)) :=
    (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
      tendsto_lifted_integral hlim ⟨_, hcorr x y⟩).const_mul _
  refine le_of_tendsto_of_tendsto hL hS ?_
  have hne (S T : Finset (Site 0 0)) : ∀ᶠ j in atTop, ∀ x ∈ S, ∀ y ∈ T, x ≠ y →
      toTorus (R j + 3) x ≠ toTorus (R j + 3) y := by
    rw [Filter.eventually_all_finset]; intro x _
    rw [Filter.eventually_all_finset]; intro y _
    by_cases h : x = y
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (eventually_toTorus_ne hR h).mono fun _ hj _ => hj
  filter_upwards [hne A A, hne B B, hne A B] with j hA hB hABj
  have h := hb n hn (R j + 3) (R j + 3) (by omega) (by omega) β hβ A B
    (fun x => toTorus (R j + 3) x) (fun y => toTorus (R j + 3) y)
    (fun x y hxy => Subtype.ext (by by_contra hc; exact hA x x.2 y y.2 hc hxy))
    (fun x y hxy => Subtype.ext (by by_contra hc; exact hB x x.2 y y.2 hc hxy))
    (fun x y => hABj x x.2 y y.2 (fun hxy => (Finset.disjoint_left.mp hAB x.2) (hxy ▸ y.2)))
    ℝ p q hp hq
  simp only [star_trivial, Real.norm_eq_abs] at h
  rw [← Finset.sum_coe_sort A]
  simp_rw [← Finset.sum_coe_sort B]
  exact h

end SigmaModel.ReflectionRayleigh
