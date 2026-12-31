module

public import SigmaModel.Statements.Bg.Sphere.Basic
public import SigmaModel.Statements.Bg.Gauss.SphereChart
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# b.hist.sphere-cov, b.del.productBallPoincare, b.gap-path-density
P2:L1839–1845, L1957–1963, L3933–3939, L6211–6223.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel

/-- Ambient determinant after projection onto the tangents at q and extension
along the normal directions to the normals at r. On sphere configurations this
is the tangent determinant in absolute value. -/
noncomputable def probExtendedJacobian {I : Type*} [Fintype I] {n : ℕ}
    (q r : I → Amb n) (L : (I → Amb n) →L[ℝ] (I → Amb n)) : ℝ :=
  let N (v : I → Amb n) : I → Amb n := fun i => inner ℝ (q i) (v i) • r i
  let P (v : I → Amb n) : I → Amb n := fun i => Bg.spinProj (q i) (v i)
  let A : (I → Amb n) →ₗ[ℝ] (I → Amb n) :=
    { toFun := fun v => L (P v) + N v
      map_add' := by
        intro v w
        have hP : P (v + w) = P v + P w := by
          ext i j
          simp [P, Bg.spinProj, inner_add_right, add_smul]; ring
        have hN : N (v + w) = N v + N w := by
          ext i j
          simp [N, inner_add_right, add_smul]
        rw [hP, hN, map_add, add_add_add_comm]
      map_smul' := by
        intro c v
        have hP : P (c • v) = c • P v := by
          ext i j
          simp [P, Bg.spinProj, inner_smul_right, smul_sub, smul_smul, mul_comm]
        have hN : N (c • v) = c • N v := by
          ext i j
          simp [N, inner_smul_right, smul_smul, mul_comm]
        simp [hP, hN, smul_add] }
  |LinearMap.det A|

/-- Absolute tangent determinant of an ambient extension of a spin map. -/
noncomputable def probSphereJacobian {I : Type*} [Fintype I] {n : ℕ}
    (T : Config I n → Config I n) (F : (I → Amb n) → I → Amb n)
    (q : Config I n) : ℝ :=
  probExtendedJacobian (Bg.ambientConfig q) (Bg.ambientConfig (T q))
    (fderiv ℝ F (Bg.ambientConfig q))

/-- Joint measurability of the tangent determinant, by difference quotients for
the ambient derivative. P2:L1840–1845. -/
def ProbSphereJacobianMeasurable.Stmt : Prop :=
  ∀ (I A : Type*) [Fintype I] [MeasurableSpace A] (n : ℕ)
    (T : A → Config I n → Config I n) (F : A → (I → Amb n) → I → Amb n),
    Measurable (Function.uncurry T) → Measurable (Function.uncurry F) →
    (∀ a (q : Config I n), ContDiffAt ℝ 1 (F a) (Bg.ambientConfig q)) →
    Measurable (fun p : A × Config I n => probSphereJacobian (T p.1) (F p.1) p.2)

/-- Tangent invertibility of a pair of mutually inverse smooth sphere maps.
P2:L1840–1845. -/
def ProbSphereJacobianPositive.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] (n : ℕ), 2 ≤ n →
    ∀ (T S : Config I n → Config I n) (F G : (I → Amb n) → I → Amb n),
      (∀ q : Config I n, ContDiffAt ℝ 1 F (Bg.ambientConfig q) ∧
        ContDiffAt ℝ 1 G (Bg.ambientConfig q)) →
      (∀ q, F (Bg.ambientConfig q) = Bg.ambientConfig (T q) ∧
        G (Bg.ambientConfig q) = Bg.ambientConfig (S q)) →
      Function.LeftInverse S T → Function.RightInverse S T →
      ∀ q, 0 < probSphereJacobian T F q ∧ 0 < probSphereJacobian S G q

/-- Relate the ambient extended determinant to the coordinate determinant in
two hemisphere graph charts. Isometric identifications of the tangent planes
with a common Euclidean space make the coordinate derivative an endomorphism.
P2:L1840–1845 and the graph area factors of Bg.SphereGraphChart.Stmt. -/
def ProbSphereChartJacobian.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] (n : ℕ), 2 ≤ n →
    ∀ (a b : Config I n)
      (e : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] Bg.SpinTangent (a i))
      (e' : ∀ i, Amb (n-1) ≃ₗᵢ[ℝ] Bg.SpinTangent (b i))
      (T : Config I n → Config I n) (F : (I → Amb n) → I → Amb n),
      (∀ q : Config I n, ContDiffAt ℝ 1 F (Bg.ambientConfig q)) →
      (∀ q, F (Bg.ambientConfig q) = Bg.ambientConfig (T q)) →
      ∀ (q : Config I n) (z : I → Amb (n-1)),
        (∀ i, ‖z i‖ < 1) →
        Bg.ambientConfig q = (fun i => Bg.spinGraphChart (a i) (e i (z i))) →
        (∀ i, 0 < inner ℝ (b i : Amb n) (T q i : Amb n)) →
        let coor := fun w : I → Amb (n-1) =>
          fun i => (e' i).symm ((Bg.SpinTangent (b i)).orthogonalProjectionOnto
            (F (fun j => Bg.spinGraphChart (a j) (e j (w j))) i))
        |LinearMap.det (fderiv ℝ coor z).toLinearMap| *
            (∏ i, Real.sqrt (1 - ‖z i‖ ^ 2)) =
          probSphereJacobian T F q * ∏ i, Real.sqrt (1 - ‖coor z i‖ ^ 2)

/-- Local substitution between two product hemisphere charts. In the finite-cover
proof of P2:L1840–1845 restrict further to a disjoint measurable chart partition.
The chart density is Paper 1's Bg.SphereGraphChart.Stmt. -/
def ProbSphereChartSubstitution.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] (n : ℕ), 2 ≤ n →
    ∀ (T S : Config I n → Config I n) (F G : (I → Amb n) → I → Amb n),
      (∀ q : Config I n, ContDiffAt ℝ 1 F (Bg.ambientConfig q) ∧
        ContDiffAt ℝ 1 G (Bg.ambientConfig q)) →
      Measurable T → Measurable S →
      (∀ q, F (Bg.ambientConfig q) = Bg.ambientConfig (T q) ∧
        G (Bg.ambientConfig q) = Bg.ambientConfig (S q)) →
      Function.LeftInverse S T → Function.RightInverse S T →
      ∀ a b : Config I n,
        let H := fun c : Config I n =>
          {q : Config I n | ∀ i, 0 < inner ℝ (c i : Amb n) (q i : Amb n)}
        ((productUnif I n).restrict (H a ∩ T ⁻¹' H b)).map T =
          ((productUnif I n).restrict (H b ∩ S ⁻¹' H a)).withDensity
            (fun q => ENNReal.ofReal (probSphereJacobian S G q))

/-- Change of variables on a finite spin product, including the joint measurability
of the tangent determinant with arbitrary measurable marks. P2:L1839–1845. -/
def ProbSphereSubstitution.Stmt : Prop :=
  ∀ (I A : Type*) [Fintype I] [MeasurableSpace A] (n : ℕ), 2 ≤ n →
    ∀ (T S : A → Config I n → Config I n)
      (F G : A → (I → Amb n) → I → Amb n),
      Measurable (Function.uncurry T) → Measurable (Function.uncurry S) →
      Measurable (Function.uncurry F) → Measurable (Function.uncurry G) →
      (∀ a (q : Config I n), ContDiffAt ℝ 1 (F a) (Bg.ambientConfig q) ∧
        ContDiffAt ℝ 1 (G a) (Bg.ambientConfig q)) →
      (∀ a q, F a (Bg.ambientConfig q) = Bg.ambientConfig (T a q) ∧
        G a (Bg.ambientConfig q) = Bg.ambientConfig (S a q)) →
      (∀ a, Function.LeftInverse (S a) (T a) ∧ Function.RightInverse (S a) (T a)) →
      Measurable (fun p : A × Config I n => probSphereJacobian (S p.1) (G p.1) p.2) ∧
      (∀ a q, 0 < probSphereJacobian (S a) (G a) q) ∧
      ∀ a, (productUnif I n).map (T a) =
        (productUnif I n).withDensity
          (fun q => ENNReal.ofReal (probSphereJacobian (S a) (G a) q))

/-- Product rule for tangent Jacobians. P2:L1839–1845. The ambient extensions
agree with the sphere maps at every unit configuration. -/
def ProbSphereJacobianChain.Stmt : Prop :=
  ∀ (I : Type*) [Fintype I] (n : ℕ), 2 ≤ n →
    ∀ (T S : Config I n → Config I n) (F G : (I → Amb n) → I → Amb n),
      (∀ q : Config I n, ContDiffAt ℝ 1 F (Bg.ambientConfig q) ∧
        ContDiffAt ℝ 1 G (Bg.ambientConfig q)) →
      (∀ q, F (Bg.ambientConfig q) = Bg.ambientConfig (T q) ∧
        G (Bg.ambientConfig q) = Bg.ambientConfig (S q)) →
      ∀ q, probSphereJacobian (T ∘ S) (F ∘ G) q =
        probSphereJacobian T F (S q) * probSphereJacobian S G q

/-- Joint block-triangular Jacobian with the first map independent of the second
block. P2:L1845. The second map is differentiated only in its second argument. -/
def ProbSphereJacobianTriangular.Stmt : Prop :=
  ∀ (I J : Type*) [Fintype I] [Fintype J] (n : ℕ), 2 ≤ n →
    ∀ (T : Config I n → Config I n) (S : Config I n → Config J n → Config J n)
      (F : (I → Amb n) → I → Amb n)
      (G : (I → Amb n) × (J → Amb n) → J → Amb n),
      (∀ q : Config I n, ContDiffAt ℝ 1 F (Bg.ambientConfig q)) →
      (∀ (q : Config I n) (r : Config J n),
        ContDiffAt ℝ 1 G (Bg.ambientConfig q, Bg.ambientConfig r)) →
      (∀ q, F (Bg.ambientConfig q) = Bg.ambientConfig (T q)) →
      (∀ q r, G (Bg.ambientConfig q, Bg.ambientConfig r) = Bg.ambientConfig (S q r)) →
      ∀ (q : Config I n) (r : Config J n),
        probSphereJacobian
          (fun v => Sum.elim (T (v ∘ Sum.inl)) (S (v ∘ Sum.inl) (v ∘ Sum.inr)))
          (fun v => Sum.elim (F (v ∘ Sum.inl)) (G (v ∘ Sum.inl,v ∘ Sum.inr)))
          (Sum.elim q r) =
        probSphereJacobian T F q *
          probSphereJacobian (S q) (fun v => G (Bg.ambientConfig q,v)) r

/-- The tangent determinant has bounded jets through nine when the block map
has bounded jets through ten and the determinant is nonzero on the sphere.
P2:L2033. The ambient formula supplies a smooth local extension near each spin
configuration, with the sign of the determinant fixed there. -/
def ProbSphereJacobianJets.Stmt : Prop :=
  ∀ (N n : ℕ) (B : ℝ), 2 ≤ n → 0 ≤ B →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type*) [Fintype I], Fintype.card I ≤ N →
      ∀ (F : (I → Amb n) → I → Amb n),
      (∀ q : Config I n, ContDiffAt ℝ 10 F (Bg.ambientConfig q)) →
      (∀ q : Config I n, ∀ i, ‖F (Bg.ambientConfig q) i‖ = 1) →
      (∀ q : Config I n, ∀ k ≤ 10, ‖iteratedFDeriv ℝ k F (Bg.ambientConfig q)‖ ≤ B) →
      (∀ q : Config I n, 0 < probExtendedJacobian (Bg.ambientConfig q)
        (F (Bg.ambientConfig q)) (fderiv ℝ F (Bg.ambientConfig q))) →
      let j := fun x => probExtendedJacobian x (F x) (fderiv ℝ F x)
      ∀ q : Config I n, ContDiffAt ℝ 9 j (Bg.ambientConfig q) ∧
        ∀ k ≤ 9, ‖iteratedFDeriv ℝ k j (Bg.ambientConfig q)‖ ≤ C

/-- Product area conditioned on a product of chord balls. -/
noncomputable def probProductBall {I : Type*} [Fintype I] {n : ℕ}
    (q : Config I n) (r : ℝ) : Measure (Config I n) :=
  normalize ((productUnif I n).restrict {v | ∀ i, dist (v i) (q i) < r})

/-- The ball estimate used for neighbouring centres and bounded-density averages.
Chord balls around a spin are geodesic balls of angular radius 2 asin(r/2).
P2:L3933–3937. The constant can depend on the fixed number of sites and radius. -/
def ProbProductBallPoincare.Stmt : Prop :=
  ∀ (N : ℕ) (r : ℝ), 0 < r → r < 1 / 10 →
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Type*) [Fintype I] [DecidableEq I], Fintype.card I ≤ N →
      ∀ (q : Config I 3) (f : (I → Amb 3) → ℝ),
      (∀ v : Config I 3, (∀ i, dist (v i) (q i) ≤ 3 * r) →
        ContDiffAt ℝ 1 f (Bg.ambientConfig v)) →
      IsProbabilityMeasure (probProductBall q r) ∧
      IsProbabilityMeasure (probProductBall q (3*r)) ∧
      variance (f ∘ Bg.ambientConfig) (probProductBall q r) ≤
        C * ∫ v, (∑ i : I, ∑ p : Bg.RotPlane 3,
          |Bg.rotDeriv i (Bg.planeGenerator p) f (Bg.ambientConfig v)| ^ 2)
          ∂probProductBall q (3 * r)

/-- Independent rotation laws with uniform pointwise pushforwards dominate the
restricted independent rotations even for a random initial path. P2:L6219–6223.
The restriction mass is positive, and the input path may depend on both endpoints. -/
def ProbRestrictedRotation.Stmt : Prop :=
  ∀ (A I O : Type*) [MeasurableSpace A] [Fintype I] [MeasurableSpace O]
    (n : ℕ), 0 < n →
    ∀ (μ : Measure A) [IsProbabilityMeasure μ] (η : Measure O) [IsProbabilityMeasure η]
      (act : O × Sph n → Sph n) (v : A → Config I n) (B : Set O),
      Measurable act → Measurable v → MeasurableSet B → η B ≠ 0 →
      (∀ q, η.map (fun o => act (o, q)) = sphUnif n) →
      (μ.prod (Measure.pi fun _ : I => normalize (η.restrict B))).map
          (fun z => (z.1, fun i => act (z.2 i, v z.1 i))) ≤
        (η B)⁻¹ ^ Fintype.card I • μ.prod (productUnif I n)

/-- The orbit of a point under the Haar probability of a transitive group has the invariant law.
Used for rotations of one spin, P2:L1708–1713, L6219–6223. -/
def ProbHaarOrbit.Stmt : Prop :=
  ∀ (G S : Type*) [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace S]
    (act : G × S → S) (η : Measure G) (σ : Measure S)
    [IsProbabilityMeasure η] [IsProbabilityMeasure σ],
    Measurable act → η.IsMulRightInvariant →
    (∀ g h q, act (g * h, q) = act (g, act (h, q))) →
    (∀ q q', ∃ g, act (g, q) = q') →
    (∀ g, σ.map (fun q => act (g, q)) = σ) →
    ∀ q, η.map (fun g => act (g, q)) = σ

/-- The Jacobian does not depend on the names of the sites. -/
def ProbSphereJacobianReindex.Stmt : Prop :=
  ∀ (I J : Type*) [Fintype I] [Fintype J] (n : ℕ) (e : I ≃ J)
    (T : Config I n → Config I n) (F : (I → Amb n) → I → Amb n) (q : Config J n),
    DifferentiableAt ℝ F (Bg.ambientConfig (q ∘ e)) →
    probSphereJacobian (fun r => T (r ∘ e) ∘ e.symm) (fun v => F (v ∘ e) ∘ e.symm) q =
      probSphereJacobian T F (q ∘ e)

end SigmaModel
