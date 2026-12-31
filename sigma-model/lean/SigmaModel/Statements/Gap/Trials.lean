module

public import SigmaModel.Statements.Gap.Density
public import SigmaModel.Statements.Gap.Annulus
public import SigmaModel.Statements.Gap.Resample

/-!
# u.gap.reveal, u.gap.across, u.gap.tensor
Abstract steps on one finite vertex law, P2:L5778–5785, L5870–5885, L5933–5949, L5971–5973,
L6012–6022, L6082–6097, L6117–6153. No geometry enters. In place of the random protocol of
P2:L5933 every site behind the next collar is revealed after each trial; the estimates hold
for all prescriptions, so a recursion of the largest variation suffices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

/-- Influence of everything behind a matched collar. S is prescribed and A is free, B holds the
free sites behind and all prescriptions which may differ. P2:L5780–5785, L5938–5944, L6089. -/
def GapMixedInfluence.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ A B S Q : v.Sites, Disjoint A B → Disjoint A S → A ∪ B ∪ S = Finset.univ → Q ⊆ A →
      ∀ q q' : v.Array, (∀ x ∈ S, x ∉ B → q x = q' x) →
        Bg.tv (marginal (v.given S q) Q) (marginal (v.given S q') Q) ≤
          ENNReal.ofReal (1 - Real.exp (-interaction C c A B))

/-- Successive reveals: the lower bounds of the common masses multiply. P2:L6074–6083. -/
def GapMatchProduct.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ (m : ℕ) (S : v.Sites) (T : ℕ → v.Sites) (a : ℕ → ℝ),
      (∀ i < m, 0 ≤ a i ∧ a i ≤ 1 ∧ Disjoint S (T i)) →
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (T i) (T j)) →
      ∀ q q' : v.Array,
        (∀ i < m, ∀ z z' : v.Array, (∀ x ∈ S, z x = q x) → (∀ x ∈ S, z' x = q' x) →
          (∀ j < i, ∀ x ∈ T j, z x = z' x) →
          Bg.tv (marginal (v.given (S ∪ (Finset.range i).biUnion T) z) (T i))
            (marginal (v.given (S ∪ (Finset.range i).biUnion T) z') (T i)) ≤
              ENNReal.ofReal (1 - a i)) →
        Bg.tv (marginal (v.given S q) ((Finset.range m).biUnion T))
          (marginal (v.given S q') ((Finset.range m).biUnion T)) ≤
            ENNReal.ofReal (1 - ∏ i ∈ Finset.range m, a i)

/-- Repeated trials along growing prescribed sets. In a trial from S a set T of the next
prescribed set S' is matched with probability at least p, and after a match the laws on Q are
within δ. The next set may depend on both assignments. P2:L5933–5949, L6095–6097. -/
def GapTrialRecursion.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ (m : ℕ) (front : ℕ → v.Sites → Prop) (E Q : v.Sites) (p δ : ℝ),
      0 ≤ p → p ≤ 1 → 0 ≤ δ →
      (∀ i < m, ∀ S, front i S → E ⊆ S ∧
        ∀ q q' : v.Array, (∀ x ∈ E, q x = q' x) →
          ∃ S' T : v.Sites, front (i+1) S' ∧ S ⊆ S' ∧ T ⊆ S' ∧
            Bg.tv (marginal (v.given S q) T) (marginal (v.given S q') T) ≤
              ENNReal.ofReal (1-p) ∧
            ∀ z z' : v.Array, (∀ x ∈ S, z x = q x) → (∀ x ∈ S, z' x = q' x) →
              (∀ x ∈ T, z x = z' x) →
              Bg.tv (marginal (v.given S' z) Q) (marginal (v.given S' z') Q) ≤
                ENNReal.ofReal δ) →
      ∀ S, front 0 S → ∀ q q' : v.Array, (∀ x ∈ E, q x = q' x) →
        Bg.tv (marginal (v.given S q) Q) (marginal (v.given S q') Q) ≤
          ENNReal.ofReal ((1-p)^m + δ)

/-- Small relative entropy gives a common mass. P2:L5937–5944. -/
def GapEntropyMatch.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ S S' T : v.Sites, Disjoint S T → Disjoint S' T → ∀ q q' : v.Array, ∀ e : ℝ, 0 ≤ e →
      entropy (marginal (v.given S q) T) (marginal (v.given S' q') T) ≤ ENNReal.ofReal e →
      Bg.tv (marginal (v.given S q) T) (marginal (v.given S' q') T) ≤
        ENNReal.ofReal (1 - Real.exp (-e)/2)

/-- Entropy chain rule across a revealed set Y which separates A from the prescriptions in B.
P2:L5970–5973. -/
def GapEntropyAcross.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ A B Y P Z : v.Sites, Disjoint A B → Disjoint A Y → Disjoint B Y →
      A ∪ B ∪ Y = Finset.univ → P ⊆ B → Z ⊆ A ∪ Y → ∀ q : v.Array,
        entropy (marginal (v.given P q) Z) (marginal v.law Z) ≤
          entropy (marginal (v.given P q) Y) (marginal v.law Y) +
            ENNReal.ofReal (interaction C c A B)

/-- Successive comparison with a product along parallel windows. P2:L6003–6009. -/
def GapParallelProduct.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c → v.parallel C c →
    ∀ (m : ℕ) (W : ℕ → v.Sites) (o : Site v.w v.w) (l t : ℕ), 1 ≤ l → l ≤ v.w → 1 ≤ t →
      (∀ i < m, W i ⊆ square o l) →
      (∀ i < m, Disjoint (W i) ((Finset.Ico (i+1) m).biUnion W) ∧
        CountBandsSeparated t (W i) ((Finset.Ico (i+1) m).biUnion W)) →
      ∀ A : ∀ i, Set (W i → X), (∀ i, MeasurableSet (A i)) →
        v.law {q | ∀ i < m, (fun x : W i => q x) ∈ A i} ≤
          (∏ i ∈ Finset.range m, v.law {q | (fun x : W i => q x) ∈ A i}) +
            ENNReal.ofReal (m*(C*(2+(l:ℝ))^2*Real.exp (-c*t)))

/-- Jensen's inequality for a factorised cut. The corner factor cancels, and each piece costs
twice its log density bound times the variation from a product. The first law enters twice.
P2:L5869–5885. -/
def GapCutJensen.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ (m : ℕ) (Y U₀ : Fin m → v.Sites) (V U : v.Sites),
      let Yall := V ∪ Finset.univ.biUnion Y
      Disjoint Yall U → (∀ i, U₀ i ⊆ U ∧ Disjoint V (Y i)) →
      (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) →
      ∀ err : ℝ,
      (∀ z : v.Array, |Real.log (v.conditionalDensity Yall U z /
        (v.density V z * ∏ i, v.conditionalDensity (Y i) (U₀ i) z))| ≤ err) →
      ∀ P P' : v.Sites, P ⊆ U → P' ⊆ U → ∀ q q' : v.Array,
        let e := fun (S : v.Sites) (z : v.Array) (i : Fin m) =>
          (Bg.tv (marginal (v.given S z) (Y i ∪ U₀ i)) (marginal v.law (Y i ∪ U₀ i))).toReal
        entropy (marginal (v.given P q) Yall) (marginal (v.given P' q') Yall) ≤
          ENNReal.ofReal (2*err + ∑ i, 2*C*(Y i).card*
            (2*e P q i + e P' q' i + (jointTV v.law (Y i) (U₀ i)).toReal))

/-- Local errors in the free set Z, from the selected squares inside Z. P2:L5879–5884. -/
def GapLocalSum.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (F : Family X),
    F.regular → F.selected → ∀ u : ℕ, ∀ ε > (0 : ℝ), ∃ h : ℕ, 1 ≤ h ∧
      ∀ j, let v := F j
      2*h ≤ v.w → ∀ Z P : v.Sites, Disjoint Z P → ∀ q : v.Array,
        (∑ x ∈ Z.filter (fun x => Compact.ball x h ⊆ Z),
          (Bg.tv (marginal (v.given P q) (Compact.neighbourhood {x} u))
            (marginal v.law (Compact.neighbourhood {x} u))).toReal) ≤ ε*Z.card

/-- One pair of good rings: an event Z between the rings which is rare for the law stays rare
under the prescriptions. P2:L6012–6022. The factorisation premise is that of GapGoodRing, and
its constant is used here. -/
def GapRareStep.Stmt : Prop :=
  ∀ C c D : ℝ, 0 < C → 0 < c → 0 < D → ∃ C₀ > (0 : ℝ),
    ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (v : VertexLaw X),
      v.increments C c → ∀ k : ℕ, 1 ≤ k →
    ∀ (Y U₀ : Fin 8 → v.Sites) (V U : v.Sites),
      let Yall := V ∪ Finset.univ.biUnion Y
      Disjoint Yall U → (∀ i, U₀ i ⊆ U) →
      (∀ z : v.Array, |Real.log (v.conditionalDensity Yall U z /
        (v.density V z*∏ i, v.conditionalDensity (Y i) (U₀ i) z))| ≤ D*k) →
      ∀ A B : v.Sites, Disjoint A B → Disjoint A Yall → Disjoint B Yall →
        A ∪ B ∪ Yall = Finset.univ → interaction C c A B ≤ 1 →
      ∀ P : v.Sites, P ⊆ U → P ⊆ B → ∀ q : v.Array, ∀ Z : v.Sites, Z ⊆ A →
      ∀ E : Set (Z → X), MeasurableSet E →
        (v.given P q {z | (fun x : Z => z x) ∈ E ∧
          ∀ i, ¬v.badSide (Y i) (U₀ i) z})^2 ≤
            ENNReal.ofReal (Real.exp (1+C₀*k)) * marginal v.law Z E

/-- Variance bound on the free set A with one constant for all exteriors. P2:L6137–6142. -/
def Gap.VertexLaw.freeVariance {X : Type*} [MeasurableSpace X] (v : VertexLaw X) (A : v.Sites)
    (K : ℝ) : Prop :=
  ∀ q : v.Array, ∀ f : v.Array → ℝ, MemLp f 2 (v.given (Finset.univ \ A) q) →
    variance f (v.given (Finset.univ \ A) q) ≤
      K*∑ z ∈ A, v.siteVariance (v.given (Finset.univ \ A) q) f z

/-- Bounded density on finitely many sites. P2:L6143–6149. -/
def GapBaseVariance.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ A : v.Sites, v.freeVariance A (Real.exp (2*C*A.card))

/-- Single-site variances are restored by averaging over the sites off a smaller free set D.
P2:L6151–6153. -/
def GapSiteTower.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ A D : v.Sites, D ⊆ A → ∀ q : v.Array,
      let μ := v.given (Finset.univ \ A) q
      ∀ f : v.Array → ℝ, MemLp f 2 μ →
        (∀ᵐ y ∂μ, MemLp f 2 (v.given (Finset.univ \ D) y)) ∧
        Integrable (fun y => variance f (v.given (Finset.univ \ D) y)) μ ∧
        ∀ z ∈ D, Integrable (fun y => v.siteVariance (v.given (Finset.univ \ D) y) f z) μ ∧
          ∫ y, v.siteVariance (v.given (Finset.univ \ D) y) f z ∂μ = v.siteVariance μ f z

/-- One split: weak influence between P and Q bounds the variance by the two conditional
variances. The fibre L¹ norm is twice the variation. P2:L6117–6135. -/
def GapSplitVariance.Stmt : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (v : VertexLaw X) (C c : ℝ),
    0 < C → 0 < c → v.increments C c →
    ∀ A P Q : v.Sites, P ⊆ A → Q ⊆ A → Disjoint P Q → ∀ q : v.Array, ∀ ε : ℝ, 0 ≤ ε →
      (∀ z z' : v.Array, (∀ x ∉ A, z x = z' x) →
        Bg.tv (marginal (v.given (Finset.univ \ A ∪ P) z) Q)
          (marginal (v.given (Finset.univ \ A ∪ P) z') Q) ≤ ENNReal.ofReal ε ∧
        Bg.tv (marginal (v.given (Finset.univ \ A ∪ Q) z) P)
          (marginal (v.given (Finset.univ \ A ∪ Q) z') P) ≤ ENNReal.ofReal ε) →
      let μ := v.given (Finset.univ \ A) q
      ∀ f : v.Array → ℝ, MemLp f 2 μ →
        (1-2*ε)*variance f μ ≤ ∫ y, (variance f (v.given (Finset.univ \ (A \ P)) y) +
          variance f (v.given (Finset.univ \ (A \ Q)) y)) ∂μ

end SigmaModel
