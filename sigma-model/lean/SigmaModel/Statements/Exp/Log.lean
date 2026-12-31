module

public import SigmaModel.Defs.Exp.Selections

/-!
# The logarithm and the signed cover (paper, L1678-L1753)

p.exp.log for an abstract list of factors (`Selections`). The labels, supports and weights are
arbitrary; the hypotheses are `Selections.IsLocal` (p.exp.product/local) and `Selections.HasBounds`
(l.exp.weights). The free multipliers `t` record orders (L1722-L1737); Section 16 uses others
(L6984).

Order of the constants: the exponent `s`, then the larger exponent `s₁`, then the power `m` of the
bounds of l.exp.weights and the number `r` of derivatives, then the constant `C` and the power `N`,
all fixed before `L`. The exponent `s₁` does not depend on `m`, because one unit of the exponent
absorbs every power of the load. This order is necessary: the power `m` in l.exp.weights may depend
on the exponent used there. The smallness condition is satisfiable: `ε` is the site norm of the
factors and `Q = C_L`.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

open Bg.Polymer

/-- **Products of bounds over connected families** (u.s45.joining, L1703-L1711), for finite sets and
for ordered tuples with repetitions, the divisor `(j+1)!` and the number of spanning trees. The
factor `(∑ load)^m` is absorbed. The sums are over finite sets of families, so the plane is
included. Uses `Bg.TreeJoining`, `LoadSize`, `LoadUnion`. -/
def Joining.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ s₁ : ℝ, s ≤ s₁ ∧ ∀ m : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (G' Λ : Type) [AddCommGroup G'] (T' : Periods G') (M' : ℕ) (supp : Λ → Finset G')
      (a : Λ → ℝ) (ε : ℝ), 1 ≤ M' → (∀ l, (supp l).Nonempty) → (∀ l, 0 ≤ a l) →
      SiteLe T' M' s₁ supp a ε → C * (M' : ℝ) ^ 2 * ε ≤ 1 →
      (∀ (y : G') (Y : Finset (Finset Λ)),
        (∀ D ∈ Y, connected supp D ∧ y ∈ supportUnion supp D) →
          ∑ D ∈ Y, Real.exp (s * T'.load M' (supportUnion supp D)) *
            (∑ l ∈ D, (T'.load M' (supp l) : ℝ)) ^ m * ∏ l ∈ D, a l ≤ C * ε) ∧
      ∀ (y : G') (Y : Finset (Tuple Λ)),
        (∀ c ∈ Y, (tupleGraph supp c).Connected ∧ y ∈ tupleSupport supp c) →
          ∑ c ∈ Y, Real.exp (s * T'.load M' (tupleSupport supp c)) *
            (∑ i, (T'.load M' (supp (c.2 i)) : ℝ)) ^ m * factorialWeight c *
              |(ursell (tupleGraph supp c) : ℝ)| * ∏ i, a (c.2 i) ≤ C * ε

/-- Connected sets (u.s45.joining, L1703–L1711). The load power spends part of a fixed
exponential slack. Uses `Bg.TreeJoining`, `LoadSize` and `LoadUnion`. -/
def JoinSets.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ s₁ : ℝ, s ≤ s₁ ∧ ∀ m : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (G' Λ : Type) [AddCommGroup G'] (T' : Periods G') (M' : ℕ) (supp : Λ → Finset G')
      (a : Λ → ℝ) (ε : ℝ), 1 ≤ M' → (∀ l, (supp l).Nonempty) → (∀ l, 0 ≤ a l) →
      SiteLe T' M' s₁ supp a ε → C * (M' : ℝ) ^ 2 * ε ≤ 1 →
      ∀ (y : G') (Y : Finset (Finset Λ)),
        (∀ D ∈ Y, connected supp D ∧ y ∈ supportUnion supp D) →
          ∑ D ∈ Y, Real.exp (s * T'.load M' (supportUnion supp D)) *
            (∑ l ∈ D, (T'.load M' (supp l) : ℝ)) ^ m * ∏ l ∈ D, a l ≤ C * ε

/-- Connected ordered tuples (u.s45.joining, L1703–L1712), with repetitions and the Ursell
tree bound. Uses `Bg.UrsellTree` and `Bg.TreeJoining`. -/
def JoinTuples.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ s₁ : ℝ, s ≤ s₁ ∧ ∀ m : ℕ, ∃ C : ℝ, 1 ≤ C ∧
    ∀ (G' Λ : Type) [AddCommGroup G'] (T' : Periods G') (M' : ℕ) (supp : Λ → Finset G')
      (a : Λ → ℝ) (ε : ℝ), 1 ≤ M' → (∀ l, (supp l).Nonempty) → (∀ l, 0 ≤ a l) →
      SiteLe T' M' s₁ supp a ε → C * (M' : ℝ) ^ 2 * ε ≤ 1 →
      ∀ (y : G') (Y : Finset (Tuple Λ)),
        (∀ c ∈ Y, (tupleGraph supp c).Connected ∧ y ∈ tupleSupport supp c) →
          ∑ c ∈ Y, Real.exp (s * T'.load M' (tupleSupport supp c)) *
            (∑ i, (T'.load M' (supp (c.2 i)) : ℝ)) ^ m * factorialWeight c *
              |(ursell (tupleGraph supp c) : ℝ)| * ∏ i, a (c.2 i) ≤ C * ε

open Classical in
/-- **The selections are a gas of components** (L1521, L1714): the sum over admissible selections is
the sum over families of connected selections with disjoint supports. `Bg.ConnectedSelections` with
the tests of `Selections`. -/
def ComponentGas.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' Λ : Type) [AddCommGroup G'] [Fintype G'] [Fintype Λ]
    (S : Selections 𝕜 n G' Λ) (T' : Periods G') (u' : ℝ), S.IsLocal T' u' → ∀ V : Config G' n,
      S.gas T' u' V = ∑ Γ ∈ (Finset.univ : Finset (Finset (Finset Λ))).filter fun Γ =>
        pairwiseDisjoint S.support Γ ∧ (∀ C ∈ Γ, connected S.supp C ∧ S.valid C) ∧
          Γ.biUnion S.outsOf = Finset.univ.filter fun f => u' < ‖T'.diff V f‖,
        ∏ C ∈ Γ, S.member T' u' C V

open Classical in
/-- Background gas with forbidden sites (p.exp.log/identity, L1680–L1693, L1712–L1719, L1739).
Exclude all selections meeting `B` before forming tuples. Absolute tuple convergence permits
grouping by support since a tuple avoids `B` exactly when its union does. Uses `Bg.MayerUrsell`
and `LogTupleBounds`. -/
def BackgroundGasIdentity.Stmt : Prop :=
  ∃ s₁ : ℝ, 0 ≤ s₁ ∧ ∀ r m : ℕ, ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' Λ : Type) [AddCommGroup G'] [Fintype G'] [Fintype Λ]
      (S : Selections 𝕜 n G' Λ) (T' : Periods G') (u' : ℝ) (M' : ℕ) (Q X ε : ℝ) (a : Λ → ℝ),
      S.IsLocal T' u' → 0 < u' → 1 ≤ M' → (M' : ℝ) ≤ X → 1 ≤ Q → S.HasBounds T' u' r M' Q X m a →
        SiteLe T' M' s₁ S.supp a ε → C * Q * X ^ N * ε ≤ 1 →
        ∀ (B : Finset G') (V : Config G' n),
          (∑ Γ ∈ (Finset.univ : Finset (Finset (Finset Λ))).filter (fun Γ =>
            pairwiseDisjoint S.support Γ ∧ ∀ C ∈ Γ, S.IsBase C ∧ Disjoint (S.support C) B),
            ∏ C ∈ Γ, S.member T' u' C V) =
          NormedSpace.exp (-∑ o, ∑ P, ∑ E, if Disjoint P B ∧ T'.Short u' E V then
            S.smoothOut T' u' o P E V else 0)

open Classical in
/-- **The exponential identity** (p.exp.log/identity, L1686-L1689, proof L1701-L1719), at every
output `V`, on a finite torus: the smooth terms enter with their masks. All sums over tuples
converge absolutely by `LogTupleBounds`. Uses `ComponentGas`,
`BackgroundGasIdentity`, `Bg.GasResummation` and `Bg.CoverRegroup`. -/
def LogIdentity.Stmt : Prop :=
  ∃ s₁ : ℝ, 0 ≤ s₁ ∧ ∀ r m : ℕ, ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' Λ : Type) [AddCommGroup G'] [Fintype G'] [Fintype Λ]
      (S : Selections 𝕜 n G' Λ) (T' : Periods G') (u' : ℝ) (M' : ℕ) (Q X ε : ℝ) (a : Λ → ℝ),
      S.IsLocal T' u' → 0 < u' → 1 ≤ M' → (M' : ℝ) ≤ X → 1 ≤ Q → S.HasBounds T' u' r M' Q X m a →
        SiteLe T' M' s₁ S.supp a ε → C * Q * X ^ N * ε ≤ 1 → ∀ V : Config G' n,
          S.gas T' u' V = NormedSpace.exp (-∑ o, ∑ P, ∑ E,
            if T'.Short u' E V then S.smoothOut T' u' o P E V else 0) *
              T'.coverSum (S.coverOut T' u') u' V

/-- Smallness hypotheses shared by the log estimates (L1721–L1739). The load exponent
is fixed before the derivative order and polynomial power. -/
def LogEstimate (s : ℝ)
    (P : ∀ {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G' Λ : Type} [AddCommGroup G'],
      Selections 𝕜 n G' Λ → Periods G' → ℝ → ℕ → ℕ → ℝ → (Λ → ℝ) → Prop) : Prop :=
  ∃ s₁ : ℝ, s ≤ s₁ ∧ ∀ r m : ℕ, ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' Λ : Type) [AddCommGroup G'] [Countable Λ]
      (S : Selections 𝕜 n G' Λ) (T' : Periods G') (u' : ℝ) (M' : ℕ) (Q X ε : ℝ) (a t : Λ → ℝ),
      S.IsLocal T' u' → 0 < u' → 1 ≤ M' → (M' : ℝ) ≤ X → 1 ≤ Q → S.HasBounds T' u' r M' Q X m a →
        (∀ l, 1 ≤ t l) → SiteLe T' M' s₁ S.supp (fun l => t l * a l) ε → 0 ≤ ε →
          C * Q * X ^ N * ε ≤ 1 → P S T' u' r M' (C * Q * X ^ N * ε) t

/-- Absolute background series (p.exp.log/bounds, L1729–L1739, L7064).
`Joining` supplies a uniform envelope for each ungrouped rotation jet, with a factor two
per tuple entry, counting repetitions. The test of the key is the smooth domain. -/
def LogTupleBounds.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    LogEstimate s fun {_} _ {n} {G' Λ} _ S T' u' r M' B _ =>
      ∃ N : G' → Tuple (Finset Λ) → ℝ,
        (∀ o c, 0 ≤ N o c) ∧
        (∀ sel o P E c, T'.JetLe r u' o E (S.smoothSummand T' sel o P E c) (N o c)) ∧
        (∀ o (Y : Finset (Tuple (Finset Λ))),
          ∑ c ∈ Y, Real.exp (s * T'.load M' (S.tupleSupp c)) * 2 ^ (c.1 + 1) * N o c ≤ B) ∧
        (∀ sel o P E V, (∀ f ∈ E, ‖T'.diff V f‖ < 4 * u') →
          Summable fun c => ‖S.smoothSummand T' sel o P E c V‖) ∧
        ∀ sel o P E V, (∀ f ∈ E, ‖T'.diff V f‖ < 4 * u') →
          ∀ j ≤ r, ∀ A : Fin j → G' → Skew n,
            Summable fun c =>
              ‖iteratedFDeriv ℝ j
                (fun v : Fin j → ℝ => S.smoothSummand T' sel o P E c (rotateSpins A v V))
                0 (fun i => Pi.single i 1)‖

/-- Absolute signed cover series (p.exp.log/bounds, L1729–L1739, L7064).
`LogTupleBounds` bounds the corrections and `Joining` bounds their joins with marked
selections, with a factor two per item at this join. -/
def LogJoinBounds.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    LogEstimate s fun {_} _ {_} {G' Λ} _ S T' u' _ M' B _ =>
      ∃ N : Finset (Selections.CorrKey G' ⊕ Finset Λ) → ℝ,
        (∀ D, 0 ≤ N D) ∧
        (∀ P J D V, ‖S.coverSummand T' u' P J D V‖ ≤ N D) ∧
        SiteLe T' M' s (supportUnion S.joinSupp) (fun D => 2 ^ D.card * N D) B ∧
        ∀ P J V, Summable fun D => ‖S.coverSummand T' u' P J D V‖

/-- Regularity and bounds of the grouped smooth series (p.exp.log/bounds, L1690–L1694,
L1729–L1741). Uses `LogTupleBounds` and removes the multipliers `t` after summing. -/
def LogSmoothBounds.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    LogEstimate s fun {_} _ {_} {_ Λ} _ S T' u' r M' B t =>
        (∀ (sel : Tuple (Finset Λ) → Prop) (θ : ℝ), 0 < θ →
          (∀ c, (∀ i, S.IsBase (c.2 i)) → sel c → θ ≤ ∏ i, ∏ l ∈ c.2 i, t l) →
            (S.smoothPart T' u' sel).IsRegular T' r M' u' s (B / θ))

/-- Regularity and bounds of the grouped signed cover (p.exp.log/bounds, L1690–L1694,
L1729–L1741). Uses `LogJoinBounds`; a marked member supplies the multiplier. -/
def LogCoverBounds.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    LogEstimate s fun {_} _ {_} {_ _} _ S T' u' _ M' B t =>
        (∀ θ : ℝ, 0 < θ → (∀ C, S.IsMember C → θ ≤ ∏ l ∈ C, t l) →
          (S.coverOut T' u').IsRegular T' M' u' s (B / θ))

/-- The bounds and the low/high split (p.exp.log/bounds, L1690–L1694, L1721–L1741).
Assembled from `LogSmoothBounds`, `LogCoverBounds` and `LogTupleBounds`. -/
def LogBounds.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    LogEstimate s fun {_} _ {_} {_ Λ} _ S T' u' r M' B t =>
        (∀ (sel : Tuple (Finset Λ) → Prop) (θ : ℝ), 0 < θ →
          (∀ c, (∀ i, S.IsBase (c.2 i)) → sel c → θ ≤ ∏ i, ∏ l ∈ c.2 i, t l) →
            (S.smoothPart T' u' sel).IsRegular T' r M' u' s (B / θ)) ∧
        (∀ θ : ℝ, 0 < θ → (∀ C, S.IsMember C → θ ≤ ∏ l ∈ C, t l) →
          (S.coverOut T' u').IsRegular T' M' u' s (B / θ)) ∧
        ∀ o P E V, S.smoothOut T' u' o P E V = S.lowOut T' u' o P E V + S.highOut T' u' o P E V


open Classical in
/-- **The terms of low order** (used at L2008-L2024): if all orders are at least two, the part of
total order below six consists of single labels, of pairs in one selection, and of ordered pairs of
single labels with coefficient `-1/2`. So the pairs enter through covariances. -/
def LowOrder.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' Λ : Type) [AddCommGroup G'] (S : Selections 𝕜 n G' Λ)
    (T' : Periods G') (u' : ℝ), S.IsLocal T' u' → (∀ l, 2 ≤ S.order l) →
    ∀ (o : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n),
      {l | S.supp l ⊆ P}.Finite → (∀ f ∈ E, ‖T'.diff V f‖ < 4 * u') →
      -S.lowOut T' u' o P E V =
        (∑' l, if S.order l < 6 ∧ S.IsBase {l} ∧ S.supp l = P ∧ T'.bondsIn (S.supp l) = E then
          (S.anchor l o : 𝕜) * S.weight {l} V else 0) +
        2⁻¹ * ∑' p : Λ × Λ, if S.order p.1 + S.order p.2 < 6 ∧ S.supp p.1 ∪ S.supp p.2 = P ∧
            T'.bondsIn (S.supp p.1) ∪ T'.bondsIn (S.supp p.2) = E ∧
              ¬ Disjoint (S.supp p.1) (S.supp p.2) then
          (((S.anchor p.1 o + S.anchor p.2 o) / 2 : ℝ) : 𝕜) *
            ((if p.1 ≠ p.2 ∧ S.IsBase {p.1, p.2} then S.weight {p.1, p.2} V else 0) -
              if S.IsBase {p.1} ∧ S.IsBase {p.2} then S.weight {p.1} V * S.weight {p.2} V else 0)
          else 0

/-- **Changes of exponents in the cover** (p.exp.log/changes, L1694-L1696, proof L1741-L1750; used
for the masks at L2006, L2137, L7028). If every `D_λ` vanishes unless its support contains a long
bond, the factor `exp(∑ D_λ)` can be moved into the cover, and its bound is preserved up to a
constant. The identity holds on finite tori, the bound also on the plane. Uses `Joining`,
`Bg.GasResummation`, `Bg.CoverRegroup`. -/
def CoverChanges.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ s₁ C : ℝ, s ≤ s₁ ∧ 1 ≤ C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' I : Type) [AddCommGroup G'] [Countable I] (T' : Periods G')
      (u' : ℝ) (M' : ℕ) (K : WeightFamily 𝕜 n G') (κ ε : ℝ) (supp : I → Finset G')
      (D : I → Config G' n → 𝕜) (d : I → ℝ), 0 < u' → 1 ≤ M' → K.IsRegular T' M' u' s₁ κ →
      C * (M' : ℝ) ^ 2 * κ ≤ 1 → C * (M' : ℝ) ^ 2 * ε ≤ 1 → (∀ l, (supp l).Nonempty) →
      (∀ l, T'.Connected (supp l)) → (∀ l, Measurable (D l)) →
      (∀ l, DependsOn (D l) (supp l : Set G')) →
      (∀ l (h : Amb n ≃ₗᵢ[ℝ] Amb n) V, D l (rotConfig h V) = D l V) →
      (∀ l V, D l V ≠ 0 → ∃ f ∈ T'.bondsIn (supp l), u' < ‖T'.diff V f‖) →
      (∀ l V, ‖D l V‖ ≤ d l) → SiteLe T' M' s₁ supp d ε →
        (joinCover K supp D).IsRegular T' M' u' s (C * κ) ∧
        ∀ [Fintype G'] [Fintype I] (V : Config G' n),
          NormedSpace.exp (∑ l, D l V) * T'.coverSum K u' V = T'.coverSum (joinCover K supp D) u' V

/-- Absolute series behind the cover changes (p.exp.log/changes, L1743–L1748).
The same tree bound supplies an absolute majorant before grouping; only joins containing a marked
member contribute. Uses `Joining` and `Bg.CoverRegroup`. -/
def CoverChangesAbsolute.Stmt : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ s₁ C : ℝ, s ≤ s₁ ∧ 1 ≤ C ∧
    ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (G' I : Type) [AddCommGroup G'] [Countable I] (T' : Periods G')
      (u' : ℝ) (M' : ℕ) (K : WeightFamily 𝕜 n G') (κ ε : ℝ) (supp : I → Finset G')
      (D : I → Config G' n → 𝕜) (d : I → ℝ), 0 < u' → 1 ≤ M' → K.IsRegular T' M' u' s₁ κ →
      C * (M' : ℝ) ^ 2 * κ ≤ 1 → C * (M' : ℝ) ^ 2 * ε ≤ 1 → (∀ l, (supp l).Nonempty) →
      (∀ l, T'.Connected (supp l)) → (∀ l, Measurable (D l)) →
      (∀ l, DependsOn (D l) (supp l : Set G')) →
      (∀ l (h : Amb n ≃ₗᵢ[ℝ] Amb n) V, D l (rotConfig h V) = D l V) →
      (∀ l V, D l V ≠ 0 → ∃ f ∈ T'.bondsIn (supp l), u' < ‖T'.diff V f‖) →
      (∀ l V, ‖D l V‖ ≤ d l) → SiteLe T' M' s₁ supp d ε →

        ∃ N : Finset (I ⊕ Selections.CorrKey G') → ℝ,
          (∀ E, 0 ≤ N E) ∧
          (∀ P J E V, ‖joinCoverSummand K supp D P J E V‖ ≤ N E) ∧
          SiteLe T' M' s (supportUnion (Sum.elim supp Prod.fst)) (fun E => 2 ^ E.card * N E)
            (C * κ) ∧
          ∀ P J V, Summable fun E => ‖joinCoverSummand K supp D P J E V‖

end SigmaModel

