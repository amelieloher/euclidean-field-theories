module

public import SigmaModel.Defs.Exp.Regular

/-!
# The results of Section 5 (paper, L1300-L1754)

* `SelectionsLocal`, `ProductIdentity`: p.exp.product. The output density is a volume factor times
  the gas of selections, and the integrals separate over components.
* `SelectionBound`: l.exp.weights.
* `ExpLog`: p.exp.log. `Statements/Exp/Assembly.lean` derives it from the first three and from the
  polymer facts of `Statements/Exp/Log.lean`.

All families are real or complex. The tori are arbitrary; the plane is the torus without periods.
The identities are at every output `V`, on finite tori.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel

/-- The instance suffix of a regular-step estimate (L1306–L1311). -/
def Stepwise (disk : Bool) (n : ℕ)
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop) :
    ℕ → ℝ → StepData → Prop :=
  fun m K X₀ => ∀ (𝕜 : Type) [RCLike 𝕜] (G G' : Type) [AddCommGroup G]
    [AddCommGroup G'] (X : StepOn 𝕜 n G G') (r : ℕ) (δ κ : ℝ), X.toStepData = X₀ →
      X.IsRegular r K δ κ disk → Q m K r δ κ X

/-- Regular steps with prescribed lower threshold, uniformly in the input amplitudes. -/
abbrev ForStepsFrom (L₀ n : ℕ) (Cl : StepClass)
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop) : Prop :=
  UniformlyFrom L₀ n Cl (Stepwise true n Q)

/-- Regular steps at all accuracies with a common lower threshold (L1555–L1559). -/
abbrev ForStepsForAccuracy (n : ℕ) (Cl : StepClass) (Q : ℕ →
    ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop) : Prop :=
  UniformlyForAccuracy n Cl fun A => Stepwise true n (Q A)

/-- A statement about every regular step on tori, for each number `r ≤ 8` of derivatives and all
input amplitudes `δ ≤ g⁴`, `κ ≤ e^{-p^{1/4}}`, with a power `m` and a constant `K = C_L`. -/
def ForSteps (n : ℕ) (Cl : StepClass)
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop) : Prop :=
  Uniformly n Cl (Stepwise false n Q)

/-- The same regular-step estimate on the larger input disk of L6976–L6982. -/
def ForDiskSteps (n : ℕ) (Cl : StepClass)
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      ℕ → ℝ → ℕ → ℝ → ℝ → StepOn 𝕜 n G G' → Prop) : Prop :=
  Uniformly n Cl (Stepwise true n Q)

/-- A disk estimate restricts to the ordinary regular class. -/
theorem ForDiskSteps.forSteps {n Cl Q} (hn : 2 ≤ n) (h : ForDiskSteps n Cl Q) :
    ForSteps n Cl Q :=
  Uniformly.mono hn h fun _ _ _ _ _ h 𝕜 _ G G' _ _ X r δ κ hX hR =>
    h 𝕜 G G' X r δ κ hX hR.widen

/-- **The integrals separate over components** (p.exp.product/local, L1484-L1487, proof
L1500-L1507): supports, anchors, the tests, the factorisation, locality, measurability and
invariance of the weights. Assembled from `SelectionTests`, `WeightSplit`, `WeightLocal` and
`WeightInvariant`. -/
def SelectionsLocal.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun _ _ _ _ _ X => X.selections.IsLocal X.T' X.u'

/-- **The output density** (p.exp.product/identity, L1479-L1483 with (e.exp.volume), proof
L1489-L1499), at every output `V`. The volume factor is that of `densityForm` at level `i + 1`, with
the threshold `u'`, at the old strength `b`, with `vol' = X.volOut vol`. The input density is
`densityForm` with the families `F, K` of the step; it is bounded and measurable, so the integral
converges. Assembled from `MarkExpansion`, `ExponentIdentity`, `FreeIntegral`, `OpenedProduct`. -/
def ProductIdentity.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass), 3 ≤ n → Cl.IsValid →
    ForDiskSteps n Cl fun {𝕜} _ {G G'} _ _ _ _ _ _ _ X => ∀ [Fintype G] [Fintype G'] (vol : 𝕜)
      (V : Config G' n),
      X.g.observe X.T X.T' X.b
          (X.T.densityForm X.S X.lvl X.sym X.b X.u X.poly vol X.F X.K) V =
        ((Real.exp (-X.b * X.T'.energy X.S (X.lvl + 1) X.u' V) : ℝ) : 𝕜) *
          NormedSpace.exp (X.volOut n vol * Fintype.card G') * X.selections.gas X.T' X.u' V

open Classical in
/-- The site norms of l.exp.weights (L1547-L1552) at the exponent `s`: ordinary factors of orders
two, four and at least six; exceptional factors with `e^{√p}` for each output mark; and the old
smooth errors, whose bound is proportional to `δ` (used at L6978-L6990). -/
structure StepOn.HasSiteBounds {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] (X : StepOn 𝕜 n G G') (m A : ℕ) (K s δ : ℝ)
    (a : StepLabel G G' → ℝ) : Prop where
  /-- order two -/
  two : SiteLe X.T' X.M' s X.supp (fun l => if ¬ l.IsExceptional ∧ l.order = 2 then a l else 0)
    (K * X.big ^ m * X.eps ^ 2)
  /-- order four -/
  four : SiteLe X.T' X.M' s X.supp (fun l => if ¬ l.IsExceptional ∧ l.order = 4 then a l else 0)
    (K * X.big ^ m * X.eps ^ 4)
  /-- order at least six -/
  six : SiteLe X.T' X.M' s X.supp (fun l => if ¬ l.IsExceptional ∧ 6 ≤ l.order then a l else 0)
    (K * X.big ^ m * X.eps ^ 6)
  /-- exceptional factors -/
  exceptional : SiteLe X.T' X.M' s X.supp
    (fun l => if l.IsExceptional then Real.exp (l.outs.card * √X.p) * a l else 0) (K * X.eps ^ A)
  /-- powers of the old smooth errors -/
  smooth : ∀ r : Fin 3, SiteLe X.T' X.M' s X.supp
    (fun l => if ∃ o P, l = .term .smooth o P r then a l else 0) (K * X.big ^ m * δ ^ ((r : ℕ) + 1))

/-- **Bounds for connected selections** (l.exp.weights, L1539-L1552). For every exponent `s` and
every power `A`, with a lower threshold for `L` common to all powers, there are bounds `a`
with `Selections.HasBounds`
(values for selections with output marks, `r` derivatives on the extension for the others) and with
the site norms. A common bound over patterns is not needed, since every mark is a label. Assembled
from `SelectionIntegral`, the bounds of the kinds of terms, `OldLabels`, `SingleLabels`. -/
def SelectionBound.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    ForStepsForAccuracy n Cl fun A {_} _ {_ _} _ _ m K r δ _ X =>
      ∃ a, X.selections.HasBounds X.T' X.u' r X.M' K X.big m a ∧ X.HasSiteBounds m A K s δ a

/-- Bounds and pointwise density identity at a single step (p.exp.log, L1686–L1694). -/
def StepOn.HasExpLog {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
    [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : ℝ) (m : ℕ) (K : ℝ) (r : ℕ) : Prop :=
  X.smoothOut.IsRegular X.T' r X.M' X.u' s (X.eps ^ (1 / 4 : ℝ)) ∧
  X.highOut.IsRegular X.T' r X.M' X.u' s (K * X.eps ^ 6 * X.big ^ m) ∧
  (∀ o P E V, X.smoothOut o P E V = X.lowOut o P E V + X.highOut o P E V) ∧
  X.coverOut.IsRegular X.T' X.M' X.u' s (X.eps ^ (1 / 4 : ℝ) * Real.exp (-√X.p)) ∧
  ∀ [Fintype G] [Fintype G'] (vol : 𝕜) (V : Config G' n),
    X.g.observe X.T X.T' X.b
        (X.T.densityForm X.S X.lvl X.sym X.b X.u X.poly vol X.F X.K) V =
      X.T'.densityForm X.S (X.lvl + 1) X.sym X.b X.u' 0
        (X.volOut n vol) X.smoothOut X.coverOut V

/-- **The logarithm and the signed cover** (p.exp.log, L1686-L1694). For every output exponent `s`,
fixed before `L`: the bounds `g^{1/4}` of the smooth terms, `C_L g⁶ X_*^C` of their part with an
exception or of order at least six, `g^{1/4} e^{-√p}` of the signed cover, in the sense of the class
of `Defs/Obs/Class.lean`; and the identity of densities at every output. The polynomials of the
output are zero and its strength is still `b`. The order of the constants is that of `Uniformly`;
the powers do not depend on `P_cut, D_log`. -/
def ExpLogDisk.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    ForDiskSteps n Cl fun m K r _ _ X => X.HasExpLog s m K r

/-- p.exp.log (L1686–L1694) on the ordinary class used by Section 6. -/
def ExpLog.Stmt : Prop :=
  ∀ (n : ℕ) (Cl : StepClass) (s : ℝ), 3 ≤ n → Cl.IsValid → 0 ≤ s →
    ForSteps n Cl fun m K r _ _ X => X.HasExpLog s m K r

end SigmaModel

