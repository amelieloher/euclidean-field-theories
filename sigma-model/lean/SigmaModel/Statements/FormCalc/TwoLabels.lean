module

public import SigmaModel.Defs.FormCalc.Box
public import SigmaModel.Defs.FormCalc.Labels
public import SigmaModel.Defs.FormCalc.Products
public import SigmaModel.Statements.Bg.Laws.Basic

/-!
# e.cost.ims, u.s1213.inverse, x.s1415.norms, u.s1213.positive

Two labels in separate regions (paper, L4815–L4900, L5895–L5970) and the positivity of moments
(L5527). The steps of Lemma l.cost.labels are: cutoffs in the labels (`CutoffFamily`, e.cost.ims),
dropping the derivatives in the spins off the two regions (`HodgeRestrict`), and the bound for a
product (`TwoRotations`). The product of the two spectral cutoffs at L4842–L4847 is replaced by a
telescoping sum over the radii `u L^{-m}`, in which one label is frozen at every step. The same
proof covers a rotation and a score (`RotationScore`, for l.scr.pair).
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace SigmaModel.FormCalc

/-- (e.cost.ims) for a finite family of cutoffs of the labels, in every positive degree. `κ` bounds
the sum of the squares, `δ` the sum of the squared differences over a bond for fixed other labels,
and `Λ` the bond coefficients at a site. The energy `‖V‖² + ‖δ_wV‖² + ‖d_wV‖²` is `‖P‖²`. For `w =
u/√β` one has `Λ = 4u²`, and `δ = O(u^{-2})` for linear cutoffs at scale `u`. Scale the squared sum
to at most `½` and adjoin the root of the deficit, which is Lipschitz with constant one
(L4827–L4834); then apply `Bg.LocalisationPair` to each member. For a normalised family the sum of
`Bg.LocalisationPair` over the members gives the constant `κ` (L5671–L5680). -/
def CutoffFamily.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ), 2 ≤ n →
    ∀ (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (K : (ι → Amb n) → ℝ) (P : Set ι),
      (∀ x y, c x y = c y x) → ContDiff ℝ ∞ K → (∀ u v, Set.EqOn u v P → K u = K v) →
    ∀ w : ι → ℝ, (∀ x, w x ≠ 0) → ∀ (I : Type) [Fintype I] (Φ : I → (Fin (p + 1) → ι) → ℝ),
      (∀ i (σ : Equiv.Perm (Fin (p + 1))) (l : Fin (p + 1) → ι), Φ i (l ∘ σ) = Φ i l) →
      (∀ i, ∀ x ∈ P, ∀ y ∈ P, ∀ l : Fin p → ι, cutoffDiff (Φ i) x y l = 0) →
    ∀ κ δ Λ : ℝ, 0 ≤ κ → 0 ≤ δ → (∀ l, ∑ i, Φ i l ^ 2 ≤ κ) →
      (∀ x y l, c x y ≠ 0 → ∑ i, cutoffDiff (Φ i) x y l ^ 2 ≤ δ) →
      (∀ x, ∑ y, |β * c x y * (w x * w y)| ≤ Λ) →
    let ν := expLaw (fun u => pairPotential β c g u + K u)
    ∀ V ∈ hodgeGraph 𝕜 ν w p, ∃ Z : I → WithLp 2 (FormSp 𝕜 ν (p + 1) × PairSp 𝕜 ν p),
      (∀ i, Z i ∈ hodgeGraph 𝕜 ν w p ∧ IsLabelMul (Φ i) V.fst (Z i).fst) ∧
      (∑ i, ‖Z i‖ ^ 2 ≤ 2 * κ * ‖V‖ ^ 2 + (p + 1) * δ * Λ * ‖V.fst‖ ^ 2) ∧
      ((∀ l, ∑ i, Φ i l ^ 2 = κ) →
        ∑ i, ‖Z i‖ ^ 2 ≤ κ * ‖V‖ ^ 2 + (p + 1) * δ * Λ / 2 * ‖V.fst‖ ^ 2)

/-- Dropping the derivatives in the spins off `Y` (L4836–L4840, L5924–L5927): for a form with labels
in `Y ⊆ Q` the averaged conditional energy is at most the energy. The mixed terms between labels in
`Y` are the same for both laws. The energy is infinite off the form domain, so the restrictions of a
form in the domain are in the conditional domains almost surely. The conditional energy is
measurable: it is the increasing limit of measurable infima over a countable smooth core (rule M). -/
def HodgeRestrict.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (n p t w : ℕ), 2 ≤ n → ∀ (β : ℝ) (Y Q : Finset (Site t w)), Y ⊆ Q →
    ∀ (η : Config (Site t w) n) (sp : Site t w → ℝ), (∀ x, sp x ≠ 0) →
    ∀ U : Config (Site t w) n → Idx (Site t w) n (p + 1) → 𝕜, Measurable U →
      (∀ q I, (∃ k, (I k).1 ∉ Y) → U q I = 0) →
      MemLp (fun q => arr (boxArr Q U η q)) 2 (condLaw β Q η) →
      IsClass (boxCls β Q U η) (boxArr Q U η) →
      let e := fun q : Config Q n => hodgeEnergy (fun x : Y => sp x) (boxCls β Y U (glue Q q η))
      AEMeasurable e (condLaw β Q η) ∧
        ∫⁻ q, e q ∂condLaw β Q η ≤ hodgeEnergy (fun x : Q => sp x) (boxCls β Q U η)

/-- x.s1415.norms: Cauchy–Schwarz for the dual norms, `|⟨F, V⟩|² ≤ ‖F‖²_{p,h} ℰ_h(V)`, with equality
for the first component of the pair of `F`. The energy is finite exactly on the form domain, which
need not be dense for a law without a density. For averages over an exterior law integrate it
(L5903–L5933). -/
def HodgeNormDual.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι : Type) [Fintype ι] (n p : ℕ) (ν : Measure (Config ι n))
    (w : ι → ℝ) (F : FormSp 𝕜 ν (p + 1)),
    let m := minPair (F := PairSp 𝕜 ν p) (hodgeGraph 𝕜 ν w p) F
    (∀ V, hodgeEnergy w V ≠ ⊤ →
      ENNReal.ofReal (‖⟪F, V⟫_𝕜‖ ^ 2) ≤ ENNReal.ofReal (‖m‖ ^ 2) * hodgeEnergy w V) ∧
    (∀ V ∈ hodgeGraph 𝕜 ν w p, ⟪F, V.fst⟫_𝕜 = ⟪m, V⟫_𝕜) ∧ RCLike.re ⟪F, m.fst⟫_𝕜 = ‖m‖ ^ 2

/-- u.s1213.inverse, two rotations: a finite system of two independent parts, one-forms `φ₁, φ₂` on
the parts, and a two-form with one label in each. With `M_m` the minimum at speed `v L^{-m}`,
`|⟨φ₁ ∧ φ₂, V⟩| ≤ (2(1+L) ∑_{m ≤ N} L^{-m} (M_m M'_m)^{1/2} + L^{-N} ‖φ₁‖ ‖φ₂‖) ℰ(V)^{1/2}`.
Take `v = u/√β` and `u L^{-N} = 1`. Write `φ₁ = Y_m + δ(v_m T_m)`; then
`Y_m - Y_{m-1} = δ(v_{m-1}T_{m-1} - v_m T_m)`, and one adjunction in one variable bounds each term.
-/
def TwoRotations.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι κ₁ κ₂ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] (n : ℕ)
    (s₁ : κ₁ → ι) (s₂ : κ₂ → ι), Function.Injective s₁ → Function.Injective s₂ →
    IsCompl (Set.range s₁) (Set.range s₂) →
    ∀ (U₁ : (κ₁ → Amb n) → ℝ) (U₂ : (κ₂ → Amb n) → ℝ), ContDiff ℝ ∞ U₁ → ContDiff ℝ ∞ U₂ →
    let ν := expLaw fun u : ι → Amb n => U₁ (u ∘ s₁) + U₂ (u ∘ s₂)
    ∀ (φ₁ : FormSp 𝕜 (expLaw U₁) 1) (φ₂ : FormSp 𝕜 (expLaw U₂) 1)
      (W₁ : Config κ₁ n → Idx κ₁ n 1 → 𝕜) (W₂ : Config κ₂ n → Idx κ₂ n 1 → 𝕜),
      IsClass φ₁ W₁ → IsClass φ₂ W₂ →
    ∀ v : ℝ, 0 < v → ∀ V ∈ hodgeGraph 𝕜 ν (fun _ => v) 1,
      (∀ᵐ q ∂ν, ∀ I : Idx ι n 2, ((I 0).1 ∈ Set.range s₁ ↔ (I 1).1 ∈ Set.range s₁) →
        (V.fst : Config ι n → Arr 𝕜 ι n 2) q I = 0) →
    let F : FormSp 𝕜 ν 2 :=
      cls ν fun q => wedgeArr (extendOne s₁ (W₁ (q ∘ s₁))) (extendOne s₂ (W₂ (q ∘ s₂)))
    ∀ (L : ℝ) (N : ℕ), 1 ≤ L →
      IsClass F (fun q => wedgeArr (extendOne s₁ (W₁ (q ∘ s₁))) (extendOne s₂ (W₂ (q ∘ s₂)))) ∧
      ‖⟪F, V.fst⟫_𝕜‖ ≤ (2 * (1 + L) * ∑ m ∈ Finset.range (N + 1), (L ^ m)⁻¹ *
          √(minCost (fun _ => v / L ^ m) φ₁ * minCost (fun _ => v / L ^ m) φ₂) +
        (L ^ N)⁻¹ * (‖φ₁‖ * ‖φ₂‖)) * ‖V‖

/-- u.s1213.inverse, a rotation and a function (for l.scr.pair, L5903–L5960): the same bound for the
product of a one-form on the first part and a function on the second, against a one-form with labels
in the first part. The minimum for the function is `⟨G, (1 + v²L^{-2m} ℒ)⁻¹G⟩`. -/
def RotationScore.Stmt : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (ι κ₁ κ₂ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] (n : ℕ)
    (s₁ : κ₁ → ι) (s₂ : κ₂ → ι), Function.Injective s₁ → Function.Injective s₂ →
    IsCompl (Set.range s₁) (Set.range s₂) →
    ∀ (U₁ : (κ₁ → Amb n) → ℝ) (U₂ : (κ₂ → Amb n) → ℝ), ContDiff ℝ ∞ U₁ → ContDiff ℝ ∞ U₂ →
    let ν := expLaw fun u : ι → Amb n => U₁ (u ∘ s₁) + U₂ (u ∘ s₂)
    ∀ (φ : FormSp 𝕜 (expLaw U₁) 1) (W : Config κ₁ n → Idx κ₁ n 1 → 𝕜) (G : Config κ₂ n → 𝕜),
      IsClass φ W → MemLp G 2 (expLaw U₂) →
    ∀ v : ℝ, 0 < v → ∀ V ∈ hodgeGraph 𝕜 ν (fun _ => v) 0,
      (∀ᵐ q ∂ν, ∀ I : Idx ι n 1, (I 0).1 ∈ Set.range s₂ →
        (V.fst : Config ι n → Arr 𝕜 ι n 1) q I = 0) →
    let F : FormSp 𝕜 ν 1 := cls ν fun q I => G (q ∘ s₂) * extendOne s₁ (W (q ∘ s₁)) (I 0)
    ∀ (L : ℝ) (N : ℕ), 1 ≤ L →
      IsClass F (fun q I => G (q ∘ s₂) * extendOne s₁ (W (q ∘ s₁)) (I 0)) ∧
      ‖⟪F, V.fst⟫_𝕜‖ ≤ (2 * (1 + L) * ∑ m ∈ Finset.range (N + 1), (L ^ m)⁻¹ *
          √(minCost (fun _ => v / L ^ m) φ * minCost (fun _ => v / L ^ m) (funCls (expLaw U₂) G)) +
        (L ^ N)⁻¹ * (‖φ‖ * ‖funCls (expLaw U₂) G‖)) * ‖V‖

/-- u.s1213.positive: monomials in the coordinates have nonnegative expectations for nonnegative
couplings on a finite graph, without exterior field (L5527). Expand the exponential of the energy
and use `Bg.SphereMonomialSigns` at each site. A torus law is an instance by `Bg.LawInstances`; for
the plane pass to the limit. -/
def MomentsPositive.Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] (n : ℕ) (β : ℝ) (c : ι → ι → ℝ), 0 ≤ β → (∀ x y, 0 ≤ c x y) →
    ∀ k : ι → Fin n → ℕ, 0 ≤ ∫ q : Config ι n, ∏ x, ∏ i, (q x : Amb n) i ^ k x i
      ∂expLaw (pairPotential β c fun _ => 0)

end SigmaModel.FormCalc
