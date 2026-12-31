module

public import Phi44.Defs.S7b.ConditionalLaw

/-!
# Factors of a cumulant, and the rates of Propositions 7.11 and 7.12 (paper, lines 1318–1394)

* `IsLocalFactor r N s w F`: the hypothesis on one tensor field `F_j` of Proposition 7.11 (`w = 1`) and Corollary 7.12 (`w = w^{σ_j}`).
* `contractedFactor A e y F j`: the function `φ ↦ F_j(φ)` with every index contracted, whose joint cumulant is bounded.
* `cumulantRate c₀ l k = ϱ_{l,k} = c₀/(4l(k+1))`, `cumulantRateAt = r_1`, `cumulantGrowth = N_1`: the paper gives these values in the
  statement (`N_1`) and in the proof (`ϱ_{l,k}`, `r_1`, line 1335), and its later conditions on the constants use them (lines 809,
  2539–2551, 3521), so they are explicit definitions here.

Indices. The factors `F_1, …, F_l` have `n_1, …, n_l` indices, `k` in total. The `i`-th index of `F_j` is the index `e ⟨j, i⟩` of the
whole family, where `e : (Σ j, Fin (n j)) ≃ Fin k` is any numbering. So `n_1 + ⋯ + n_l = k` is built in, and a user may take
the numbering that suits the factors.
-/

@[expose] public section

namespace Phi44

/-- The rate `ϱ_{l,k} = c₀/(4l(k+1))` (paper, line 1335). -/
noncomputable def cumulantRate (c₀ : ℝ) (l k : ℕ) : ℝ := c₀ / (4 * l * (k + 1))

/-- The rate `r_1 = min(ϱ_{l,k}, br/(256 l (k+1)²))` (paper, lines 1329 and 1335). -/
noncomputable def cumulantRateAt (c₀ : ℝ) (l k b : ℕ) (r : ℝ) : ℝ :=
  min (cumulantRate c₀ l k) (b * r / (256 * l * (k + 1) ^ 2))

/-- The growth `N_1 = max(1, l²(N+1) b^{-ζ/2})` (paper, line 1329). -/
noncomputable def cumulantGrowth (ζ : ℝ) (l b : ℕ) (N : ℝ) : ℝ := max 1 ((l : ℝ) ^ 2 * (N + 1) * (b : ℝ) ^ (-ζ / 2))

/-- The hypothesis on one factor `F` with `n` indices: `|∂^iF(φ)| ≤ s ⟦w⟧_r(·; Nφ)` for all `φ`, with `i = 0, 1` if `F` has an index
and `i = 1, 2` if not (paper, lines 1320–1323). The `i` sites of the derivative come first in the bracket, which is symmetric.
Regularity: exactly the derivatives that the bound reads exist, so that `derivEntry` is a true derivative: every entry is
differentiable, and for a factor without index (`n = 0`) its derivative is differentiable too. No continuity of the highest
derivative is required (the paper does not ask for it; Lemma 8.8, line 1934, states the same hypothesis). `s ≥ 0` is automatic if
`w = 1`, where the bracket is positive, and is the usual convention for a size when the weight may vanish. -/
structure IsLocalFactor {M : ℕ} [NeZero M] (r N s : ℝ) (w : TorusField M) {n : ℕ}
    (F : TorusField M → (Fin n → TorusSite M) → ℝ) : Prop where
  differentiable : ∀ X, Differentiable ℝ fun φ => F φ X
  differentiable_fderiv : n = 0 → ∀ X, Differentiable ℝ (fderiv ℝ fun φ => F φ X)
  nonneg : 0 ≤ s
  bound : ∀ i : ℕ, (if n = 0 then i = 1 ∨ i = 2 else i = 0 ∨ i = 1) →
    ∀ (φ : TorusField M) (us : Fin i → TorusSite M) (X : Fin n → TorusSite M),
      |derivEntry i (fun ψ => F ψ X) φ us| ≤ s * envGrowth r w (Fin.append us X) (N • φ)

/-! ### Local functions (Step 2 of the proof of Proposition 7.11, lines 1336–1363) -/

/-- `Υ_x(φ) = ∑_u e^{-r_*|x-u| + (N+1)|φ(u)|}` (paper, line 1337), with the rate `r_* = rs`. -/
noncomputable def localGrowth {M : ℕ} [NeZero M] (rs N : ℝ) (x : TorusSite M) (φ : TorusField M) : ℝ :=
  ∑ u, Real.exp (-rs * torusDist x u + (N + 1) * |φ u|)

/-- A *local function* with centre `x` and size `s̄` (paper, line 1337): `f` is differentiable and
`|f(φ)| + ∑_v e^{r_*|v-x|} |∂_vf(φ)| ≤ s̄ Υ_x(φ)` for every `φ`. -/
def IsLocalFunction {M : ℕ} [NeZero M] (rs N : ℝ) (x : TorusSite M) (sbar : ℝ) (f : TorusField M → ℝ) : Prop :=
  Differentiable ℝ f ∧
    ∀ φ, |f φ| + ∑ v, Real.exp (rs * torusDist v x) * |fderiv ℝ f φ (Pi.single v 1)| ≤ sbar * localGrowth rs N x φ

/-- `Υ'_x(φ') = ∑_{y'} e^{-r_0|x - by'|/2 + N_1|φ'(y')|}` (paper, line 1339), for a site `x` at level `m` and a field `φ'` at level
`m + 1`. -/
noncomputable def coarseGrowth (b : ℕ) {M' : ℕ} [NeZero M'] (r₀ N₁ : ℝ) (x : TorusSite (b * M')) (φ' : TorusField M') :
    ℝ :=
  ∑ y', Real.exp (-r₀ * torusDist x (scaleSite b y') / 2 + N₁ * |φ' y'|)

/-- The factor `F_j` with every index contracted with the matrix of that index, at the output sites `y` (paper, line 1323). -/
def contractedFactor {l k M M' : ℕ} [NeZero M] {n : Fin l → ℕ} (e : (Σ j, Fin (n j)) ≃ Fin k)
    (A : Fin k → Matrix (TorusSite M) (TorusSite M') ℝ) (y : Fin k → TorusSite M')
    (F : (j : Fin l) → TorusField M → (Fin (n j) → TorusSite M) → ℝ) (j : Fin l) (φ : TorusField M) : ℝ :=
  contract (fun i => A (e ⟨j, i⟩)) (F j φ) fun i => y (e ⟨j, i⟩)

end Phi44
