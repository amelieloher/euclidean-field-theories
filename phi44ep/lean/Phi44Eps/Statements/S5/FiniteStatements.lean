module

public import Phi44Eps.Defs.S5.Moments

/-!
# Finite ferromagnets at zero field: Lemmas 5.1, 5.2, 5.3 and Theorem 5.4

Paper `paper/phi44eps.tex`, lines 760–906. All statements are for the law `ferroLaw g b J 0` on an arbitrary finite set `X` (`Fintype`), with `0 < g ≤ ∞` (`b > 0` for the
Ising model) and a matrix `J` that is symmetric and nonnegative off the diagonal. They apply in particular to
* the free law in a finite set of sites, `finiteLaw g b J Λ 0 = ferroLaw g b (kernelMatrix J Λ) _`,
* the law on a torus, `torusLaw N ε g lam D 0 = ferroLaw g (-lam) (torusMatrix N ε lam D) 0`,
both of which are ferromagnets by `Phi44Eps.InteractionIncreases.Stmt`. The versions on `ℤ³` are in `FreeStateStatements.lean`.

Every statement asserts what it reads: the law is a probability measure with all exponential moments (`HasExpMoments`).
-/

@[expose] public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Approximation by signs -/

/-- `η_N = (3g)^{-1/4} N^{-3/4}` (e.ferro.block, line 763), for `0 < g < ∞` and `N ≥ 1`. -/
noncomputable def blockScale (g : ℝ≥0∞) (N : ℕ) : ℝ := (3 * g.toReal) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ))

/-- The couplings of the signs `σ(x,a)`, `1 ≤ a ≤ N` (line 765): `η_N² J(x,y)` for two signs at different sites, `1/N + η_N² J(x,x)` for two signs at the same site. The
entries on the diagonal of this matrix do not change the law of the signs; the formula is kept there. -/
noncomputable def blockMatrix {X : Type*} [DecidableEq X] (g : ℝ≥0∞) (J : Matrix X X ℝ) (N : ℕ) : Matrix (X × Fin N) (X × Fin N) ℝ :=
  fun p q => (if p.1 = q.1 then (N : ℝ)⁻¹ else 0) + blockScale g N ^ 2 * J p.1 q.1

/-- `φ_N(x) = η_N ∑_a σ(x,a)` (e.ferro.block, line 763). -/
noncomputable def signBlockSpin {X : Type*} (g : ℝ≥0∞) (N : ℕ) (σ : X × Fin N → ℝ) : X → ℝ := fun x => blockScale g N * ∑ a, σ (x, a)

/-- The law of the signs `σ(x,a)`: the Ising model with `b = 1`, the matrix `blockMatrix g J N` and the field `η_N h(x)` at `(x,a)` (line 765). -/
noncomputable def blockSignLaw {X : Type*} [Fintype X] [DecidableEq X] (g : ℝ≥0∞) (J : Matrix X X ℝ) (h : X → ℝ) (N : ℕ) : Measure (X × Fin N → ℝ) :=
  ferroLaw ⊤ 1 (blockMatrix g J N) fun p => blockScale g N * h p.1

/-- **Quartic spins are limits of blocks of signs** (unnumbered fact, lines 760–766; Griffiths and Simon). Paper: "For large `N` these couplings are nonnegative. As
`N → ∞`, the law of `φ_N` converges to (e.ferro.law) with all moments and exponential moments."

Form. Convergence for every continuous function `F` that grows at most exponentially; this contains all moments, all exponential moments and convergence in law. The
statement holds for a field `h` of any sign. Lemma 6.3 and Lemma 6.7 use it on a torus and in a finite set. -/
def SignApproximation.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (g : ℝ≥0∞) (b : ℝ), 0 < g → g < ⊤ → ∀ J : Matrix X X ℝ, IsFerromagnetic J →
    (∀ᶠ N : ℕ in atTop, ∀ p q, 0 ≤ blockMatrix g J N p q) ∧
    ∀ (h : X → ℝ) (F : (X → ℝ) → ℝ), Continuous F → (∃ C : ℝ, ∀ φ, |F φ| ≤ C * Real.exp (C * ∑ x, |φ x|)) →
      Integrable F (ferroLaw g b J h) ∧
      (∀ᶠ N : ℕ in atTop, Integrable (fun σ => F (signBlockSpin g N σ)) (blockSignLaw g J h N)) ∧
      Tendsto (fun N : ℕ => ∫ σ, F (signBlockSpin g N σ) ∂blockSignLaw g J h N) atTop (𝓝 (∫ φ, F φ ∂ferroLaw g b J h))

/-! ### Lemma 5.1 -/

/-- **Lemma 5.1** (`l.ferro.ineq`, line 780), part 1. Paper: "Consider a finite ferromagnet at zero field. The moments `E[φ_I]` are nonnegative and increase with the
interaction", together with the lower bound in e.ferro.cov: the covariances of products are nonnegative (the inequalities of Griffiths). -/
def CorrelationInequalities.partGriffiths.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞),
    (∀ (b : ℝ) (J : Matrix X X ℝ), IsFerroParam g b → IsFerromagnetic J →
      HasExpMoments (ferroLaw g b J 0) ∧ GriffithsInequalities (ferroLaw g b J 0)) ∧
    ∀ (m : ℕ) (x : Fin m → X), IncreasesWithInteraction g fun b J => spinMoment (ferroLaw g b J 0) univ x

/-- **Lemma 5.1** (`l.ferro.ineq`, line 780), part 2: the upper bound in e.ferro.cov (line 784). -/
def CorrelationInequalities.partCovariance.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ), IsFerroParam g b → IsFerromagnetic J →
    HasExpMoments (ferroLaw g b J 0) ∧ CovarianceBound (ferroLaw g b J 0)

/-- **Lemma 5.1** (`l.ferro.ineq`, line 780), part 3: e.ferro.newman, e.ferro.moments, e.ferro.gauss (lines 786–790) and e.ferro.leb (line 792), which the paper derives
from the first two parts. -/
def CorrelationInequalities.partMoments.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ), IsFerroParam g b → IsFerromagnetic J →
    HasExpMoments (ferroLaw g b J 0) ∧ NewmanInequality (ferroLaw g b J 0) ∧ GaussianMomentBounds (ferroLaw g b J 0) ∧ LebowitzInequality (ferroLaw g b J 0)

/-! ### Lemma 5.2 -/

/-- **Lemma 5.2** (`l.ferro.compare`, line 809). Paper: "Let `E` and `E'` be finite ferromagnets at zero field on the same set, with the same `g` and `b`, and with matrices
`J ≥ J'` entrywise, on the diagonal too. Then `0 ≤ G(x,y) - G'(x,y) ≤ ∑_{u,v} G'(x,u) (J-J')(u,v) G(v,y)`, where `u` and `v` run over all sites, `u = v` included." -/
def InteractionComparison.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J J' : Matrix X X ℝ), IsFerroParam g b → IsFerromagnetic J → IsFerromagnetic J' → (∀ x y, J' x y ≤ J x y) →
    HasExpMoments (ferroLaw g b J 0) ∧ HasExpMoments (ferroLaw g b J' 0) ∧
    ∀ x y : X,
      0 ≤ pairMoment (ferroLaw g b J 0) x y - pairMoment (ferroLaw g b J' 0) x y ∧
      pairMoment (ferroLaw g b J 0) x y - pairMoment (ferroLaw g b J' 0) x y ≤
        ∑ u, ∑ v, pairMoment (ferroLaw g b J' 0) x u * (J u v - J' u v) * pairMoment (ferroLaw g b J 0) v y

/-- **Two interactions, all moments** (the display of the proof of Lemma 5.8(ii), lines 1049–1052; intermediate statement). Paper: "let `J ≥ J'` be two matrices. The
derivative of a moment in an entry of the matrix is a covariance. So by (e.ferro.cov), and since the moments increase with the interaction,
`0 ≤ E[φ_I] - E'[φ_I] ≤ ∑_{i ∈ I} ∑_{u,v} G(x_i,u) (J-J')(u,v) E[φ(v) φ_{I∖i}]`." The finite ferromagnets have the same `g` and `b`. -/
def MomentComparison.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J J' : Matrix X X ℝ), IsFerroParam g b → IsFerromagnetic J → IsFerromagnetic J' → (∀ x y, J' x y ≤ J x y) →
    ∀ (m : ℕ) (x : Fin m → X),
      0 ≤ spinMoment (ferroLaw g b J 0) univ x - spinMoment (ferroLaw g b J' 0) univ x ∧
      spinMoment (ferroLaw g b J 0) univ x - spinMoment (ferroLaw g b J' 0) univ x ≤
        ∑ i, ∑ u, ∑ v, pairMoment (ferroLaw g b J 0) (x i) u * (J u v - J' u v) * ∫ φ, φ v * ∏ i' ∈ univ.erase i, φ (x i') ∂ferroLaw g b J 0

/-! ### Lemma 5.3 -/

/-- `ν` is the law of `X = ⟨f,φ⟩` with `f ≥ 0` for a finite ferromagnet at zero field (line 835). -/
def IsFerromagneticSum (ν : Measure ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (f : X → ℝ),
    IsFerroParam g b ∧ IsFerromagnetic J ∧ (∀ x, 0 ≤ f x) ∧ ν = (ferroLaw g b J 0).map fun φ => ∑ x, f x * φ x

/-- `ν` is the law of a variable `X = ⟨f,φ⟩` as in Lemma 5.3, or a limit in law of such variables with bounded variances (line 835). A constant sequence gives the
variables themselves. The sets of sites, the parameters and the functions `f` may change along the sequence. -/
def IsLeeYangLaw (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ∃ (ν' : ℕ → Measure ℝ) (C : ℝ), (∀ k, IsFerromagneticSum (ν' k)) ∧ (∀ k, ∫ s, s ^ 2 ∂ν' k ≤ C) ∧
    ∀ F : ℝ → ℝ, Continuous F → (∃ M, ∀ s, |F s| ≤ M) → Tendsto (fun k => ∫ s, F s ∂ν' k) atTop (𝓝 (∫ s, F s ∂ν))

/-- **Lemma 5.3** (`l.ferro.LY`, line 833; Lee and Yang, in the form of Newman). Paper: "Let `X = ⟨f,φ⟩` with `f ≥ 0`, for a finite ferromagnet at zero field, or let `X` be a
limit in law of such variables with bounded variances. There are `v ≥ 0` and finitely or countably many `u_j > 0` with `v + 2∑_j u_j = E[X²]` such that, for all `z ∈ ℂ` and
`n ≥ 2`, `E[e^{zX}] = e^{vz²/2} ∏_j (1 + u_j z²)` and `(-1)^{n-1} cum_{2n}(X)/(2n)! = (1/n) ∑_j u_j^n ≤ (1/n) (-cum₄(X)/12)^{n/2}`."

Form. The numbers `u_j` are a summable sequence `u : ℕ → ℝ` with `u_j ≥ 0`; a finite family is completed by zeros, which change neither the product nor the sums. The
exponential moments of `X` exist, and the infinite product converges (`Multipliable`). `cum_{2n}(X)` is the joint cumulant of `2n` copies of `X`. -/
def LeeYang.Stmt : Prop :=
  ∀ ν : Measure ℝ, IsLeeYangLaw ν →
    (∀ C : ℝ, Integrable (fun s => Real.exp (C * |s|)) ν) ∧
    ∃ (v : ℝ) (u : ℕ → ℝ), 0 ≤ v ∧ (∀ j, 0 ≤ u j) ∧ Summable u ∧ v + 2 * ∑' j, u j = ∫ s, s ^ 2 ∂ν ∧
      (∀ z : ℂ, Multipliable (fun j => 1 + (u j : ℂ) * z ^ 2) ∧
        ∫ s, Complex.exp (z * s) ∂ν = Complex.exp (v * z ^ 2 / 2) * ∏' j, (1 + (u j : ℂ) * z ^ 2)) ∧
      ∀ n : ℕ, 2 ≤ n →
        (-1) ^ (n - 1) * jointCumulant ν (fun (_ : Fin (2 * n)) s => s) / (2 * n).factorial = (∑' j, u j ^ n) / n ∧
        (∑' j, u j ^ n) / n ≤ (-jointCumulant ν (fun (_ : Fin 4) s => s) / 12) ^ ((n : ℝ) / 2) / n

/-! ### Theorem 5.4 -/

/-- **Theorem 5.4** (`t.sign`, line 851; signs of the cumulants). Paper: "Consider a finite ferromagnet at zero field. For every `n ≥ 1` and all sites `x₁,…,x_{2n}`, which need
not be distinct, the number `(-1)^{n-1} cum(φ(x₁),…,φ(x_{2n}))` is nonnegative and increases with the interaction."

Form. The family of sites is indexed by any finite type with a positive even number of elements (`Fin (2n)` in the paper): line 1706 uses the numbers `V` for families such as
`B ∪ {a}`. -/
def CumulantSigns.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (g : ℝ≥0∞) (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → X), Even (Fintype.card ι) → 0 < Fintype.card ι →
    (∀ (b : ℝ) (J : Matrix X X ℝ), IsFerroParam g b → IsFerromagnetic J →
      HasExpMoments (ferroLaw g b J 0) ∧ 0 ≤ signedCumulant (ferroLaw g b J 0) x) ∧
    IncreasesWithInteraction g fun b J => signedCumulant (ferroLaw g b J 0) x

/-- **One isolated spin** (unnumbered fact, line 861). Paper: "For one isolated spin and `n = 2` the number (e.ferro.sign) is `2b²` if `g = ∞`. If `g < ∞`, it is
`g(E[φ²]E[φ⁶] - E[φ⁴]²) > 0` by two integrations by parts." The isolated spin is the ferromagnet on a set with one element; `a` is its diagonal entry. -/
def IsolatedSpinFourthCumulant.Stmt : Prop :=
  ∀ (g : ℝ≥0∞) (b a : ℝ), IsFerroParam g b →
    let μ : Measure (Unit → ℝ) := ferroLaw g b (fun _ _ => a) 0
    HasExpMoments μ ∧
    (g = ⊤ → signedCumulant μ (fun _ : Fin 4 => ()) = 2 * b ^ 2) ∧
    (g < ⊤ → signedCumulant μ (fun _ : Fin 4 => ()) =
      g.toReal * ((∫ φ, φ () ^ 2 ∂μ) * (∫ φ, φ () ^ 6 ∂μ) - (∫ φ, φ () ^ 4 ∂μ) ^ 2)) ∧
    0 < signedCumulant μ (fun _ : Fin 4 => ())

/-! ### Checks -/

/-- The law on a torus is a finite ferromagnet as above. -/
theorem torusLaw_eq_ferroLaw (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : TorusSite N → ℝ) (h : TorusField N) :
    torusLaw N ε g lam D h = ferroLaw g (-lam) (torusMatrix N ε lam D) h := rfl

/-- The free law in a finite set of sites is a finite ferromagnet as above. -/
theorem finiteLaw_eq_ferroLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field) :
    finiteLaw g b J Λ h = ferroLaw g b (kernelMatrix J Λ) fun x => h x := rfl

/-- `N³ η_N⁴ = 1/(3g)`, the identity of line 1188. -/
theorem blockScale_pow_four {g : ℝ≥0∞} (h0 : 0 < g) (h1 : g < ⊤) {N : ℕ} (hN : 0 < N) : (N : ℝ) ^ 3 * blockScale g N ^ 4 = (3 * g.toReal)⁻¹ := by
  have hg : 0 < 3 * g.toReal := mul_pos three_pos (ENNReal.toReal_pos h0.ne' h1.ne)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : ((3 * g.toReal) ^ (-(1 / 4 : ℝ))) ^ 4 = (3 * g.toReal)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg.le, ← Real.rpow_neg_one]
    norm_num
  have e2 : ((N : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 = ((N : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le, ← Real.rpow_natCast, ← Real.rpow_neg hN'.le]
    norm_num
  rw [blockScale, mul_pow, e1, e2]
  field_simp

end Phi44Eps
