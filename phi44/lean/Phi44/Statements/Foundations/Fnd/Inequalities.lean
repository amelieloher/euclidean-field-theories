module

public import Phi44.Defs.Fnd.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Background: inequalities and identities on the lattice (paper, Sections 7.1–7.4)

* `NeumannPoincare.box.Stmt`: the Poincaré inequality on a box of `ℤ⁴` whose sides are at most `M`, with the constant `M²/2`
  proved here, i.e. the Laplacian with free boundary conditions has the spectral gap at least `2/M²` (lines 681, 1147; at
  line 681 the paper cites the stronger exact gap `2(1 - cos(π/M)) ≥ 4/M²`).
* `BlockPoincare.Stmt`: `e.poincare` (line 685), `b⁻²|f|² ≤ ⟨f, (-Δ)f⟩ + 2|Tf|²`.
* `ConjugationIdentity.Stmt`: `e.conj` (line 688) and the lower bound after it.
* `SchurTest.Stmt`: the weighted Schur test for finite matrices (lines 889, 891, 985; later 3805, 3908, 4006, 4206).
* `HardyR4.Stmt`: Hardy's inequality `∫ F²|u|⁻² ≤ ∫ |∇F|²` on `ℝ⁴` (line 696). The Sobolev inequality on `ℝ⁴` [LiLo, Thm 8.3]
  is Mathlib's Gagliardo–Nirenberg–Sobolev inequality `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le` (`n = 4`, `p = 2`,
  `p* = 4`); it is not restated.
* `LatticeSobolevHardy.Stmt` and `TorusSobolevHardy.Stmt`: `e.sobolev` (line 691) on `ℤ⁴` and on a torus of side at least `b`.
* `RandomWalkKernel.gaussianBound.Stmt` and `RandomWalkKernel.torus.Stmt`: the heat kernel bound of line 710 and the walk on the
  torus as the walk on `ℤ⁴` summed over the periods (line 711).
* `LatticeGreen.asymptotics.Stmt`: `e.G0asym` (line 794).
* `CompletingSquare.Stmt`: `e.schur` (line 1049).
* `LandauKolmogorov.Stmt`: the interpolation of line 938.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Phi44

/-- Background (the spectral gap of the Laplacian with free boundary conditions on a box; paper line 681, "for a cube of side
`b` the Laplacian with free boundary conditions has the spectral gap `2(1 - cos(π/b)) ≥ 4b⁻²`", and line 1147, "the Poincaré
inequality on `U` bounds `∑_U (z - z_U)²` by `CR_0²` times the sum of `|∇z|²` in `U`", for boxes of sides between `R_0` and
`2R_0`).

For a box `U` of `ℤ⁴` with `n_k ≥ 1` sites in the direction `k`, all `n_k ≤ M`, and every `f`:
`∑_{x ∈ U} (f(x) - f_U)² ≤ (M²/2) · E_U(f)`, where `f_U` is the mean of `f` over `U` and `E_U(f)` the Dirichlet energy of the
bonds inside `U` (`boxEnergy`).
Difference of form: the paper cites the exact gap `2(1 - cos(π/n)) ≥ 4/n²`, i.e. the constant `M²/4`; this statement has the
elementary constant `M²/2` (path Poincaré inequality, tensorised), which is all that the two uses need: `e.poincare` keeps its
constant `2` (`BlockPoincare.Stmt`), and line 1147 needs some `CR_0²`. It is the constant of the sorry-free archive proof
`blockPoincare_sharp` of an earlier formalization (cubes; boxes need a small change). -/
def NeumannPoincare.box.Stmt : Prop :=
  ∀ (a : Site) (n : Fin 4 → ℕ) (M : ℕ) (f : Site → ℝ), (∀ k, 0 < n k) → (∀ k, n k ≤ M) →
    ∑ x ∈ siteBox a n, (f x - ((siteBox a n).card : ℝ)⁻¹ * ∑ x' ∈ siteBox a n, f x') ^ 2 ≤
      (M : ℝ) ^ 2 / 2 * boxEnergy (siteBox a n) f

/-- Background (`e.poincare`, paper line 685, derived at lines 681–684 from the gap of a cube; used at lines 686, 891,
981–985).

For odd `b` and every field `f` on the torus of side `bN'` (a level `m < M`, whose blocks of side `b` tile it):
`b⁻²|f|² ≤ ⟨f, (-Δ)f⟩ + 2|Tf|²`, with `T = blockAvg b N'`. No difference of form; the paper's `b ≥ 3` is not needed. -/
def BlockPoincare.Stmt : Prop :=
  ∀ (b N' : ℕ) [NeZero b] [NeZero N'], Odd b → ∀ f : TorusField (b * N'),
    ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2 ≤ f ⬝ᵥ (-laplacian (b * N') *ᵥ f) + 2 * ∑ y, (blockAvg b N' *ᵥ f) y ^ 2

/-- Background (`e.conj`, paper line 688, with the lower bound of line 690; used at lines 691–698, 990–995, 1267).

For a real symmetric matrix `Θ` on a finite set and functions `ψ`, `f`:
`⟨e^ψf, Θe^{-ψ}f⟩ = ⟨f, Θf⟩ + ∑_{x,x'} Θ(x,x') f(x) f(x') (cosh(ψ(x) - ψ(x')) - 1)`, and the last sum is at least
`-∑_x f(x)² ∑_{x'} |Θ(x,x')| (cosh(ψ(x) - ψ(x')) - 1)`. No difference of form. -/
def ConjugationIdentity.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] (Θ : Matrix X X ℝ) (ψ f : X → ℝ), Θ.IsSymm →
    (fun x => Real.exp (ψ x) * f x) ⬝ᵥ (Θ *ᵥ fun x => Real.exp (-ψ x) * f x) =
        f ⬝ᵥ (Θ *ᵥ f) + ∑ x, ∑ x', Θ x x' * f x * f x' * (Real.cosh (ψ x - ψ x') - 1) ∧
      -∑ x, f x ^ 2 * ∑ x', |Θ x x'| * (Real.cosh (ψ x - ψ x') - 1) ≤
        ∑ x, ∑ x', Θ x x' * f x * f x' * (Real.cosh (ψ x - ψ x') - 1)

/-- Background (the weighted Schur test; paper lines 889, 891, 985 ("the Schur test"), later 3805, 3908, 4006, 4206).

For a matrix `A` from `Y` to `X`, positive weights `p`, `q` and constants `α`, `β` with
`∑_y |A(x,y)| q(y) ≤ α p(x)` and `∑_x |A(x,y)| p(x) ≤ β q(y)`: `|⟨f, Ag⟩| ≤ √(αβ) |f| |g|`. The unweighted test is
`p = q = 1`. No difference of form (the paper does not state the test). -/
def SchurTest.Stmt : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (A : Matrix X Y ℝ) (p : X → ℝ) (q : Y → ℝ) (α β : ℝ),
    (∀ x, 0 < p x) → (∀ y, 0 < q y) →
    (∀ x, ∑ y, |A x y| * q y ≤ α * p x) → (∀ y, ∑ x, |A x y| * p x ≤ β * q y) →
    ∀ (f : X → ℝ) (g : Y → ℝ),
      |f ⬝ᵥ (A *ᵥ g)| ≤ Real.sqrt (α * β) * Real.sqrt (∑ x, f x ^ 2) * Real.sqrt (∑ y, g y ^ 2)

/-- Background (Hardy's inequality on `ℝ⁴`, paper line 696: `∫ F²|u|⁻² du ≤ ∫ |∇F|² du`).

For a compactly supported `C¹` function `F` on `ℝ⁴`, `F(u)²/|u|²` is integrable and its integral is at most
`∫ ∑_k (∂_k F)²`. (The constant `((d - 2)/2)⁻² = 1` in dimension four.) The paper applies it to a multilinear interpolant,
which is Lipschitz; passing to it is part of the proof of `LatticeSobolevHardy.Stmt`. -/
def HardyR4.Stmt : Prop :=
  ∀ F : (Fin 4 → ℝ) → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
    Integrable (fun u => F u ^ 2 / euclidNorm u ^ 2) ∧
      ∫ u, F u ^ 2 / euclidNorm u ^ 2 ≤ ∫ u, ∑ k, (fderiv ℝ F u (Pi.single k 1)) ^ 2

/-- Background (`e.sobolev` on `ℤ⁴`, paper lines 694–696: "On `ℤ⁴` and without `b⁻²`, they follow from the Sobolev inequality on
`ℝ⁴` [LiLo, Thm 8.3] and from Hardy's inequality …, applied to the function `F` which is multilinear on each unit cube and equals
`f` at the sites").

There is an absolute `C` such that for every finitely supported `f` on `ℤ⁴` (supported in `S`) and every site `x_0`:
`|f|_4² + ∑_x f(x)²/(1 + |x - x_0|)² ≤ C ∑_x ∑_k (f(x + e_k) - f(x))²`. The energy is a convergent sum (asserted, D8: the
`tsum` read on the right is the paper's energy; its terms vanish outside `S` and its translates by `-e_k`). No difference of
form. -/
def LatticeSobolevHardy.Stmt : Prop :=
  ∃ C : ℝ, ∀ (f : Site → ℝ) (S : Finset Site), (∀ x ∉ S, f x = 0) → ∀ x₀ : Site,
    Summable (fun x : Site => ∑ k, (f (x + unitVec k) - f x) ^ 2) ∧
    Real.sqrt (∑ x ∈ S, f x ^ 4) + ∑ x ∈ S, f x ^ 2 / (1 + siteNorm (x - x₀)) ^ 2 ≤
      C * ∑' x : Site, ∑ k, (f (x + unitVec k) - f x) ^ 2

/-- Background (`e.sobolev`, paper line 691: "We use the Sobolev and Hardy inequalities on a torus whose side is at least `b`: for
every site `x_0`, `|f|_4² + ∑_x f(x)²/(1 + |x - x_0|)² ≤ C⟨f, (-Δ + b⁻²)f⟩`"; used at lines 698, 981, 995, 1008, 1012, 1078,
1267).

There is an absolute `C` (independent of `b`, of the side `N ≥ b` and of `f`, `x_0`) with this bound on the torus of side `N`;
`|x - x_0|` is the Euclidean distance of the torus (`torusDist`). Difference of form: `b` is any positive integer at most the
side; in the paper it is the odd integer `b ≥ 3`. -/
def TorusSobolevHardy.Stmt : Prop :=
  ∃ C : ℝ, ∀ (b N : ℕ) [NeZero N], 1 ≤ b → b ≤ N → ∀ (f : TorusField N) (x₀ : TorusSite N),
    Real.sqrt (∑ x, f x ^ 4) + ∑ x, f x ^ 2 / (1 + torusDist x x₀) ^ 2 ≤
      C * (f ⬝ᵥ ((-laplacian N + ((b : ℝ) ^ 2)⁻¹ • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) *ᵥ f))

/-- Background (the heat kernel of the simple random walk on `ℤ⁴`, paper line 710: "the entry `(I + Δ/8)^j(0, x)` is at most
`Cj⁻² e^{-|x|²/(Cj)}`, by the bound `Cj⁻²` from the Fourier transform and by Hoeffding's inequality").

There is an absolute `C > 0` with `p_j(x) ≤ C j⁻² e^{-|x|²/(Cj)}` for all `j ≥ 1` and `x ∈ ℤ⁴`, `p_j = randomWalkKernel j`.
No difference of form. -/
def RandomWalkKernel.gaussianBound.Stmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (x : Site), 1 ≤ j →
    randomWalkKernel j x ≤ C / (j : ℝ) ^ 2 * Real.exp (-(siteNorm x ^ 2 / (C * j)))

/-- Background (the walk on the torus is the walk on `ℤ⁴` summed over the periods; paper line 711, "Summing over the periods
`v ∈ Lℤ⁴`").

On the torus of side `N`, `(I + Δ/8)^j(0, z) = ∑_{v ∈ ℤ⁴} p_j(z̃ + Nv)` for every `j` and every site `z`, with `z̃ ∈ ℤ⁴` the
representative of `z` (`liftSite`) and `Δ = laplacian N`. The series over the periods converges (asserted, D8: the `tsum`
read is the paper's sum; it has finitely many nonzero terms, as `p_j` vanishes at distance more than `j`). No difference of
form. -/
def RandomWalkKernel.torus.Stmt : Prop :=
  ∀ (N : ℕ) [NeZero N] (j : ℕ) (z : TorusSite N),
    Summable (fun v : Site => randomWalkKernel j (liftSite z + (N : ℤ) • v)) ∧
    ((1 + (8 : ℝ)⁻¹ • laplacian N) ^ j) 0 z = ∑' v : Site, randomWalkKernel j (liftSite z + (N : ℤ) • v)

/-- Background (`e.G0asym`, paper line 794, cited from [LL, Thm 4.3.1]; used at lines 2174, 3244, 3791).

There is a `C` with `|G_0(x) - 1/(4π²|x|²)| ≤ C|x|⁻⁴` for every `x ≠ 0` of `ℤ⁴`, where `G_0 = latticeGreen` is the Green function of
`-Δ` on `ℤ⁴` (`Phi44.Defs.P1.LatticeOps`, certified by `LatticeGreenFunction.Stmt`). No difference of form
(`O(|x|⁻⁴)` for `x ≠ 0`; at bounded `x` it only says that `G_0` is finite). -/
def LatticeGreen.asymptotics.Stmt : Prop :=
  ∃ C : ℝ, ∀ x : Site, x ≠ 0 →
    |latticeGreen x - (4 * Real.pi ^ 2 * siteNorm x ^ 2)⁻¹| ≤ C / siteNorm x ^ 4

/-- Background (`e.schur`, paper line 1049: "Completing the square, `⟨h, D̄h⟩ = min_u {D(u) + Θ_0(u - Jh)}`, with the minimiser
`∑_y h(y)v_y`"; used at lines 952, 1158, 1183).

For a positive definite `A` (the paper's `Θ_0 = S + T*T`), a symmetric `D` with `A + D` positive definite, and a vector `g`
(the paper's `T*h`), the function `u ↦ ⟨u, Du⟩ + ⟨u - A⁻¹g, A(u - A⁻¹g)⟩` attains its least value at `u_0 = (A + D)⁻¹g`, and the
value is `⟨g, (A⁻¹ - (A + D)⁻¹)g⟩`. With `g = T*h` this is `⟨h, D̄h⟩` for `D̄ = T(A⁻¹ - (A + D)⁻¹)T*`, and `u_0 = ∑_y h(y)v_y`
with the columns `v_y` of `(A + D)⁻¹T*`. No difference of form. -/
def CompletingSquare.Stmt : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (A D : Matrix X X ℝ) (g : X → ℝ), A.PosDef → (A + D).PosDef →
    (∀ u : X → ℝ,
      (A + D)⁻¹ *ᵥ g ⬝ᵥ (D *ᵥ ((A + D)⁻¹ *ᵥ g)) +
          ((A + D)⁻¹ *ᵥ g - A⁻¹ *ᵥ g) ⬝ᵥ (A *ᵥ ((A + D)⁻¹ *ᵥ g - A⁻¹ *ᵥ g)) ≤
        u ⬝ᵥ (D *ᵥ u) + (u - A⁻¹ *ᵥ g) ⬝ᵥ (A *ᵥ (u - A⁻¹ *ᵥ g))) ∧
    (A + D)⁻¹ *ᵥ g ⬝ᵥ (D *ᵥ ((A + D)⁻¹ *ᵥ g)) +
        ((A + D)⁻¹ *ᵥ g - A⁻¹ *ᵥ g) ⬝ᵥ (A *ᵥ ((A + D)⁻¹ *ᵥ g - A⁻¹ *ᵥ g)) =
      g ⬝ᵥ ((A⁻¹ - (A + D)⁻¹) *ᵥ g)

/-- Background (the interpolation of line 938: "Interpolating between `|h - h_0| ≤ Cg` and `|h''' - h_0'''| ≤ C` gives
`|h'' - h_0''| ≤ Cg^{1/3}`"; the Landau–Kolmogorov inequality on `ℝ`).

There is an absolute `C` such that every `C³` function `f` on `ℝ` with `|f| ≤ A` and `|f'''| ≤ B` everywhere satisfies
`|f''| ≤ C A^{1/3} B^{2/3}` everywhere. No difference of form. -/
def LandauKolmogorov.Stmt : Prop :=
  ∃ C : ℝ, ∀ (f : ℝ → ℝ) (A B : ℝ), ContDiff ℝ 3 f → (∀ x, |f x| ≤ A) → (∀ x, |iteratedDeriv 3 f x| ≤ B) →
    ∀ x, |iteratedDeriv 2 f x| ≤ C * A ^ (1 / 3 : ℝ) * B ^ (2 / 3 : ℝ)

end Phi44
