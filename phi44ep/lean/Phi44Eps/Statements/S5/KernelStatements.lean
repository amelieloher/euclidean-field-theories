module

public import Phi44Eps.Defs.S5.Volume

/-!
# The kernels: heat kernel, `A`, `A⁻¹` and the interaction `J_R`

Paper `paper/phi44eps.tex`, lines 751–758, 966–974 and 1115–1122: unnumbered facts that Section 5 takes for granted or cites. The kernels are those of `Defs/Core/Kernels.lean`. That a
kernel on the torus is the sum of the kernel on `ℤ³` over the periodic images is the background statement `TorusKernelPeriodisation.Stmt` of part P1a.

`C` and `c` are absolute: they do not depend on `ε ∈ [0, 1/5]`, `t`, `x` or `R`; the constants of the first statement depend on `k` and `a`, that of `InteractionDecay` on upper bounds of `a`
and `R`.
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-- The lattice difference `(∇_k F)(x) = F(x + e_k) - F(x)` (line 966). -/
def latticeDiff (k : Fin 3) (F : Site → ℝ) : Site → ℝ := fun x => F (x + Pi.single k 1) - F x

/-- `∇_{k₁} ⋯ ∇_{k_m} F`, for the list `(k₁,…,k_m)` of directions. -/
def iteratedLatticeDiff (dirs : List (Fin 3)) (F : Site → ℝ) : Site → ℝ := dirs.foldr latticeDiff F

/-- `|x|₁ = |x₁| + |x₂| + |x₃|`. -/
def siteOneNorm (x : Site) : ℕ := ∑ k, (x k).natAbs

/-- The lattice symmetry `x ↦ (s_k x_{σ(k)})_k`, a permutation and sign changes of the coordinates. -/
def signedPermutation (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℤˣ) (x : Site) : Site := fun k => (s k : ℤ) * x (σ k)

/-- **Heat kernel, elementary properties** (background, taken for granted in lines 170, 186–203 and 1526): on `ℤ³` and on every torus `e^{tΔ}`, `t ≥ 0`, has a nonnegative kernel of
total mass one, and it is a semigroup. On `ℤ³` it is invariant under permutations and sign changes of the coordinates, and positive for `t > 0`. -/
def HeatKernelBasic.Stmt : Prop :=
  (∀ t : ℝ, 0 ≤ t → (∀ x, 0 ≤ heatKernel t x) ∧ HasSum (heatKernel t) 1 ∧
    (∀ σ s x, heatKernel t (signedPermutation σ s x) = heatKernel t x) ∧ (0 < t → ∀ x, 0 < heatKernel t x)) ∧
  (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, HasSum (fun y => heatKernel s y * heatKernel t (x - y)) (heatKernel (s + t) x)) ∧
  ∀ (N : ℕ) [NeZero N],
    (∀ t : ℝ, 0 ≤ t → (∀ x, 0 ≤ torusHeatKernel N t x) ∧ ∑ x, torusHeatKernel N t x = 1) ∧
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, ∑ y, torusHeatKernel N s y * torusHeatKernel N t (x - y) = torusHeatKernel N (s + t) x

/-- **Bounds of the heat kernel** (e.ferro.heat, line 970, and line 974; unnumbered facts), "with lattice differences `∇`. The first line holds for `k ≥ 0`, `a > 0` and all `x`":
`|∇^k p_t(x)| ≤ C_{k,a} t^{-(3+k)/2} e^{-a|x|/√t}` for `t ≥ 1`, and `p_t(x) ≥ c_a t^{-3/2}` for `|x| ≤ a√t`, `t ≥ C_a`; and `p_t(x) ≤ (6t)^{|x|₁}/|x|₁!` for `t ≤ 1`.
`∇^k` is any product of `k` differences, given by the list of its directions; `|x|` is the Euclidean norm. -/
def HeatKernelBounds.Stmt : Prop :=
  (∀ (k : ℕ) (a : ℝ), 0 < a → ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ (x : Site) (dirs : List (Fin 3)), dirs.length = k →
    |iteratedLatticeDiff dirs (heatKernel t) x| ≤ C * t ^ (-((3 + k : ℝ) / 2)) * Real.exp (-(a * siteNorm x / √t))) ∧
  (∀ a : ℝ, 0 < a → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → C ≤ t → ∀ x : Site, siteNorm x ≤ a * √t → c * t ^ (-(3 / 2 : ℝ)) ≤ heatKernel t x) ∧
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x : Site, heatKernel t x ≤ (6 * t) ^ siteOneNorm x / (siteOneNorm x).factorial

/-- **Bounds of the kernels of `A` and `A⁻¹`** (e.ferro.kernels, line 972, unnumbered fact): `c|x|^{-3-α} ≤ -A(x) ≤ C|x|^{-3-α}` and `c|x|^{α-3} ≤ A⁻¹(x) ≤ C|x|^{α-3}` for `x ≠ 0`. The values at
`x = 0`, which the paper uses without a remark (lines 1101, 1115, 1117), are between absolute constants, too. The range `0 ≤ ε ≤ 1/5` is that of the section (line 737). -/
def KineticKernelBounds.Stmt : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5),
    (∀ x : Site, x ≠ 0 →
      c * siteNorm x ^ (-3 - alphaExp ε) ≤ -kineticKernel ε x ∧ -kineticKernel ε x ≤ C * siteNorm x ^ (-3 - alphaExp ε) ∧
      c * siteNorm x ^ (alphaExp ε - 3) ≤ greenKernel ε x ∧ greenKernel ε x ≤ C * siteNorm x ^ (alphaExp ε - 3)) ∧
    c ≤ kineticKernel ε 0 ∧ kineticKernel ε 0 ≤ C ∧ c ≤ greenKernel ε 0 ∧ greenKernel ε 0 ≤ C

/-- **Row sums** (unnumbered facts, lines 181, 758, 1115): the rows of `A` have the sum zero and those of `D_R` the sum `d_R`, on `ℤ³` and "on every torus"; the kernel `D_R` is nonnegative.
In particular `A = c_α∫(1 - e^{tΔ})t^{-1-α/2}dt` (e.subordination), which on `ℤ³` is stated for the entries off the diagonal. -/
def KernelRowSums.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5),
    HasSum (kineticKernel ε) 0 ∧
    (∀ x : Site, x ≠ 0 → IntegrableOn (fun t : ℝ => heatKernel t x * t ^ (-1 - alphaExp ε / 2)) (Set.Ioi 0) ∧
      -kineticKernel ε x = subordConst ε * ∫ t in Set.Ioi (0 : ℝ), heatKernel t x * t ^ (-1 - alphaExp ε / 2)) ∧
    (∀ R : ℝ, 0 < R → (∀ x, 0 ≤ cutKernel ε R x) ∧ HasSum (cutKernel ε R) (cutMass ε R)) ∧
    ∀ (N : ℕ) [NeZero N], ∑ x, torusKineticKernel N ε x = 0 ∧
      ∀ R : ℝ, 0 < R → (∀ x, 0 ≤ torusCutKernel N ε R x) ∧ ∑ x, torusCutKernel N ε R x = cutMass ε R

/-- **The interaction `J_R` is that of a ferromagnet and increases with `R`** (unnumbered fact, lines 749–758). Paper: "Off the diagonal, `J_R` is the part of (e.subordination) with the heat times
`t < R²`. So its entries there are positive and increase with `R`, and the diagonal entries increase too."

Form. For `0 < R < R' ≤ ∞` and every `x`: `J_R(x) < J_{R'}(x)`, strictly (line 1123 uses that the quotients `J_R(0,x)/J_∞(0,x)` are less than one). `J_R` is an interaction kernel: even, nonnegative
(here: positive) off the origin, summable; it is invariant under permutations and sign changes of the coordinates. On a torus the matrix is a ferromagnet and does not decrease with `R`. That
`J_R` decreases with `λ` (on the diagonal only) is visible in its formula. -/
def InteractionIncreases.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ lam : ℝ,
    (∀ R : ℝ≥0∞, 0 < R → IsInteractionKernel (cutInteraction ε lam R) ∧ (∀ x, x ≠ 0 → 0 < cutInteraction ε lam R x) ∧
      ∀ σ s x, cutInteraction ε lam R (signedPermutation σ s x) = cutInteraction ε lam R x) ∧
    (∀ R R' : ℝ≥0∞, 0 < R → R < R' → ∀ x, cutInteraction ε lam R x < cutInteraction ε lam R' x) ∧
    ∀ (N : ℕ) [NeZero N], (∀ R : ℝ≥0∞, 0 < R → IsFerromagnetic (torusCutInteraction N ε lam R)) ∧
      ∀ R R' : ℝ≥0∞, 0 < R → R ≤ R' → ∀ x y, torusCutInteraction N ε lam R x y ≤ torusCutInteraction N ε lam R' x y

/-- **Exponential moments of `J_R`** (unnumbered fact, line 974). Paper: "Off its diagonal the matrix `J_R` contains only heat times below `R²`. So the sum of `J_R(0,x) e^{a|x|}` over `x ≠ 0` is bounded
by a constant that depends only on upper bounds of `a` and `R`." Here `R < ∞`. -/
def InteractionDecay.Stmt : Prop :=
  ∀ a₁ R₁ : ℝ, ∃ C : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ lam a R : ℝ, a ≤ a₁ → 0 < R → R ≤ R₁ →
    Summable (fun x : Site => if x = 0 then 0 else interactionKernel ε lam (cutKernel ε R) x * Real.exp (a * siteNorm x)) ∧
    ∑' x : Site, (if x = 0 then 0 else interactionKernel ε lam (cutKernel ε R) x * Real.exp (a * siteNorm x)) ≤ C

/-- **Continuity of the interaction in the parameters** (intermediate statement for Lemma 5.8; line 1043: "By (e.ferro.kernels) also `ρ_Λ(1)` converges"). If `ε_i → ε` in `[0,1/5]` and
`R_i → R` in `(0,∞]`, then the kernels of `A + D_R` converge in `ℓ¹(ℤ³)`, and the kernels on tori whose side tends to infinity converge to that on `ℤ³`, in `ℓ¹` of the cube. The mass is
left out (`λ = 0`), since for the Ising limit only `λ_i/g_i` converges. -/
def InteractionContinuous.Stmt : Prop :=
  ∀ (ι : Type) (l : Filter ι) (εs : ι → ℝ) (Rs : ι → ℝ≥0∞) (ε : ℝ) (R : ℝ≥0∞),
    (∀ᶠ i in l, εs i ∈ Set.Icc (0 : ℝ) (1 / 5) ∧ 0 < Rs i) → 0 < R → Tendsto εs l (𝓝 ε) → Tendsto Rs l (𝓝 R) →
      Tendsto (fun i => ∑' x : Site, ENNReal.ofReal |cutInteraction (εs i) 0 (Rs i) x - cutInteraction ε 0 R x|) l (𝓝 0) ∧
      ∀ (Ns : ι → ℕ) [∀ i, NeZero (Ns i)], Tendsto Ns l atTop →
        Tendsto (fun i => ∑ x : TorusSite (Ns i), |torusCutInteraction (Ns i) (εs i) 0 (Rs i) x 0 - cutInteraction ε 0 R (torusRep x)|) l (𝓝 0)

end Phi44Eps
