module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Statements.S6.Reflection
public import Mathlib.Probability.Moments.Variance

/-!
# The critical point: reflection positivity, Lemma 5.9 (infrared bound), Proposition 5.10

Paper `paper/phi44eps.tex`, lines 1062–1124.

`MirrorPlane` are the planes `x_i = k`, `x_i = k + ½` and `x_i ± x_j = k` of line 1065. Those with the sign `-` and the coordinate planes are `LatticePlane` of Section 6; the planes
`x_i + x_j = k` are added here.
-/

@[expose] public section

open Finset MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Reflection positivity -/

/-- The planes of line 1065: those of Section 6 (`x_i = m/2` and `x_i - x_j = m`), and `antidiag i j m`, the plane `x_i + x_j = m`. -/
inductive MirrorPlane where
  | lattice (P : LatticePlane)
  | antidiag (i j : Fin 3) (hij : i ≠ j) (m : ℤ)

namespace MirrorPlane

/-- An integer that is zero on the plane and whose sign tells the side of a site. -/
def height : MirrorPlane → Site → ℤ
  | lattice P, x => P.height x
  | antidiag i j _ m, x => x i + x j - m

/-- The reflection `ϑ` in the plane. -/
def reflect : MirrorPlane → Site → Site
  | lattice P, x => P.reflect x
  | antidiag i j _ m, x => fun k => if k = i then m - x j else if k = j then m - x i else x k

theorem height_reflect (P : MirrorPlane) (x : Site) : P.height (P.reflect x) = -P.height x := by
  cases P with
  | lattice P => exact P.height_reflect x
  | antidiag i j hij m => simp [height, reflect, hij.symm]; ring

theorem reflect_reflect (P : MirrorPlane) (x : Site) : P.reflect (P.reflect x) = x := by
  cases P with
  | lattice P => exact P.reflect_reflect x
  | antidiag i j hij m =>
    funext k
    by_cases h : k = i
    · subst h; simp [reflect, hij.symm]
    · by_cases h' : k = j
      · subst h'; simp [reflect, h]
      · simp [reflect, h, h']

end MirrorPlane

/-- **The kernel of `-A` is reflection positive** (unnumbered fact, line 1071; intermediate statement). Paper: "the matrix `-A(x,ϑy)` is positive semidefinite", with `x, y` in one open half-space, for the
reflection `ϑ` in each of the planes of line 1065. Finite sums. -/
def KernelReflectionPositive.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (P : MirrorPlane) (s : Finset Site) (a : Site → ℝ), (∀ x ∈ s, 0 < P.height x) →
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, a x * -kineticKernel ε (x - P.reflect y) * a y

/-- `F` depends only on the spins at the sites with nonnegative height, that is, in a closed half-space. -/
def DependsOnHalfSpace (P : MirrorPlane) (F : Field → ℝ) : Prop := ∀ φ φ' : Field, (∀ x, 0 ≤ P.height x → φ x = φ' x) → F φ = F φ'

/-- **Reflection positivity** (e.ferro.rp, line 1073, unnumbered fact). Paper: "Hence for free laws in symmetric sets and for the free state, `E[F(φ) F(φ∘ϑ)] ≥ 0` for all `F ∈ L²` which depend only on the spins in one of the two closed
half-spaces." The law has no cutoff (line 1065) and no field.

Form. `F` is a measurable function in `L²`. The half-space is `{height ≥ 0}`; a function `F` of the spins in the other one gives the same integral as `F(φ∘ϑ)`, which depends on the spins in this one. The product is integrable. A
symmetric set is a finite `Λ` with `ϑΛ = Λ`. -/
def ReflectionPositivity.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ (P : MirrorPlane) (F : Field → ℝ), Measurable F → DependsOnHalfSpace P F →
    (∀ Λ : Finset Site, (∀ x ∈ Λ, P.reflect x ∈ Λ) → MemLp F 2 (cutBoxLaw ε g lam ⊤ Λ) →
      Integrable (fun φ => F φ * F fun x => φ (P.reflect x)) (cutBoxLaw ε g lam ⊤ Λ) ∧ 0 ≤ ∫ φ, F φ * F (fun x => φ (P.reflect x)) ∂cutBoxLaw ε g lam ⊤ Λ) ∧
    LatticeLawExists ε g lam 0 0 ∧
    (MemLp F 2 (latticeLaw ε g lam 0 0) →
      Integrable (fun φ => F φ * F fun x => φ (P.reflect x)) (latticeLaw ε g lam 0 0) ∧ 0 ≤ ∫ φ, F φ * F (fun x => φ (P.reflect x)) ∂latticeLaw ε g lam 0 0)

/-- **Reflection positivity on tori** (unnumbered fact, line 1095: "On these tori (e.ferro.rp) holds for the reflections in pairs of parallel coordinate planes … for every single-spin law, hence in a uniform field"). The side `N` is even, the law has no cutoff and
a uniform field `h` of any sign.

Form. By translation invariance it is enough to have the planes through the origin: `x_i ↦ -x_i`, which fixes the planes `x_i = 0` and `x_i = N/2`, with the closed half `{0,…,N/2}`; and `x_i ↦ 1 - x_i`, which exchanges the halves `{1,…,N/2}` and
`{N/2+1,…,N}`. -/
def TorusReflectionPositivity.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam h : ℝ), IsFerroParam g (-lam) → ∀ (N : ℕ) [NeZero N], Even N →
    ∀ (i : Fin 3) (k : Fin 2) (F : TorusField N → ℝ), Measurable F →
      let ϑ : TorusSite N → TorusSite N := fun x j => if j = i then ((k : ℕ) : ZMod N) - x j else x j
      let μ : Measure (TorusField N) := torusLaw N ε g lam 0 fun _ => h
      (∀ φ φ' : TorusField N, (∀ x, (k : ℕ) ≤ (x i).val → (x i).val ≤ N / 2 → φ x = φ' x) → F φ = F φ') → MemLp F 2 μ →
        Integrable (fun φ => F φ * F fun x => φ (ϑ x)) μ ∧ 0 ≤ ∫ φ, F φ * F (fun x => φ (ϑ x)) ∂μ

/-- **The kernel of `-A` on a torus is reflection positive** (unnumbered fact, lines 1071 and 1095; intermediate statement for Lemma 5.9(i)). On a torus of even side `N`, for the reflections in the pairs of parallel
coordinate planes: `x_i ↦ -x_i` (`k = 0`, open half `0 < x_i < N/2`) and `x_i ↦ 1 - x_i` (`k = 1`, half `1 ≤ x_i ≤ N/2`), the matrix `-A(x,ϑy)` with `x, y` in the open half is positive semidefinite. This is the
condition of Fröhlich, Simon and Spencer; their proof of the bound uses it, and not only `TorusReflectionPositivity.Stmt`, because the weights with a shift of the field are not reflection invariant. -/
def TorusKernelReflectionPositive.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (N : ℕ) [NeZero N], Even N → ∀ (i : Fin 3) (k : Fin 2) (a : TorusField N),
    (∀ x, a x ≠ 0 → 0 < (x i).val ∧ (x i).val < N / 2 + (k : ℕ)) →
      0 ≤ ∑ x, ∑ y, a x * -torusKineticKernel N ε (x - fun j => if j = i then ((k : ℕ) : ZMod N) - y j else y j) * a y

/-! ### Lemma 5.9 -/

/-- **Lemma 5.9(i)** (`l.ferro.ir`, line 1078; infrared bound). Paper: "On tori of even side, without cutoff, in uniform fields, `var(⟨f,φ⟩) ≤ ⟨f, A⁻¹f⟩` if `∑_x f(x) = 0`."

Form. `A` is singular on the torus; on the functions with sum zero its inverse has the kernel `torusGreenKernel N ε` (the pseudo-inverse), and `⟨f, A⁻¹f⟩ = ∑_{x,y} f(x) A⁻¹(x-y) f(y)`. The mass is arbitrary and the uniform field has any sign. -/
def InfraredBound.partTorus.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam h : ℝ), IsFerroParam g (-lam) → ∀ (N : ℕ) [NeZero N], Even N →
    HasExpMoments (torusLaw N ε g lam 0 fun _ => h) ∧
    ∀ f : TorusField N, ∑ x, f x = 0 →
      Var[fun φ => ∑ x, f x * φ x; torusLaw N ε g lam 0 fun _ => h] ≤ ∑ x, ∑ y, f x * torusGreenKernel N ε (x - y) * f y

/-- **Lemma 5.9(ii)** (`l.ferro.ir`, line 1078; infrared bound). Paper: "Let `λ ≥ λ_c`, or `b ≤ b_c`. For the free state on `ℤ³`, `f` with finite support, `r ≥ 1` and `0 < R ≤ ∞`, `E[⟨f,φ⟩²] ≤ ⟨f, A⁻¹f⟩` and
`∑_{|x| ≤ r} G_R(x) ≤ C r^α`." The first bound is for the free state without cutoff; `C` is absolute.

Form. The hypothesis on the mass is: `λ ≥ λ_c`, or `χ(λ') < ∞` for every `λ' > λ` (with `b' = -λ' > 0` in the Ising model). The first alternative implies the second without Proposition 5.10: the set `{χ < ∞}` is not
empty (Lemma 5.7(i) with `Λ = {0}`) and upward closed (`FreeLawLimits.partMonotone`), whether or not it is bounded below. So prove the bounds under the second alternative; do not use `partFinite` here, which is proved from
this statement (line 1117). `⟨f,φ⟩` is the sum over the finite set `s`. The second bound is in `ℝ≥0∞`. -/
def InfraredBound.partLattice.Stmt : Prop :=
  ∃ C : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    (criticalMass ε g ≤ lam ∨ ∀ lam' > lam, IsFerroParam g (-lam') → susceptibility ε g lam' 0 < ⊤) →
      LatticeLawExists ε g lam 0 0 ∧
      (∀ (s : Finset Site) (f : Site → ℝ),
        ∫ φ, linearSum s f φ ^ 2 ∂latticeLaw ε g lam 0 0 ≤ ∑ x ∈ s, ∑ y ∈ s, f x * greenKernel ε (x - y) * f y) ∧
      ∀ (R : ℝ≥0∞) (r : ℝ), 0 < R → 1 ≤ r →
        CutLawTopExists ε g lam R 0 ∧
        ∑' x : {x : Site // siteNorm x ≤ r}, ENNReal.ofReal (twoPoint (cutLawTop ε g lam R 0) x.1) ≤ ENNReal.ofReal (C * r ^ alphaExp ε)

/-! ### Proposition 5.10 -/

/-- **Proposition 5.10(i)** (`p.ferro.crit`, line 1105; the critical point). Paper: "If `g < ∞`, then `-∞ < λ_c ≤ 0`, and `χ(λ) ≤ 1/λ` for `λ > 0`. If `g = ∞`, then `0 < b_c ≤ A⁻¹(0)`."

Form. `λ_c = criticalMass ε g` is the infimum of the set `{λ : χ(λ) < ∞}`; "`-∞ < λ_c`" is that this set is bounded below, and it is not empty, so that `λ_c` is the paper's number. For `g = ∞`, `b_c = -λ_c`. -/
def SusceptibilityThreshold.partFinite.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g →
    {lam : ℝ | susceptibility ε g lam 0 < ⊤}.Nonempty ∧ BddBelow {lam : ℝ | susceptibility ε g lam 0 < ⊤} ∧
    (g < ⊤ → criticalMass ε g ≤ 0 ∧ ∀ lam : ℝ, 0 < lam → susceptibility ε g lam 0 ≤ ENNReal.ofReal (1 / lam)) ∧
    (g = ⊤ → 0 < -criticalMass ε g ∧ -criticalMass ε g ≤ greenKernel ε 0)

/-- **Proposition 5.10(ii)** (`p.ferro.crit`, line 1105). Paper: "The susceptibility is finite for `λ > λ_c`, increases to infinity as `λ ↓ λ_c`, and is infinite at `λ_c`."

For `g = ∞` the masses are those with `b = -λ > 0`; `λ_c` is one of them by part (i). -/
def SusceptibilityThreshold.partDivergence.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g →
    IsFerroParam g (-criticalMass ε g) ∧
    (∀ lam : ℝ, IsFerroParam g (-lam) → criticalMass ε g < lam → susceptibility ε g lam 0 < ⊤) ∧
    AntitoneOn (fun lam : ℝ => susceptibility ε g lam 0) {lam | IsFerroParam g (-lam)} ∧
    Tendsto (fun lam : ℝ => susceptibility ε g lam 0) (𝓝[>] criticalMass ε g) (𝓝 ⊤) ∧
    susceptibility ε g (criticalMass ε g) 0 = ⊤

/-- **Proposition 5.10(iii)** (`p.ferro.crit`, line 1105). Paper: "For every `R < ∞`, `χ_R` is finite at the critical point and in a neighbourhood of it." -/
def SusceptibilityThreshold.partCutoff.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → ∀ R : ℝ, 0 < R →
    cutSusceptibility ε g (criticalMass ε g) R < ⊤ ∧ ∀ᶠ lam in 𝓝 (criticalMass ε g), cutSusceptibility ε g lam R < ⊤

end Phi44Eps
