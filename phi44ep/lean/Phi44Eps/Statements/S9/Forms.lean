module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Statements.S9.Amplitude
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Finset.Sort

/-!
# Norms of forms, and functions of the source (paper, Section 9.5, lines 3087–3139)

Paper `paper/phi44eps.tex`, e.src.norm (line 3097), `‖·‖₀` (3101), e.src.dW (3111), e.src.linear (3126), e.src.truncate (3133).

**Forms.** `SourceForm ℓ` is the type of the forms `T(h)[q₁,…,q_ℓ]`, for a source `h` and test functions `q_i` on `ℝ³`.
* `formNorm T = ‖T‖` (e.src.norm) is a number in `[0,∞]`. The integral over `a₂,…,a_ℓ` with `a₁ = 0` is one over `Fin ℓ → ℝ³` with the measure `pinnedVolume ℓ`, a point mass at `0` for the
  first coordinate and Lebesgue measure for the others. The integrand contains the function `formSup T` of `a`, a supremum over uncountably many `x`, `h`, `q`. It is lower semicontinuous, hence
  measurable, for every form that changes continuously if the tests are translated (`FormSupMeasurable.Stmt`); all forms of the paper are of this kind.
* `formNormZero T = ‖T‖₀`.

**Functions of the source.** On `ℤ³` a function `T` of the source, as `log Z_R`, is given only by its derivatives of order `ℓ ≥ 1` (lines 206, 3111, 3128: "On `ℤ³` the trace itself may be
infinite"). So it is encoded by them: a `SourceJet` is a family `T ℓ h [q₁,…,q_ℓ] = ∂^ℓ T(h)[q₁,…,q_ℓ]`, for sources `h` and directions `q_i` with finite support, and `IsSourceJet T` says that it is a
family of derivatives: symmetric, linear in each direction, and `∂^{ℓ+1}T` is the derivative of `∂^ℓ T` in the source. The value at `ℓ = 0` is never read.
* `logZJet ε g lam R` is `log Z_R` (e.src.dW); its forms in units of `R` are `runningWDeriv` of the core (`jetForm_logZJet`).
* `jetForm ε R T ℓ` is the form `(h,q) ↦ ∂^ℓ T(h^R)[q₁^R,…,q_ℓ^R]`, and `jetNorm ε R T ℓ = [T]_{ℓ,R}`.
* `jetTrace Q T ℓ` and `jetDrift Q W T ℓ` are the derivatives of order `ℓ` of `tr(Q ∂²T)` and of `⟨∂W, Q ∂T⟩`.
* `IsLocalJet T` is e.src.truncate.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Forms and their norms -/

/-- The forms `T(h)[q₁,…,q_ℓ]` of a source `h` and `ℓ` test functions on `ℝ³` (line 3094). -/
abbrev SourceForm (l : ℕ) := (Space → ℝ) → (Fin l → Space → ℝ) → ℝ

/-- `T(h)[q₁,…,q_ℓ]` is "linear in each test function" (line 3094), for sources `h ∈ C²` with `[h]_0 < ∞` and test functions in `C²_c(ℝ³)`. -/
def IsMultilinearForm {l : ℕ} (T : SourceForm l) : Prop :=
  ∀ h, IsC2Source h → ∀ q : Fin l → Space → ℝ, (∀ i, ContDiff ℝ 2 (q i) ∧ HasCompactSupport (q i)) → ∀ (i : Fin l) (u v : Space → ℝ) (a b : ℝ),
    ContDiff ℝ 2 u → HasCompactSupport u → ContDiff ℝ 2 v → HasCompactSupport v →
      T h (Function.update q i (a • u + b • v)) = a * T h (Function.update q i u) + b * T h (Function.update q i v)

/-- The measure `da₂ ⋯ da_ℓ` on the centres `(a₁,…,a_ℓ)` with `a₁ = 0` (e.src.norm). -/
def pinnedVolume (l : ℕ) : Measure (Fin l → Space) := Measure.pi fun i => if i.val = 0 then Measure.dirac 0 else volume

/-- The supremum in e.src.norm, a function of the centres `a`: over `x ∈ ℝ³`, all sources `h ∈ C²` with `[h]_0 < ∞`, and unit tests `q_i` at `x + a_i`, of
`|T(h)[q₁,…,q_ℓ]| / (1 + max_i [h]_{x+a_i})^{40ℓ}`. -/
def formSup {l : ℕ} (T : SourceForm l) (a : Fin l → Space) : ℝ≥0∞ :=
  ⨆ (x : Space) (h : Space → ℝ) (_ : IsC2Source h) (q : Fin l → Space → ℝ) (_ : ∀ i, IsUnitTest (x + a i) (q i)),
    ENNReal.ofReal (|T h q| / (1 + ⨆ i, c2Amplitude h (x + a i)) ^ (40 * l))

/-- The norm `‖T‖ = ∫ (1 + diam a)^400 sup_{x,h,q} |T(h)[q]| / (1 + max_i [h]_{x+a_i})^{40ℓ} da₂⋯da_ℓ` of a form of order `ℓ ≥ 1` (e.src.norm, line 3097). -/
def formNorm {l : ℕ} (T : SourceForm l) : ℝ≥0∞ := ∫⁻ a, ENNReal.ofReal ((1 + configDiam a) ^ 400) * formSup T a ∂pinnedVolume l

/-- `‖T‖₀`: the supremum of `|T(0)[q₁,…,q_ℓ]|` over all unit tests, at arbitrary points (line 3101). -/
def formNormZero {l : ℕ} (T : SourceForm l) : ℝ≥0∞ :=
  ⨆ (a : Fin l → Space) (q : Fin l → Space → ℝ) (_ : ∀ i, IsUnitTest (a i) (q i)), ENNReal.ofReal |T 0 q|

/-! ### Functions of the source on `ℤ³` -/

/-- A function `T` of the sources on `ℤ³`, given by its derivatives `T ℓ h q = ∂^ℓ T(h)[q₁,…,q_ℓ]` of order `ℓ ≥ 1`. -/
abbrev SourceJet := (l : ℕ) → Field → (Fin l → Field) → ℝ

/-- The family `T` consists of the derivatives of a function of the source: for every source `h` and directions with finite support `∂^ℓ T(h)` is symmetric and linear in each direction, and
`∂^{ℓ+1} T(h)[q₁,…,q_ℓ,q']` is the derivative of `∂^ℓ T(h)[q₁,…,q_ℓ]` in `h` in the direction `q'`. -/
structure IsSourceJet (T : SourceJet) : Prop where
  symm : ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → ∀ σ : Equiv.Perm (Fin l), T l h (q ∘ σ) = T l h q
  linear : ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → ∀ (i : Fin l) (u v : Field) (a b : ℝ), u.support.Finite → v.support.Finite →
    T l h (Function.update q i (a • u + b • v)) = a * T l h (Function.update q i u) + b * T l h (Function.update q i v)
  deriv : ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → ∀ q' : Field, q'.support.Finite →
    HasDerivAt (fun t : ℝ => T l (h + t • q') q) (T (l + 1) h (Fin.snoc (α := fun _ => Field) q q')) 0

/-- `log Z_R` as a function of the source: its derivatives are the joint cumulants of the variables `⟨q_i,φ⟩` under `E_{R,h}` (lines 206, 2799). -/
def logZJet (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : SourceJet := fun _ h q => logZDeriv (cutLaw ε g lam R h) q

/-- The form `(h,q) ↦ ∂^ℓ T(h^R)[q₁^R,…,q_ℓ^R]` of the derivative of order `ℓ` in units of `R` (e.src.dW, line 3111). -/
def jetForm (ε R : ℝ) (T : SourceJet) (l : ℕ) : SourceForm l := fun h q => T l (unitSource ε R h) fun i => unitSource ε R (q i)

/-- The norm `[T]_{ℓ,R}` (e.src.dW, line 3111). -/
def jetNorm (ε R : ℝ) (T : SourceJet) (l : ℕ) : ℝ≥0∞ := formNorm (jetForm ε R T l)

/-- The derivative of order `ℓ ≥ 1` of `tr(Q ∂²T) = ∑_{x,y} Q(x-y) ∂²T(h)[δ_x,δ_y]` in the source. For `1 ≤ ℓ ≤ 7` the double series converges absolutely if the norms of `∂^{ℓ+2}T` are finite (e.src.point);
for `log Z_R` and the functions of Sections 10, 13 and 14, which decay exponentially, for every `ℓ`. -/
def jetTrace (Q : Site → ℝ) (T : SourceJet) (l : ℕ) (h : Field) (q : Fin l → Field) : ℝ :=
  ∑' p : Site × Site, Q (p.1 - p.2) *
    T (l + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single p.1 1)) (Pi.single p.2 1))

/-- The subfamily `q_I` of the `q_i` with `i ∈ I`, in their order, followed by the function `u`. -/
def subfamilySnoc {l : ℕ} (q : Fin l → Field) (I : Finset (Fin l)) (u : Field) : Fin (I.card + 1) → Field :=
  Fin.snoc (α := fun _ => Field) (fun j => q (I.orderEmbOfFin rfl j)) u

/-- The derivative of order `ℓ ≥ 1` of `⟨∂W, Q ∂T⟩ = ∑_{x,y} Q(x-y) ∂W(h)[δ_x] ∂T(h)[δ_y]` in the source, by the product rule:
`∑_{I ⊂ {1,…,ℓ}} ∑_{x,y} Q(x-y) ∂^{|I|+1}W(h)[q_I,δ_x] ∂^{ℓ-|I|+1}T(h)[q_{I^c},δ_y]`. -/
def jetDrift (Q : Site → ℝ) (W T : SourceJet) (l : ℕ) (h : Field) (q : Fin l → Field) : ℝ :=
  ∑ I : Finset (Fin l), ∑' p : Site × Site,
    Q (p.1 - p.2) * W (I.card + 1) h (subfamilySnoc q I (Pi.single p.1 1)) * T (Iᶜ.card + 1) h (subfamilySnoc q Iᶜ (Pi.single p.2 1))

/-- `ψ ∈ C²_c(ℝ³)` has values in `[0,1]` and is equal to one on the unit ball (line 3130). -/
structure IsCutoffProfile (ψ : Space → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 ψ
  compact : HasCompactSupport ψ
  mem_Icc : ∀ z, ψ z ∈ Set.Icc 0 1
  eq_one : ∀ z, ‖z‖ ≤ 1 → ψ z = 1

/-- The source `ψ_L h`, with `ψ_L = ψ(·/L)` (line 3130). -/
def truncatedSource (ψ : Space → ℝ) (L : ℝ) (h : Field) : Field := fun x => ψ (scaledSite L x) * h x

/-- **Local functions of the source** (e.src.truncate, line 3133): for `ℓ ≥ 1`, every source `h` and all directions, `∂^ℓ T(ψ_L h)[q₁,…,q_ℓ] → ∂^ℓ T(h)[q₁,…,q_ℓ]` as `L → ∞`. The paper
writes this in units of `R`, with a fixed `ψ`; here it is on the lattice, for directions with finite support (these are the functions `q^R` with `q ∈ C²_c(ℝ³)`), and for every `ψ`, so that it does not
depend on a choice. For a function whose derivatives have finite norms of all orders, the condition for one `ψ` implies it for all `ψ`. -/
def IsLocalJet (T : SourceJet) : Prop :=
  ∀ ψ, IsCutoffProfile ψ → ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) →
    Tendsto (fun L : ℝ => T l (truncatedSource ψ L h) q) atTop (𝓝 (T l h q))

/-! ### Background and intermediate statements -/

/-- **The integrand of the norm is measurable** (background for e.src.norm). If the values of a form change continuously when the test functions are translated, then the supremum `formSup T` is a lower
semicontinuous function of the centres. (Proof: `[h]_y` is continuous in `y`; a unit test at `x + a_i`, translated by `a'_i - a_i`, is a unit test at `x + a'_i`.) The forms of the paper have this property:
the derivatives of functions of the source on a lattice depend on the test functions through finitely many of their values, and the forms e.fix.form are integrals of products of test functions. -/
def FormSupMeasurable.Stmt : Prop :=
  ∀ (l : ℕ) (T : SourceForm l),
    (∀ h, IsC2Source h → ∀ q : Fin l → Space → ℝ, (∀ i, ContDiff ℝ 2 (q i) ∧ HasCompactSupport (q i)) →
      Continuous fun v : Fin l → Space => T h fun i z => q i (z - v i)) →
    LowerSemicontinuous (formSup T)

/-- **The norm bounds single values** (e.src.point, line 3104; unnumbered fact with its proof at 3106). Paper: "for unit tests `q_i` at `a_i`,
`|T(h)[q₁,…,q_ℓ]| ≤ C ‖T‖ (1 + diam a)^{-400} (1 + max_i [h]_{a_i})^{40ℓ}`." The constant depends on the order `ℓ`; the paper has `ℓ ≤ 8`. -/
def FormPointBound.Stmt : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∃ C : ℝ, 0 < C ∧ ∀ T : SourceForm l, IsMultilinearForm T →
    ∀ (h : Space → ℝ) (a : Fin l → Space) (q : Fin l → Space → ℝ), IsC2Source h → (∀ i, IsUnitTest (a i) (q i)) →
      ENNReal.ofReal |T h q| ≤ ENNReal.ofReal (C / (1 + configDiam a) ^ 400 * (1 + ⨆ i, c2Amplitude h (a i)) ^ (40 * l)) * formNorm T

/-- **Extension of lattice functions** (background; line 3175: "We extend functions on `ℤ³` to `ℝ³`, with derivatives of order at most two that are comparable with the lattice differences"). For `R ≥ 1`
there is a linear map `E` from the functions on `ℤ³` to those on `ℝ³` with `(E h)^R = h`; the `C²` amplitude of `E h` is at most a constant times the amplitude of line 3076 of `h` at the length `R`; and
`E h(z)` depends only on the values of `h` at a bounded distance from `R z`. In particular every source on `ℤ³` is `f^R` for an `f ∈ C²(ℝ³)` with `[f]_0 < ∞`. -/
def LatticeExtension.Stmt : Prop :=
  ∃ C : ℝ, ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ R : ℝ, 1 ≤ R → ∃ E : Field →ₗ[ℝ] (Space → ℝ),
    (∀ h, unitSource ε R (E h) = h) ∧
    (∀ h, IsSource h → IsC2Source (E h) ∧ ∀ a, c2Amplitude (E h) a ≤ C * differenceAmplitude ε R (R • a) h) ∧
    (∀ h z, (∀ x, ‖siteToSpace x - R • z‖ ≤ C → h x = 0) → E h z = 0) ∧
    ∀ (k : ℕ) (i : Fin k → Fin 3) (z : Space), k ≤ 2 → Measurable fun h : Field => coordDeriv i (E h) z

/-- **`log Z_R` as a local function of the source** (unnumbered facts, lines 201–206, 2799 and 3135). For `χ_R < ∞` the law `E_{R,h}` exists for every source, the joint cumulants of the variables `⟨q_i,φ⟩` are
the derivatives of each other in the source, and they satisfy e.src.truncate: "The cumulants of `E_{R,h}` satisfy (e.src.truncate), since this law is the limit of the laws with the sources `ψ_L h`". -/
def LogZIsLocalJet.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    (∀ h, IsSource h → LatticeLawExists ε g lam (cutKernel ε R) h) ∧ IsSourceJet (logZJet ε g lam R) ∧ IsLocalJet (logZJet ε g lam R)

/-- **The flow equation of `log Z_R` at every source** (unnumbered fact, lines 201–206 and 3171). Paper: "only the derivatives … of order `ℓ ≥ 1` are meant. For each law … they follow on tori from
(e.heatflow). … So the equations pass to `ℤ³`." With `Q_R = α d_R K_R` (`flowKernel ε R`): the derivatives of order `ℓ ≥ 1` in the source of
`R ∂_R log Z_R = ½ tr(Q_R ∂² log Z_R) + ½ ⟨∂ log Z_R, Q_R ∂ log Z_R⟩`, on an open set of lengths where `χ_R < ∞`. The series in both terms converge absolutely, which is asserted. -/
def LogZFlow.Stmt : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → cutSusceptibility ε g lam R < ⊤ →
    ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) →
      (Summable fun p : Site × Site => flowKernel ε R (p.1 - p.2) *
        logZJet ε g lam R (l + 1 + 1) h (Fin.snoc (α := fun _ => Field) (Fin.snoc (α := fun _ => Field) q (Pi.single p.1 1)) (Pi.single p.2 1))) ∧
      (∀ I : Finset (Fin l), Summable fun p : Site × Site => flowKernel ε R (p.1 - p.2) * logZJet ε g lam R (I.card + 1) h (subfamilySnoc q I (Pi.single p.1 1)) *
        logZJet ε g lam R (Iᶜ.card + 1) h (subfamilySnoc q Iᶜ (Pi.single p.2 1))) ∧
      HasDerivAt (fun r => logZJet ε g lam r l h q)
        (R⁻¹ * (jetTrace (flowKernel ε R) (logZJet ε g lam R) l h q / 2 + jetDrift (flowKernel ε R) (logZJet ε g lam R) (logZJet ε g lam R) l h q / 2)) R

/-! ### Checks -/

/-- The forms of `log Z_R` in units of `R` are the derivatives `d^ℓ W_R` of the core (e.src.dW). -/
theorem jetForm_logZJet (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (l : ℕ) :
    jetForm ε R (logZJet ε g lam R) l = fun h q => runningWDeriv ε g lam R h q := rfl

/-- The norm `‖T‖₀` reads the form only at zero source. -/
theorem formNormZero_congr {l : ℕ} {T T' : SourceForm l} (h : ∀ q, T 0 q = T' 0 q) : formNormZero T = formNormZero T' := by
  simp only [formNormZero, h]

theorem formSup_zero {l : ℕ} : formSup (fun _ _ => 0 : SourceForm l) = 0 := by
  funext a
  simp [formSup]

/-- The norm of the zero form is zero. -/
theorem formNorm_zero {l : ℕ} : formNorm (fun _ _ => 0 : SourceForm l) = 0 := by
  simp [formNorm, formSup_zero]

end Phi44Eps
