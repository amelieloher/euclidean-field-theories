module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S8.Insertion
public import Phi44Eps.Statements.S9.Forms

/-!
# The response at arbitrary sources

Paper `paper/phi44eps.tex`, Section 14.2, lines 5155–5254: Proposition 14.2 (`p.therm.energy`), Lemma 14.3 (`l.therm.forget`), and the facts of lines 5158–5169 that their proofs use.

A function of the source is a `SourceJet` (Section 9): the family of its derivatives of order `ℓ ≥ 1`. "Only their derivatives are used, since the functions themselves may be infinite" (line 5165).

* `insertionJet ε g lam R r` is `h ↦ E_{R,h}[𝓑_r]`, `𝓑_r = ½⟨φ,Q_rφ⟩`, `Q_r = α d_r K_r = flowKernel ε r`. The derivative of order `ℓ` of `E_{R,h}[X]` in the source is the joint cumulant of `X` and
  `⟨q₁,φ⟩,…,⟨q_ℓ,φ⟩` under `E_{R,h}`; with `X = φ(y)φ(z)` it is summed over `y`, `z` with the weight `½Q_r(y-z)`.
* `responseJet ε g lam R r` is `F_{r,R}` (line 5167). The constant `E_R[𝓑_r]` does not change the derivatives.
* `massJet ε g lam R` is `-∂_λ log Z_R`, and `∂_b log Z_R` for the Ising model (lines 5163, 5381, 5404).
* `jetResponse ε g lam R T = θ_R[T] = χ_R⁻¹ ∑ₓ ∂²T(0)(0,x)` (line 5194).
* `IsEvenJet`, `IsInvariantJet`: the function of the source is even, and invariant under translations.
* `SolvesSourceFlow ε g lam T I`: the family `R ↦ T_R` solves e.therm.linear at the lengths in `I`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps

section

variable (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ)

/-- The derivative of order `l` of `h ↦ E_{R,h}[φ(y)φ(z)]` in the directions `q₁,…,q_l`: the joint cumulant of `φ(y)φ(z)`, `⟨q₁,φ⟩`, …, `⟨q_l,φ⟩` under `E_{R,h}`. -/
def pairMeanDeriv (y z : Site) (l : ℕ) (h : Field) (q : Fin l → Field) : ℝ :=
  jointCumulant (cutLaw ε g lam R h) (Fin.cons (α := fun _ => Field → ℝ) (fun φ => φ y * φ z) fun i φ => fieldPairing (q i) φ)

/-- The function `h ↦ E_{R,h}[𝓑_r]` of the source, `𝓑_r = ½⟨φ,Q_rφ⟩` (line 5050), through its derivatives of order `l ≥ 1`. -/
def insertionJet (r : ℝ) : SourceJet := fun l h q => (1 / 2) * ∑' p : Site × Site, flowKernel ε r (p.1 - p.2) * pairMeanDeriv ε g lam R p.1 p.2 l h q

/-- `F_{r,R}(h) = (E_{R,h}[𝓑_r] - E_R[𝓑_r])/θ_{r,R}` (line 5167), through its derivatives of order `l ≥ 1`. -/
def responseJet (r : ℝ) : SourceJet := fun l h q => insertionJet ε g lam R r l h q / response ε g lam R r

/-- `-∂_λ log Z_R` as a function of the source, for `g < ∞`; for the Ising model `∂_b log Z_R`, `b = -λ` (lines 5163, 5381, 5404). -/
def massJet : SourceJet := fun l h q => -deriv (fun lam' => logZJet ε g lam' R l h q) lam

/-- `θ_R[T] = χ_R⁻¹ ∑ₓ ∂²T(0)(0,x)` (line 5194), for a translation invariant function `T` of the source. -/
def jetResponse (T : SourceJet) : ℝ := (cutChi ε g lam R)⁻¹ * ∑' x : Site, T 2 0 ![Pi.single 0 1, Pi.single x 1]

end

/-- The function of the source is even: its derivatives of order `l` satisfy `∂^l T(-h) = (-1)^l ∂^l T(h)`. -/
def IsEvenJet (T : SourceJet) : Prop :=
  ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → T l (-h) q = (-1) ^ l * T l h q

/-- The function of the source is invariant under the translations of `ℤ³`. -/
def IsInvariantJet (T : SourceJet) : Prop :=
  ∀ (a : Site) (l : ℕ), 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) →
    T l (fun x => h (x - a)) (fun i x => q i (x - a)) = T l h q

/-- The equation (e.therm.linear, line 5160), `R ∂_R T_R = ½ tr(Q_R ∂²T_R) + ⟨∂ log Z_R, Q_R ∂T_R⟩`, at the lengths `R ∈ I`: the derivatives of both sides in the source, of every order `l ≥ 1`, are equal.
This is e.src.linear with `ϰ = 0` and `S = 0`, in the form of `IsLossSolution` of Section 9 (which has the condition `|ϰ - α| ≤ 1/50`, so it does not contain this case). The series in `jetTrace` and `jetDrift` converge absolutely
for `ℓ ≤ 7` if the norms of the derivatives are finite, and for every `ℓ` for the functions of this section, which decay exponentially. -/
def SolvesSourceFlow (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (T : ℝ → SourceJet) (I : Set ℝ) : Prop :=
  ∀ R ∈ I, ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) →
    HasDerivAt (fun R' => T R' l h q)
      (R⁻¹ * (jetTrace (flowKernel ε R) (T R) l h q / 2 + jetDrift (flowKernel ε R) (logZJet ε g lam R) (T R) l h q)) R

/-- The hypotheses of Lemma 14.3 on `T_R`, `r ≤ R < R₁` (line 5200): "an even and translation invariant solution of (e.therm.linear) which is local and whose derivatives of every order have finite norms,
bounded for `R` in compact intervals".

Form. As in `IsLossSolution` of Section 9: at the initial length `r` the derivatives of `T_R` are continuous only, and the equation is assumed for `R > r`. -/
structure IsSourceSolution (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (T : ℝ → SourceJet) (r R₁ : ℝ) : Prop where
  jet : ∀ R ∈ Set.Ico r R₁, IsSourceJet (T R)
  even : ∀ R ∈ Set.Ico r R₁, IsEvenJet (T R)
  invariant : ∀ R ∈ Set.Ico r R₁, IsInvariantJet (T R)
  isLocal : ∀ R ∈ Set.Ico r R₁, IsLocalJet (T R)
  continuous : ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → ContinuousOn (fun R => T R l h q) (Set.Ico r R₁)
  solves : SolvesSourceFlow ε g lam T (Set.Ioo r R₁)
  norm_bdd : ∀ l, 1 ≤ l → ∀ R₂ < R₁, ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ R ∈ Set.Icc r R₂, jetNorm ε R (T R) l ≤ M

/-- **The two functions of the source in Section 14** (lines 5158–5165; unnumbered facts). Paper: "`T_R(h) = E_{R,h}[B]` solves (e.therm.linear) … The derivative of `log Z_R` in the bare mass solves the same equation." "By Proposition 9.4
these sums converge absolutely, also for sources `h` of infinite extent … So the norms are finite, and bounded for `R` in compact intervals, and the functions are local." Line 5196: "`θ_R[F_{r,R}] = 1`, and if `T_R` is the derivative of
`log Z_R` in a parameter, then `θ_R[T_R]` is that of `log χ_R`."

Form. For a law that is weak on `[R_*,R₁)`; `B = 𝓑_r` with `R_* ≤ r`, and the lengths are `R ∈ [r,R₁)`. The absolute convergence of the series in `insertionJet` and the existence of the derivatives in `massJet` are asserted.
For `θ_R` the series over `x` converges absolutely. -/
def SourceFunctionals.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r R₁ : ℝ, K.Rstar ≤ r → r < R₁ → WeakOn K ε g lam (Set.Ico K.Rstar R₁) →
      IsSourceSolution ε g lam (fun R => insertionJet ε g lam R r) r R₁ ∧
      IsSourceSolution ε g lam (massJet ε g lam) r R₁ ∧
      ∀ R ∈ Set.Ico r R₁,
        (∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) →
          (Summable fun p : Site × Site => flowKernel ε r (p.1 - p.2) * pairMeanDeriv ε g lam R p.1 p.2 l h q) ∧
          DifferentiableAt ℝ (fun lam' => logZJet ε g lam' R l h q) lam) ∧
        0 < response ε g lam R r ∧
        (Summable fun x : Site => insertionJet ε g lam R r 2 0 ![Pi.single 0 1, Pi.single x 1]) ∧ jetResponse ε g lam R (responseJet ε g lam R r) = 1 ∧
        (Summable fun x : Site => massJet ε g lam R 2 0 ![Pi.single 0 1, Pi.single x 1]) ∧
        HasDerivAt (fun lam' => Real.log (cutChi ε g lam' R)) (-jetResponse ε g lam R (massJet ε g lam R)) lam

/-- **The derivative in the mass at the first length** (lines 5381 and 5404: "`[T_{R_*}]_{j,R_*} ≤ C` for `j ≤ 4`", and the identification of `-∂_λ log Z_R` with `½ ∑ₓ E[φ(x)²]` up to a constant). The bound is uniform in `ε`, `g` and `λ`; it may
depend on `R_*`, which is an absolute length. It follows from the bounds of Section 9 for the cumulants with `φ(x)²`. The bound covers `g = ∞`, the identification only `g < ∞`: for
`g = ∞` the formula with `(2b)⁻¹` and the bound of `f_R - T_R` (lines 5404–5418) belong to the proof of e.therm.both. -/
def MassJetAtStart.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ForStaticConstants Cw fun K => ∃ C : ℝ, ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → IsWeak K ε g lam K.Rstar →
      (∀ j ∈ Set.Icc 1 4, jetNorm ε K.Rstar (massJet ε g lam K.Rstar) j ≤ ENNReal.ofReal C) ∧
      (g < ⊤ → ∀ R : ℝ, K.Rstar ≤ R → WeakOn K ε g lam (Set.Icc K.Rstar R) →
        ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) →
          (Summable fun x : Site => pairMeanDeriv ε g lam R x x l h q) ∧
          massJet ε g lam R l h q = (1 / 2) * ∑' x : Site, pairMeanDeriv ε g lam R x x l h q)

/-- **Proposition 14.2, The response at arbitrary sources** (`p.therm.energy`, line 5171), e.therm.energy. Paper: "Let `0 < g ≤ ∞` and let the law be weak on `[R_*,R₁)`. For `R_* ≤ r ≤ R < R₁`, `[F_{r,R}]_{j,R} ≤ C` (`1 ≤ j ≤ 4`) and
`[F_{r,R}]_{3,R} + [F_{r,R}]_{4,R} ≤ C g_R`."

Form. The norms are in `[0,∞]`. That `F_{r,R}` is what the paper means (convergence, `θ_{r,R} > 0`) is `SourceFunctionals.Stmt`. The constant `C` is chosen before `g_w`: Lemma 14.3 needs `C g_w` small. -/
def ResponseAtSources.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r R R₁ : ℝ, K.Rstar ≤ r → r ≤ R → R < R₁ →
      WeakOn K ε g lam (Set.Ico K.Rstar R₁) →
        (∀ j ∈ Set.Icc 1 4, jetNorm ε R (responseJet ε g lam R r) j ≤ ENNReal.ofReal C) ∧
        jetNorm ε R (responseJet ε g lam R r) 3 + jetNorm ε R (responseJet ε g lam R r) 4 ≤ ENNReal.ofReal (C * runningCoupling ε g lam R)

/-- **Lemma 14.3, Loss of memory** (`l.therm.forget`, line 5198), e.therm.forget. Paper: "Let the law be weak on `[R_*,R₁)` and let `R_* ≤ r < R₁`. Let `T_R`, `r ≤ R < R₁`, be an even and translation invariant solution of (e.therm.linear)
which is local and whose derivatives of every order have finite norms, bounded for `R` in compact intervals, and let `[T_r]_{j,r} ≤ 1` for `1 ≤ j ≤ 4`. There are absolute `c > 0` and `C` such that
`[T_R/θ_{r,R} - ϑ_R F_{r,R}]_{j,R} ≤ C (r/R)^c` (`1 ≤ j ≤ 4`), `ϑ_R := θ_R[T_R]/θ_{r,R}`, and `|ϑ_R| ≤ C` for `r ≤ R < R₁`. If `[T_r]_{3,r} + [T_r]_{4,r} ≤ g_r`, then `|ϑ_R - ϑ_r| ≤ C sup_{r ≤ r' ≤ R} g_{r'}`."

Form. The supremum of the couplings is replaced by an arbitrary upper bound `G`, which is the same statement. The series that defines `θ_R[T_R]` is asserted to converge absolutely. -/
def LossOfMemory.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ),
    ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ r R₁ : ℝ, K.Rstar ≤ r → r < R₁ → WeakOn K ε g lam (Set.Ico K.Rstar R₁) →
      ∀ T : ℝ → SourceJet, IsSourceSolution ε g lam T r R₁ → (∀ j ∈ Set.Icc 1 4, jetNorm ε r (T r) j ≤ 1) →
        ∀ ϑ : ℝ → ℝ, (∀ R, ϑ R = jetResponse ε g lam R (T R) / response ε g lam R r) →
          (∀ R ∈ Set.Ico r R₁,
            (Summable fun x : Site => T R 2 0 ![Pi.single 0 1, Pi.single x 1]) ∧
            (∀ j ∈ Set.Icc 1 4, jetNorm ε R (fun l h q => T R l h q / response ε g lam R r - ϑ R * responseJet ε g lam R r l h q) j ≤ ENNReal.ofReal (C * (r / R) ^ c)) ∧
            |ϑ R| ≤ C) ∧
          (jetNorm ε r (T r) 3 + jetNorm ε r (T r) 4 ≤ ENNReal.ofReal (runningCoupling ε g lam r) →
            ∀ R ∈ Set.Ico r R₁, ∀ G : ℝ, (∀ r' ∈ Set.Icc r R, runningCoupling ε g lam r' ≤ G) → |ϑ R - ϑ r| ≤ C * G)

/-! ### Checks -/

/-- The first derivative of `E_{R,h}[φ(y)φ(z)]` in the direction `q` is the covariance of `φ(y)φ(z)` and `⟨q,φ⟩`. -/
theorem pairMeanDeriv_eq_jointCumulant (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (y z : Site) (h q : Field) :
    pairMeanDeriv ε g lam R y z 1 h ![q] = jointCumulant (cutLaw ε g lam R h) ![fun φ => φ y * φ z, fun φ => fieldPairing q φ] := by
  rw [pairMeanDeriv]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `θ_R[·]` is homogeneous; with `θ_R[E_{R,h}[𝓑_r]] = θ_{r,R}` this is `θ_R[F_{r,R}] = 1`. -/
theorem jetResponse_responseJet (ε : ℝ) (g : ℝ≥0∞) (lam R r : ℝ) :
    jetResponse ε g lam R (responseJet ε g lam R r) = jetResponse ε g lam R (insertionJet ε g lam R r) / response ε g lam R r := by
  simp only [jetResponse, responseJet, div_eq_mul_inv, tsum_mul_right, mul_assoc]

end Phi44Eps
