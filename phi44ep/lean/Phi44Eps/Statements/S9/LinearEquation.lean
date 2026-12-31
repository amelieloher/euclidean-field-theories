module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Statements.S9.Forms

/-!
# The linear equation: Theorem 9.10

Paper `paper/phi44eps.tex`, lines 3115–3154.

* `LinearEquationBounds`: the two bounds e.src.gap and e.src.all, for the numbers `‖T_{ℓ,R}‖`, `‖T_{ℓ,R}‖₀`, `s_{ℓ,R}` in `[0,∞]`. The remark on weights at line 3154 follows from the bounds; it is proved here
  (`LinearEquationBounds.weighted`), so the theorem has no weights.
* Situation (a): `IsTwoLawSituation`, the forms `twoLawForm`, the error `twoLawError`.
* Situation (b): `IsOneLawSituation`, and `IsLossSolution`, the equation e.src.linear with the conditions on `ϰ`, `T_R`, `S_R`.
* `LinearEquation.partTwoLaws.Stmt` and `LinearEquation.partLoss.Stmt`: Theorem 9.10. The paper has the same `c` and `C` in both situations. Two pairs of constants give one: the bounds remain true for a smaller `c > 0`
  and a larger `C`.

The interval is `[R₀,R₁)` with `R₁ ∈ (0,∞]`; its lengths are real.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### The two bounds -/

/-- The bounds e.src.gap and e.src.all (line 3145) on `[R₀,R₁)`. `a ℓ R` stands for `‖T_{ℓ,R}‖`, `z ℓ R` for `‖T_{ℓ,R}‖₀`, `s ℓ R` for `s_{ℓ,R}` and `gbar` for `ḡ`:
`a_ℓ(R) ≤ C (R₀/R)^c a_ℓ(R₀) + C sup_{R₀ ≤ r ≤ R} (r/R)^c (∑_{j=2}^ℓ ḡ_r^{⌊j/2⌋} a_{ℓ+1-j}(r) + s_ℓ(r))` for `ℓ₀ < ℓ ≤ ℓ₁`, and
`∑_{j ≤ ℓ₁} a_j(R) ≤ C (R₀/R)^c ∑_{j ≤ ℓ₁} a_j(R₀) + C sup_{R₀ ≤ r ≤ R} (r/R)^c (∑_{j ≤ ℓ₀} z_j(r) + ∑_{j ≤ ℓ₁} s_j(r))`. All orders are at least one. -/
structure LinearEquationBounds (l₀ l₁ : ℕ) (c C R₀ : ℝ) (R₁ : ℝ≥0∞) (gbar : ℝ → ℝ) (a z s : ℕ → ℝ → ℝ≥0∞) : Prop where
  gap : ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → ∀ l, l₀ < l → l ≤ l₁ →
    a l R ≤ ENNReal.ofReal (C * (R₀ / R) ^ c) * a l R₀ + ENNReal.ofReal C * ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) *
      (∑ j ∈ Finset.Icc 2 l, ENNReal.ofReal (gbar r ^ (j / 2)) * a (l + 1 - j) r + s l r)
  all : ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ →
    ∑ j ∈ Finset.Icc 1 l₁, a j R ≤ ENNReal.ofReal (C * (R₀ / R) ^ c) * ∑ j ∈ Finset.Icc 1 l₁, a j R₀ + ENNReal.ofReal C * ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) *
      (∑ j ∈ Finset.Icc 1 l₀, z j r + ∑ j ∈ Finset.Icc 1 l₁, s j r)

/-! ### Situation (a) -/

/-- Situation (a), two laws (line 3117): `N₁, N₂ ≥ 1`, the `i`-th law is weak on `[R_*, N_i R₁)`, and `N_i R₀ ≥ R_*`. Both laws have the same `ε`, hence the same units. -/
structure IsTwoLawSituation (K : StaticConstants) (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (R₀ : ℝ) (R₁ : ℝ≥0∞) : Prop where
  param : ∀ i, IsFerroParam (g i) (-lam i)
  one_le : ∀ i, 1 ≤ N i
  start : ∀ i, K.Rstar ≤ N i * R₀
  weak : ∀ i, WeakOn K ε (g i) (lam i) {r | K.Rstar ≤ r ∧ ENNReal.ofReal r < ENNReal.ofReal (N i) * R₁}

/-- `T_{ℓ,R} = d^ℓW^{(1)}_{N₁R} - d^ℓW^{(2)}_{N₂R}` (line 3119), where the `i`-th law is composed with the orthogonal transformation `O_i` of `ℝ³`: `W(h ∘ O)`, with the derivatives `d^ℓW(h ∘ O)[q₁ ∘ O,…,q_ℓ ∘ O]`. -/
def twoLawForm (ε : ℝ) (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (l : ℕ) (R : ℝ) : SourceForm l :=
  fun h q => runningWDeriv ε (g 0) (lam 0) (N 0 * R) (h ∘ O 0) (fun i => q i ∘ O 0) - runningWDeriv ε (g 1) (lam 1) (N 1 * R) (h ∘ O 1) fun i => q i ∘ O 1

/-- `s_{ℓ,R} = (N₁⁻² + N₂⁻²) R⁻²` (line 3119). -/
def twoLawError (N : Fin 2 → ℝ) (R : ℝ) : ℝ≥0∞ := ENNReal.ofReal (((N 0 ^ 2)⁻¹ + (N 1 ^ 2)⁻¹) * (R ^ 2)⁻¹)

/-! ### Situation (b) -/

/-- Situation (b), one law (line 3123): the law is weak on `[R_*,R₁)`, and `R₀ ≥ R_*`. -/
structure IsOneLawSituation (K : StaticConstants) (ε : ℝ) (g : ℝ≥0∞) (lam R₀ : ℝ) (R₁ : ℝ≥0∞) : Prop where
  param : IsFerroParam g (-lam)
  start : K.Rstar ≤ R₀
  weak : WeakOn K ε g lam {r | K.Rstar ≤ r ∧ ENNReal.ofReal r < R₁}

/-- The conditions on `ϰ`, `T_R` and `S_R` in situation (b) (lines 3123–3139). `ϰ` is continuous on `[R₀,R₁)` with `|ϰ(R) - α| ≤ 1/50`; `T_R` and `S_R` are functions of the source, given by their derivatives, which have finite norms of every
order, bounded for `R` in compact intervals, and are local; and the derivatives of every order `ℓ ≥ 1` of both sides of
`R ∂_R T_R = (α d_R/2) tr(K_R ∂²T_R) + α d_R ⟨∂log Z_R, K_R ∂T_R⟩ - ϰ(R) T_R + S_R` (e.src.linear) are equal.

Form. `Q_R = α d_R K_R` is `flowKernel ε R`. At the initial length `R₀` the derivatives of `T_R` have to be continuous only, and the equation is assumed for `R > R₀`. -/
structure IsLossSolution (ε : ℝ) (g : ℝ≥0∞) (lam R₀ : ℝ) (R₁ : ℝ≥0∞) (ϰ : ℝ → ℝ) (T S : ℝ → SourceJet) : Prop where
  continuous_loss : ContinuousOn ϰ {R | R₀ ≤ R ∧ ENNReal.ofReal R < R₁}
  loss : ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → |ϰ R - alphaExp ε| ≤ 1 / 50
  jet : ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → IsSourceJet (T R) ∧ IsSourceJet (S R)
  isLocal : ∀ R : ℝ, R₀ ≤ R → ENNReal.ofReal R < R₁ → IsLocalJet (T R) ∧ IsLocalJet (S R)
  bounded : ∀ l, 1 ≤ l → ∀ R' : ℝ, ENNReal.ofReal R' < R₁ → ∃ M : ℝ, ∀ R ∈ Set.Icc R₀ R', jetNorm ε R (T R) l ≤ ENNReal.ofReal M ∧ jetNorm ε R (S R) l ≤ ENNReal.ofReal M
  continuous : ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) →
    ContinuousOn (fun R => T R l h q) {R | R₀ ≤ R ∧ ENNReal.ofReal R < R₁}
  equation : ∀ l, 1 ≤ l → ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → ∀ R : ℝ, R₀ < R → ENNReal.ofReal R < R₁ →
    HasDerivAt (fun r => T r l h q)
      (R⁻¹ * (jetTrace (flowKernel ε R) (T R) l h q / 2 + jetDrift (flowKernel ε R) (logZJet ε g lam R) (T R) l h q - ϰ R * T R l h q + S R l h q)) R

/-! ### Theorem 9.10 -/

/-- **Theorem 9.10, The linear equation** (`t.src.linear`, line 3141), situation (a). Paper: "There are absolute constants `c > 0` and `C` such that in both situations, for `R₀ ≤ R < R₁` and `ℓ₀ < ℓ ≤ ℓ₁`," e.src.gap and e.src.all. In
situation (a) (line 3117) `ℓ₀ = 4`, `ℓ₁ = 8`, `T_{ℓ,R} = d^ℓW^{(1)}_{N₁R} - d^ℓW^{(2)}_{N₂R}`, `s_{ℓ,R} = (N₁⁻²+N₂⁻²)R⁻²`, "and `ḡ_R` is the larger of the two couplings at the lengths `N_iR`. One of the two laws may be composed with an
orthogonal transformation of `ℝ³`."

Form. Each law may be composed with an orthogonal transformation; this is symmetric in the two laws, and with one identity map it is the paper's statement. `N₁, N₂ ≥ 1` are real. -/
def LinearEquation.partTwoLaws.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (N : Fin 2 → ℝ) (g : Fin 2 → ℝ≥0∞) (lam : Fin 2 → ℝ) (O : Fin 2 → Space ≃ₗᵢ[ℝ] Space) (R₀ : ℝ) (R₁ : ℝ≥0∞), IsTwoLawSituation K ε N g lam R₀ R₁ →
      LinearEquationBounds 4 8 c C R₀ R₁ (fun R => max (runningCoupling ε (g 0) (lam 0) (N 0 * R)) (runningCoupling ε (g 1) (lam 1) (N 1 * R)))
        (fun l R => formNorm (twoLawForm ε N g lam O l R)) (fun l R => formNormZero (twoLawForm ε N g lam O l R)) fun _ R => twoLawError N R

/-- **Theorem 9.10, The linear equation** (`t.src.linear`, line 3141), situation (b); see `LinearEquation.partTwoLaws.Stmt` for the text. In situation (b) (line 3123) the function `T_R` solves e.src.linear with the loss `ϰ` and the forcing
term `S_R`, `ℓ₀ = 2`, `ℓ₁ = 4`, `ḡ_R = g_R` and `s_{ℓ,R} = [S_R]_{ℓ,R}`. -/
def LinearEquation.partLoss.Stmt : Prop :=
  ∀ᶠ Cw : ℝ in atTop, ∃ c > (0 : ℝ), ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar →
    ∀ (g : ℝ≥0∞) (lam R₀ : ℝ) (R₁ : ℝ≥0∞), IsOneLawSituation K ε g lam R₀ R₁ → ∀ (ϰ : ℝ → ℝ) (T S : ℝ → SourceJet), IsLossSolution ε g lam R₀ R₁ ϰ T S →
      LinearEquationBounds 2 4 c C R₀ R₁ (runningCoupling ε g lam) (fun l R => jetNorm ε R (T R) l) (fun l R => formNormZero (jetForm ε R (T R) l))
        fun l R => jetNorm ε R (S R) l

/-! ### Weights, changes of the constants -/

/-- "Both bounds hold with weights as well. Let `w > 0` satisfy `w(R) ≤ (R/r)^{c/2} w(r)` for all `r ≤ R`. Then all terms at each length `r` may be multiplied by `w(r)`, if `c` is replaced by `c/2`" (line 3154). -/
theorem LinearEquationBounds.weighted {l₀ l₁ : ℕ} {c C R₀ : ℝ} {R₁ : ℝ≥0∞} {gbar : ℝ → ℝ} {a z s : ℕ → ℝ → ℝ≥0∞} (H : LinearEquationBounds l₀ l₁ c C R₀ R₁ gbar a z s)
    (hR₀ : 0 < R₀) (hC : 0 ≤ C) {w : ℝ → ℝ} (hw : ∀ r R : ℝ, R₀ ≤ r → r ≤ R → ENNReal.ofReal R < R₁ → w R ≤ (R / r) ^ (c / 2) * w r) :
    LinearEquationBounds l₀ l₁ (c / 2) C R₀ R₁ gbar (fun l r => ENNReal.ofReal (w r) * a l r) (fun l r => ENNReal.ofReal (w r) * z l r)
      fun l r => ENNReal.ofReal (w r) * s l r := by
  have key : ∀ r R : ℝ, R₀ ≤ r → r ≤ R → ENNReal.ofReal R < R₁ →
      ENNReal.ofReal (w R) * ENNReal.ofReal ((r / R) ^ c) ≤ ENNReal.ofReal ((r / R) ^ (c / 2)) * ENNReal.ofReal (w r) := by
    intro r R h1 h2 h3
    have hr : 0 < r := hR₀.trans_le h1
    have hR : 0 < R := hr.trans_le h2
    have h4 : 0 ≤ (r / R) ^ (c / 2) := Real.rpow_nonneg (div_pos hr hR).le _
    have h5 : (r / R) ^ c = (r / R) ^ (c / 2) * (r / R) ^ (c / 2) := by rw [← Real.rpow_add (div_pos hr hR), add_halves]
    have h6 : (R / r) ^ (c / 2) * (r / R) ^ (c / 2) = 1 := by
      rw [← Real.mul_rpow (div_pos hR hr).le (div_pos hr hR).le, div_mul_div_comm, mul_comm r R, div_self (mul_pos hR hr).ne', Real.one_rpow]
    rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg (div_pos hr hR).le _), ← ENNReal.ofReal_mul h4]
    refine ENNReal.ofReal_le_ofReal ?_
    calc w R * (r / R) ^ c ≤ (R / r) ^ (c / 2) * w r * (r / R) ^ c := mul_le_mul_of_nonneg_right (hw r R h1 h2 h3) (Real.rpow_nonneg (div_pos hr hR).le _)
      _ = (R / r) ^ (c / 2) * (r / R) ^ (c / 2) * ((r / R) ^ (c / 2) * w r) := by rw [h5]; ring
      _ = _ := by rw [h6, one_mul]
  have step : ∀ (R : ℝ) (A A₀ : ℝ≥0∞) (B : ℝ → ℝ≥0∞), R₀ ≤ R → ENNReal.ofReal R < R₁ →
      A ≤ ENNReal.ofReal (C * (R₀ / R) ^ c) * A₀ + ENNReal.ofReal C * ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ c) * B r →
      ENNReal.ofReal (w R) * A ≤ ENNReal.ofReal (C * (R₀ / R) ^ (c / 2)) * (ENNReal.ofReal (w R₀) * A₀) +
        ENNReal.ofReal C * ⨆ r ∈ Set.Icc R₀ R, ENNReal.ofReal ((r / R) ^ (c / 2)) * (ENNReal.ofReal (w r) * B r) := by
    intro R A A₀ B h1 h2 h3
    refine (mul_le_mul_right h3 _).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC]
      calc _ = ENNReal.ofReal C * (ENNReal.ofReal (w R) * ENNReal.ofReal ((R₀ / R) ^ c)) * A₀ := by ring
        _ ≤ ENNReal.ofReal C * (ENNReal.ofReal ((R₀ / R) ^ (c / 2)) * ENNReal.ofReal (w R₀)) * A₀ :=
          mul_le_mul_left (mul_le_mul_right (key R₀ R le_rfl h1 h2) _) _
        _ = _ := by ring
    · rw [mul_left_comm]
      gcongr
      simp only [ENNReal.mul_iSup]
      refine iSup₂_mono fun r hr => ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_left (key r R hr.1 hr.2 h2) _
  refine ⟨fun R h1 h2 l h3 h4 => ?_, fun R h1 h2 => ?_⟩
  · refine (step R _ _ _ h1 h2 (H.gap R h1 h2 l h3 h4)).trans (le_of_eq ?_)
    simp only [mul_add, Finset.mul_sum, mul_left_comm]
  · have := step R _ _ _ h1 h2 (H.all R h1 h2)
    simpa only [mul_add, Finset.mul_sum] using this

end Phi44Eps
