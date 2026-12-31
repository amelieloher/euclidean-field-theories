module

public import Phi44Eps.Defs.S7.Constants
public import Phi44Eps.Defs.S7.Shapes

/-!
# The weak region: Definition 7.6

Paper `paper/phi44eps.tex`, lines 1993–2008, and the bounds e.flow.moments (line 2062).

The bounds on the positive measures `P_R` and `μ_{n,R}` are bounds of integrals in `[0,∞]` against the measures of the core, so they contain that the integral is finite. The norms of the remainders are those of
`Shapes.lean`. The numbers on the right are nonnegative for the laws of the paper (`g_R > 0` and `C_w ≥ 0`), so `ENNReal.ofReal` clips nothing. All conditions read the law `E_R` at a length `R > 0` with `χ_R < ∞`,
where all series converge (`ShapeSeries.Stmt`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps

/-- `∑_{i<j} |z_i - z_j|^k`, a function of configurations modulo translations. -/
def pairDistSum (k : ℕ) {m : ℕ} (z : Fin m → Space) : ℝ := ∑ i, ∑ j ∈ Ioi i, ‖z i - z j‖ ^ k

/-- The five bounds of the weak region at the length `R` with the constant `C_w` (e.flow.weak and e.flow.weakshape, lines 2000–2007). -/
structure WeakBounds (Cw ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  /-- `∫ |z|² dP_R ≤ C_w`. -/
  profile : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂runningProfile ε g lam R ≤ ENNReal.ofReal Cw
  /-- `∫ ∑_{i<j} |z_i - z_j|² dμ_{2,R} ≤ C_w g_R`. -/
  quartic : ∫⁻ z, ENNReal.ofReal (pairDistSum 2 z) ∂runningShape ε g lam R 2 ≤ ENNReal.ofReal (Cw * runningCoupling ε g lam R)
  /-- `∫ (1 + ∑_{i<j} |z_i - z_j|²) dμ_{3,R} ≤ C_w g_R²`. -/
  sextic : ∫⁻ z, ENNReal.ofReal (1 + pairDistSum 2 z) ∂runningShape ε g lam R 3 ≤ ENNReal.ofReal (Cw * runningCoupling ε g lam R ^ 2)
  /-- `‖E_{4,R}‖_Lip ≤ C_w g_R²`. -/
  quarticShape : lipNorm R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) ≤ ENNReal.ofReal (Cw * runningCoupling ε g lam R ^ 2)
  /-- `‖E_{6,R}‖_BL ≤ C_w g_R³`. -/
  sexticShape : blNorm R (sexticRemainder ε g lam R) ≤ ENNReal.ofReal (Cw * runningCoupling ε g lam R ^ 3)

/-- **Definition 7.6, The weak region** (`d.weak`, line 1996). Paper: "Let `0 < δ ≤ 1/10` and `g_w > 0`. A law `E_R` is in the *weak region*, or *weak at the length `R`*, if `χ_R < ∞`, `|y_R - 1| ≤ δ`, `g_R ≤ g_w` and"
(e.flow.weak), (e.flow.weakshape). "Here `C_w` is an absolute constant, which is fixed in the proof of Theorem 7.8. It does not depend on `δ` and `g_w`."

Form. `C_w`, `δ` and `g_w` are read from the constants `K` of the paper; `K.Rstar` is not read. The conditions `0 < δ ≤ 1/10`, `g_w > 0` are hypotheses of the statements (`ForStaticConstants` provides them). -/
structure IsWeak (K : StaticConstants) (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop where
  chi_lt_top : cutSusceptibility ε g lam R < ⊤
  mass : |runningMass ε g lam R - 1| ≤ K.δ
  coupling : runningCoupling ε g lam R ≤ K.gw
  bounds : WeakBounds K.Cw ε g lam R

/-- "The law is *weak on* an interval of lengths if it is weak at each of them" (line 2008). The interval may be `Set.Icc r R`, `Set.Ico r R`, `Set.Ici r`. -/
def WeakOn (K : StaticConstants) (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (I : Set ℝ) : Prop := ∀ R ∈ I, IsWeak K ε g lam R

/-- `χ_R < ∞` and `|y_R - 1| ≤ δ` for all `R` in the interval `I`: the hypothesis (e.flow.strip) of Theorem 7.8 (lines 2057–2058). -/
def InStrip (δ ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (I : Set ℝ) : Prop :=
  ∀ R ∈ I, cutSusceptibility ε g lam R < ⊤ ∧ |runningMass ε g lam R - 1| ≤ δ

/-- The bounds (e.flow.moments, lines 2063–2066) at the length `R` with the constants `C_k` and `C_{n,k}`: for all `k ≥ 0` and `n ≥ 2`, `∫ |z|^k dP_R ≤ C_k` and
`∫ (1 + ∑_{i<j} |z_i - z_j|^k) dμ_{n,R} ≤ C_{n,k} g_R^{n-1}`. -/
def MomentBounds (Ck : ℕ → ℝ) (Cnk : ℕ → ℕ → ℝ) (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) : Prop :=
  (∀ k : ℕ, ∫⁻ z, ENNReal.ofReal (‖z‖ ^ k) ∂runningProfile ε g lam R ≤ ENNReal.ofReal (Ck k)) ∧
  ∀ n k : ℕ, 2 ≤ n →
    ∫⁻ z, ENNReal.ofReal (1 + pairDistSum k z) ∂runningShape ε g lam R n ≤ ENNReal.ofReal (Cnk n k * runningCoupling ε g lam R ^ (n - 1))

/-! ### Checks -/

variable {K : StaticConstants} {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

theorem WeakOn.mono {I I' : Set ℝ} (h : WeakOn K ε g lam I) (hI : I' ⊆ I) : WeakOn K ε g lam I' := fun R hR => h R (hI hR)

theorem WeakOn.inStrip {I : Set ℝ} (h : WeakOn K ε g lam I) : InStrip K.δ ε g lam I := fun R hR => ⟨(h R hR).chi_lt_top, (h R hR).mass⟩

/-- The weak region does not depend on `R_*`. -/
theorem isWeak_congr {K' : StaticConstants} (h1 : K.Cw = K'.Cw) (h2 : K.δ = K'.δ) (h3 : K.gw = K'.gw) : IsWeak K ε g lam R ↔ IsWeak K' ε g lam R := by
  constructor
  · rintro ⟨a, b, c, d⟩; exact ⟨a, h2 ▸ b, h3 ▸ c, h1 ▸ d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, h2 ▸ b, h3 ▸ c, h1 ▸ d⟩

/-- The weak region increases with `C_w`, `δ` and `g_w`. -/
theorem IsWeak.mono {K' : StaticConstants} (h : IsWeak K ε g lam R) (h0 : 0 ≤ runningCoupling ε g lam R) (h1 : K.Cw ≤ K'.Cw) (h2 : K.δ ≤ K'.δ) (h3 : K.gw ≤ K'.gw) :
    IsWeak K' ε g lam R := by
  refine ⟨h.chi_lt_top, h.mass.trans h2, h.coupling.trans h3, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact h.bounds.profile.trans (ENNReal.ofReal_le_ofReal h1)
  · exact h.bounds.quartic.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 h0))
  · exact h.bounds.sextic.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 _)))
  · exact h.bounds.quarticShape.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 _)))
  · exact h.bounds.sexticShape.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (pow_nonneg h0 _)))

end Phi44Eps
