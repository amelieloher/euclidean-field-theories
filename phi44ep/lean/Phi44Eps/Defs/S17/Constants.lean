module

public import Phi44Eps.Defs.S7.Constants
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The constants of Section 17: `k`, `Λ`, `C_⋆`, `δ`, `ḡ`, `s₀`

Paper `paper/phi44eps.tex`, lines 6823–6852 (the table), 5975–5985, 7535, 7563–7565. The table, in its order:

| number | value | Lean |
|---|---|---|
| `c`, `C` | absolute | bound BEFORE `ForJunctionConstants`; also the number `c` of Corollary 17.10 |
| `k` | absolute, `c₄ k ≥ k₀ + 6` | `J.k` |
| `Λ` | absolute, `Λ ≥ C(k)`, `Λ^{10k} ≤ e^{Λ/2}` | `J.Λ` |
| `C_⋆` | `e^{Λ/2}` | `J.Cstar` |
| `δ` | `Λ^{-k}` | `J.slope` |
| `ḡ` | `Λ^{-k²}` | `J.gbar` |
| `s₀` | `R_* e^{C/ḡ}` | `J.s₀` |
| `ε` | `ε ≤ c ḡ` | `∃ εstar > 0, ∀ ε < εstar`, or a condition on `ε` and `J.gbar`, after `J` |

* The slope `δ = Λ^{-k}` is not the width `δ` of the weak region, which is `StaticConstants.δ`. It is called `slope`.
* Every condition of the paper on `k`, `Λ`, `s₀` says that the number is large, depending on those before it (e.junc.cond, line 6846; for `s₀` see below). So a statement is
  written for all numbers that satisfy such conditions: `ForJunctionConstants P` is "for all large `k`, then for all large `Λ` depending on `k`, then for all large `s₀`
  depending on `k`, `Λ`". Finitely many statements hold together for one choice (`ForJunctionConstants.and`). This is the form of `ForStaticConstants` (Section 7).
* The paper takes `s₀ = R_* e^{C/ḡ}` with an absolute `C`, so that `g_R ≤ ḡ` for `R ≥ s₀` (line 5975). A larger `s₀` has the same property, and the paper uses nothing else of
  this formula. "All large `s₀`" contains the paper's number.
* **Exponents.** "Every prefactor in a factor `Λ^C`" (line 6850), and "the exponents do not depend on `k`" (line 6844): an exponent `C₀` is bound BEFORE
  `ForJunctionConstants`, so that it depends neither on `k` nor on `Λ` nor on `s₀`. Then `k` can be chosen after it, with `c₄ k ≥ k₀ + 6`
  (`forJunctionConstants_conditions`).

**The statements.** `ForJunctionConstants` contains no model. The statements of Section 17 use `ForJunctionSettings K` of `S17/Definitions`: the same order of `k` and `Λ`, then `R_*`, `ε_*` and a model
with `ObsSetting`, where `s₀` is the length of the model. Their form is

  `∀ K : GoodTorusConstants, ∀ᶠ c₁ in 𝓝[>] 0, ∃ C, ForJunctionSettings K fun J M Rmax => …, … ≤ J.Λ ^ C * …`,

and constants of Sections 18 to 20, which may depend on `k` and `Λ` (line 7565), are chosen by `ForJunctionSettingsWith K fun C J M Rmax => …`.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Phi44Eps

/-- The number `c₃ = 1/400` (line 6845). -/
def junctionC₃ : ℝ := 1 / 400

/-- The number `c₄ = c₃²/4` (line 6845). -/
def junctionC₄ : ℝ := junctionC₃ ^ 2 / 4

/-- The numbers of the table of Section 17 that are chosen: `k`, `Λ` and `s₀` (line 6823). The others are functions of these. -/
@[ext]
structure JunctionConstants where
  /-- The upper junction leads from the length `ℓ` to the length `Λ^k ℓ`. -/
  k : ℝ
  /-- All losses are powers of `Λ`. -/
  Λ : ℝ
  /-- The first length: `g_R ≤ ḡ` for `R ≥ s₀`. -/
  s₀ : ℝ

namespace JunctionConstants

variable (J : JunctionConstants)

/-- `C_⋆ = e^{Λ/2}`, the constant of Theorem 17.9. -/
def Cstar : ℝ := Real.exp (J.Λ / 2)

/-- The paper's `δ = Λ^{-k}` of Section 17: the slope of `log ā_T` that is allowed at a good rate. It is not the width `δ` of the weak region. -/
def slope : ℝ := J.Λ ^ (-J.k)

/-- `ḡ = Λ^{-k²}`, the largest coupling. -/
def gbar : ℝ := J.Λ ^ (-(J.k ^ 2))

end JunctionConstants

/-- `P` holds for all sufficiently large `k`, then for all sufficiently large `Λ` depending on `k`, then for all sufficiently large `s₀` depending on `k` and `Λ`
(lines 6825, 6846). -/
def ForJunctionConstants (P : JunctionConstants → Prop) : Prop :=
  ∀ᶠ k in atTop, ∀ᶠ Λ in atTop, ∀ᶠ s₀ in atTop, P ⟨k, Λ, s₀⟩

/-! ### Rules for the use of `ForJunctionConstants` -/

theorem ForJunctionConstants.mono {P Q : JunctionConstants → Prop} (h : ForJunctionConstants P) (hPQ : ∀ J, P J → Q J) : ForJunctionConstants Q :=
  Eventually.mono h fun _ h1 => h1.mono fun _ h2 => h2.mono fun _ h3 => hPQ _ h3

/-- Two statements hold together for one choice of the constants. -/
theorem ForJunctionConstants.and {P Q : JunctionConstants → Prop} (hP : ForJunctionConstants P) (hQ : ForJunctionConstants Q) :
    ForJunctionConstants fun J => P J ∧ Q J := by
  filter_upwards [hP, hQ] with k h1 h2
  filter_upwards [h1, h2] with Λ h3 h4
  filter_upwards [h3, h4] with s₀ h5 h6
  exact ⟨h5, h6⟩

/-- There are constants for which the statement holds. -/
theorem ForJunctionConstants.exists {P : JunctionConstants → Prop} (h : ForJunctionConstants P) : ∃ J, P J := by
  obtain ⟨k, h1⟩ := Eventually.exists h
  obtain ⟨Λ, h2⟩ := h1.exists
  obtain ⟨s₀, h3⟩ := h2.exists
  exact ⟨_, h3⟩

/-- The conditions that the paper puts on the constants hold (e.junc.cond, line 6846): `c₄ k ≥ k₀ + 6` for a given exponent `k₀`, `Λ ≥ C(k)` for a given function `C`,
`Λ^{10k} ≤ e^{Λ/2} = C_⋆`, and `s₀ ≥ r(k, Λ)` for a given function `r`, for example `R_* e^{C/ḡ}`. -/
theorem forJunctionConstants_conditions (k₀ : ℝ) (C : ℝ → ℝ) (r : ℝ → ℝ → ℝ) :
    ForJunctionConstants fun J =>
      1 ≤ J.k ∧ k₀ + 6 ≤ junctionC₄ * J.k ∧ 1 ≤ J.Λ ∧ C J.k ≤ J.Λ ∧ J.Λ ^ (10 * J.k) ≤ J.Cstar ∧ r J.k J.Λ ≤ J.s₀ := by
  have h4 : 0 < junctionC₄ := by norm_num [junctionC₄, junctionC₃]
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((k₀ + 6) / junctionC₄)] with k h1 h2
  have h3 : ∀ᶠ Λ : ℝ in atTop, Λ ^ (10 * k) ≤ Real.exp (Λ / 2) := by
    filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop (10 * k) (one_half_pos (α := ℝ))).bound one_pos, eventually_ge_atTop 0] with Λ h h0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at h
    exact h.trans_eq (by ring_nf)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (C k), h3] with Λ h5 h6 h7
  filter_upwards [eventually_ge_atTop (r k Λ)] with s₀ h8
  exact ⟨h1, by rw [div_le_iff₀ h4] at h2; linarith, h5, h6, h7, h8⟩

/-- `ḡ` and the slope `δ` lie in `(0, η]`, for a given `η > 0`, if `Λ` is large. -/
theorem forJunctionConstants_small {η : ℝ} (hη : 0 < η) :
    ForJunctionConstants fun J => (0 < J.gbar ∧ J.gbar ≤ η) ∧ (0 < J.slope ∧ J.slope ≤ η) := by
  refine (forJunctionConstants_conditions 0 (fun _ => η⁻¹) fun _ _ => 0).mono fun J h => ?_
  obtain ⟨h1, -, h3, h4, -, -⟩ := h
  have h0 : 0 < J.Λ := by linarith
  have key : ∀ p : ℝ, 1 ≤ p → 0 < J.Λ ^ (-p) ∧ J.Λ ^ (-p) ≤ η := fun p hp => by
    refine ⟨Real.rpow_pos_of_pos h0 _, (Real.rpow_le_rpow_of_exponent_le h3 (neg_le_neg hp)).trans ?_⟩
    rw [Real.rpow_neg_one]
    exact inv_le_of_inv_le₀ hη h4
  exact ⟨key _ (by nlinarith), key _ h1⟩

end Phi44Eps
