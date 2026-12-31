module

public import Phi44Eps.Defs.S15.CriticalLimit
public import Phi44Eps.Defs.S16.Response

/-!
# Section 18: the order of the constants, and the critical cost (paper, lines 7563–7565, 7823–7832)

"The numbers `Λ, ḡ, s₀, C_⋆` were fixed in Section 17, so the constants `C, c` may depend on them" (line 7565).

* Statements on tori (18.1, e.exist.slow) use `ForJunctionSettingsWith` of `S17/Definitions`: a constant `C` that is chosen after `k` and `Λ`, and before `R_*`, `ε_*` and the model. So `C` does not depend on `s₀`.
* `criticalCost ε g s₀ R = N_R^c ∈ [0,∞]` (line 7823), the iterated limsup of `N_R` over tori; it is read for the length `s₀` of the observation.
* `ForCriticalSettings P`: a statement on critical costs. No torus occurs in it, so the constants `K` of good tori and `k`, `Λ` are inside the proof. What remains is the number `ḡ₀` (the `ḡ` of one admissible `Λ`), the length `R_*`, then
  `ε_*`, and the lengths `s₀ ≥ R_*` with `g_R ≤ ḡ₀` for all `R ≥ s₀` (`IsStartLength`). A constant `C : ℝ → ℝ` is read at `s₀`: it is absolute once `s₀` is fixed, and it does not depend on `ε` and `g`.
  Finitely many such statements hold together for one choice (`ForCriticalSettings.and`), and the choice exists for all couplings at once (`ForCriticalSettings.exists` in `S18A/Assembly`, from `ObsStartLength.Stmt`).
-/

@[expose] public noncomputable section

open Filter
open scoped ENNReal Topology

namespace Phi44Eps

/-! ### Critical costs -/

/-- **The critical cost** `N_R^c = limsup_{λ↓λ_c} limsup_{n→∞} N_R ∈ [0,∞]`, `R ≥ 4s₀` (line 7823), "where `N_R` belongs to `𝕋_n` with the mass `λ`". -/
def criticalCost (ε : ℝ) (g : ℝ≥0∞) (s₀ R : ℝ) : ℝ≥0∞ :=
  limsup (fun lam : ℝ => limsup (fun n : ℕ+ => (ObsModel.mk ε g lam n s₀).cost R) atTop) (𝓝[>] criticalMass ε g)

/-- The length `s₀` of the observation is admissible for the critical field with the coupling `g`: `s₀ ≥ R_*`, and `g_R ≤ ḡ` for all `R ≥ s₀` (line 5975). These are the conditions of `ObsSetting` that do not mention a torus. -/
structure IsStartLength (Rstar gbar ε : ℝ) (g : ℝ≥0∞) (s₀ : ℝ) : Prop where
  Rstar_le : Rstar ≤ s₀
  coupling_le : ∀ R, s₀ ≤ R → runningCoupling ε g (criticalMass ε g) R ≤ gbar

/-- **The order of the constants for statements on critical costs**: a number `ḡ₀`; a threshold for `R_*` and the constants `C`, as a function of `s₀`; `R_*`; `ε_*`; then `ε`. The statement `P C ε S` reads the admissible lengths `s₀`
for the coupling `g` as `S g s₀`; it chooses the place of its quantifiers over `g` and `s₀`. -/
def ForCriticalSettings (P : (C : ℝ → ℝ) → (ε : ℝ) → (S : ℝ≥0∞ → ℝ → Prop) → Prop) : Prop :=
  ∃ gbar₀ : ℝ, 0 < gbar₀ ∧ ∃ (r₀ : ℝ) (C : ℝ → ℝ), 0 < r₀ ∧ (∀ s, 0 < C s) ∧ ∀ Rstar : ℝ, r₀ ≤ Rstar → ∃ εstar : ℝ, 0 < εstar ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ εstar → P C ε (IsStartLength Rstar gbar₀ ε)

/-! ### Rules for the use -/

/-- A statement on critical costs is monotone if it stays true for larger constants `C > 0` and for fewer admissible lengths. -/
def IsMonotoneInConstants (P : (ℝ → ℝ) → ℝ → (ℝ≥0∞ → ℝ → Prop) → Prop) : Prop :=
  ∀ C C' ε S S', (∀ s, 0 < C s ∧ C s ≤ C' s) → (∀ g s, S' g s → S g s) → P C ε S → P C' ε S'

theorem IsMonotoneInConstants.and {P Q : (ℝ → ℝ) → ℝ → (ℝ≥0∞ → ℝ → Prop) → Prop} (mP : IsMonotoneInConstants P) (mQ : IsMonotoneInConstants Q) :
    IsMonotoneInConstants fun C ε S => P C ε S ∧ Q C ε S :=
  fun C C' ε S S' hC hS h => ⟨mP C C' ε S S' hC hS h.1, mQ C C' ε S S' hC hS h.2⟩

/-- Two monotone statements hold with the same constants. -/
theorem ForCriticalSettings.and {P Q : (ℝ → ℝ) → ℝ → (ℝ≥0∞ → ℝ → Prop) → Prop} (hP : ForCriticalSettings P) (hQ : ForCriticalSettings Q)
    (mP : IsMonotoneInConstants P) (mQ : IsMonotoneInConstants Q) : ForCriticalSettings fun C ε S => P C ε S ∧ Q C ε S := by
  obtain ⟨g₁, hg₁, r₁, C₁, hr₁, hC₁, h₁⟩ := hP
  obtain ⟨g₂, hg₂, r₂, C₂, -, hC₂, h₂⟩ := hQ
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, max r₁ r₂, fun s => max (C₁ s) (C₂ s), lt_max_of_lt_left hr₁, fun s => lt_max_of_lt_left (hC₁ s), fun Rs hR => ?_⟩
  obtain ⟨ε₁, hε₁, H₁⟩ := h₁ Rs ((le_max_left _ _).trans hR)
  obtain ⟨ε₂, hε₂, H₂⟩ := h₂ Rs ((le_max_right _ _).trans hR)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 h1 => ⟨?_, ?_⟩⟩
  · exact mP _ _ _ _ _ (fun s => ⟨hC₁ s, le_max_left _ _⟩) (fun g s h => ⟨h.Rstar_le, fun R hR => (h.coupling_le R hR).trans (min_le_left _ _)⟩) (H₁ ε h0 (h1.trans (min_le_left _ _)))
  · exact mQ _ _ _ _ _ (fun s => ⟨hC₂ s, le_max_right _ _⟩) (fun g s h => ⟨h.Rstar_le, fun R hR => (h.coupling_le R hR).trans (min_le_right _ _)⟩) (H₂ ε h0 (h1.trans (min_le_right _ _)))

end Phi44Eps
