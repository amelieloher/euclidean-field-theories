module

public import Phi44Eps.Defs.S16.Response

/-!
# Lemma 16.2: natural size (paper, `l.obs.size`, lines 6091–6124)

The observations and the spins have their natural size under every base, a large `h` is forgotten at shorter lengths, and the laws of two bases with the same length are coupled.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps

/-- **Lemma 16.2(i), Natural size, moments** (`l.obs.size`, line 6095). Paper: "Let `(R,h)` be a base with `4s₀ ≤ R ≤ R_max` or `(R,h) = (∞,0)`, and let `s₀ ≤ s ≤ min(R,R_max)`. For `R = ∞` read
`s/R = 0`. (i) For all `x` and `m ≥ 0`, `E_{R,h}[ς_{s,x}(h_s)^m] ≤ C_m (1 + (s/R)^{(3-α)/2} ς_{R,x}(h))^m`."

Form: `m` is real, `C_m` depends on `m`, `K`, `c₁` only. The moments are asserted to be finite. For `R = ∞` the bracket is `1`, since `s / ⊤.toReal = 0` and the exponent is positive. -/
def ObsNaturalSize.partMoments.Stmt : Prop :=
  ForObsSettingsMoments fun _ C M _ Rmax =>
    ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsSizedBase Rmax R h → ∀ s : ℝ, M.s₀ ≤ s → .ofReal s ≤ R → s ≤ Rmax → ∀ (x : TorusSite M.N) (m : ℝ), 0 ≤ m →
      Integrable (fun k => M.size s x k ^ m) (M.obsLaw s R h) ∧
      ∫ k, M.size s x k ^ m ∂M.obsLaw s R h ≤ C m * (1 + (s / R.toReal) ^ ((3 - M.α) / 2) * M.size R.toReal x h) ^ m

/-- **Lemma 16.2(i), Natural size, Gaussian tail** (`l.obs.size`, line 6095). Paper: "The probability that `ς_{s,x}(h_s - E_{R,h}[h_s]) > 1 + t` is at most `C e^{-ct²}` for `t ≥ 0`." With `c = 1/C`. -/
def ObsNaturalSize.partTail.Stmt : Prop :=
  ForObsSettings fun _ C M _ Rmax =>
    ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsSizedBase Rmax R h → ∀ s : ℝ, M.s₀ ≤ s → .ofReal s ≤ R → s ≤ Rmax → ∀ (x : TorusSite M.N) (t : ℝ), 0 ≤ t →
      (M.obsLaw s R h).real {k | 1 + t < M.size s x (k - fieldMean (M.obsLaw s R h))} ≤ C * Real.exp (-(t ^ 2 / C))

/-- **Lemma 16.2(ii), Natural size, linear functions** (`l.obs.size`, line 6096). Paper: "For all `f : 𝕋_n → ℝ` and `1 ≤ m < ∞`, the norm in `L^m(R,h)` of `⟨f,φ⟩ - E_{R,h}[⟨f,φ⟩]` is at most
`C_m ⟨|f|, G_R|f|⟩^{1/2}`, and that of `X_f - E_{R,h}[X_f]` is at most `C_m ⟨|f|, Ξ_R|f|⟩^{1/2}`." -/
def ObsNaturalSize.partLinear.Stmt : Prop :=
  ForObsSettingsMoments fun _ C M _ Rmax =>
    ∀ (R : ℝ≥0∞) (h : M.Fld), M.IsSizedBase Rmax R h → ∀ (f : M.Fld) (m : ℝ), 1 ≤ m →
      eLpNorm (fun φ : M.Fld => f ⬝ᵥ φ - ∫ φ', f ⬝ᵥ φ' ∂M.spinLaw R h) (.ofReal m) (M.spinLaw R h) ≤ .ofReal (C m * √(absField f ⬝ᵥ (M.cov R *ᵥ absField f))) ∧
      eLpNorm (M.centred R h f) (.ofReal m) (M.etaLaw R h) ≤ .ofReal (C m * √(absField f ⬝ᵥ (M.xi R *ᵥ absField f)))

/-- **Remark after Lemma 16.2** (line 6101). Paper: "If `R ≤ R_max`, then by Lemma 16.1(iv) and (e.obs.heat) both bounds in (ii) are at most `C_m R^{α/2}|f|`, and at most `C_m R^{-(3-α)/2}` for
`f = K_R^{1/2} δ_x`." This is the form in which (ii) is used in Sections 16 and 17. -/
def ObsNaturalSize.partLinearBounds.Stmt : Prop :=
  ForObsSettingsMoments fun _ C M _ Rmax =>
    ∀ (R : ℝ) (h : M.Fld), 4 * M.s₀ ≤ R → R ≤ Rmax → ∀ m : ℝ, 1 ≤ m →
      (∀ f : M.Fld,
        eLpNorm (fun φ : M.Fld => f ⬝ᵥ φ - ∫ φ', f ⬝ᵥ φ' ∂M.spinLaw (.ofReal R) h) (.ofReal m) (M.spinLaw (.ofReal R) h) ≤ .ofReal (C m * R ^ (M.α / 2) * √(sqNorm f)) ∧
        eLpNorm (M.centred (.ofReal R) h f) (.ofReal m) (M.etaLaw (.ofReal R) h) ≤ .ofReal (C m * R ^ (M.α / 2) * √(sqNorm f))) ∧
      ∀ x : TorusSite M.N, let f : M.Fld := M.smooth R *ᵥ Pi.single x 1
        eLpNorm (fun φ : M.Fld => f ⬝ᵥ φ - ∫ φ', f ⬝ᵥ φ' ∂M.spinLaw (.ofReal R) h) (.ofReal m) (M.spinLaw (.ofReal R) h) ≤ .ofReal (C m * R ^ (-((3 - M.α) / 2))) ∧
        eLpNorm (M.centred (.ofReal R) h f) (.ofReal m) (M.etaLaw (.ofReal R) h) ≤ .ofReal (C m * R ^ (-((3 - M.α) / 2)))

/-- **Lemma 16.2(iii), Natural size, coupling** (`l.obs.size`, line 6097). Paper: "For every function `h'` there is a coupling of `E_{R,h}` and `E_{R,h'}` (with `h = h' = 0` if `R = ∞`) such that
pointwise `E[|φ-φ'|] ≤ G_R|h-h'|` and `E[|h_s-h'_s|] ≤ (1+D_{s,R}G_R)|h-h'|`. If `h ≤ h'`, then `φ ≤ φ'` and `h_s ≤ h'_s`."

Form: a coupling is a pair of chains (e.src.obs) with the bases `(R,h)` and `(R,h')` on one probability space, so that all observations are coupled at once, with the same noise as in the proof
(line 6123). The bounds hold for all lengths `0 < s ≤ R`; the paper needs `s₀ ≤ s`. No constants: the statement holds for all admissible data and all bases. The means are asserted to be finite. -/
def ObsNaturalSize.partCoupling.Stmt : Prop :=
  ∀ M : ObsModel, M.IsAdmissible → ∀ (R : ℝ≥0∞) (h h' : M.Fld), M.IsBase R h → M.IsBase R h' →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (φ φ' : Ω → M.Fld) (H H' : ℝ → Ω → M.Fld),
      IsTorusChain M.N M.ε M.g M.lam R h φ H P ∧ IsTorusChain M.N M.ε M.g M.lam R h' φ' H' P ∧
      (∀ x, Integrable (fun ω => |φ ω x - φ' ω x|) P ∧ ∫ ω, |φ ω x - φ' ω x| ∂P ≤ (M.cov R *ᵥ absField (h - h')) x) ∧
      (∀ s ∈ chainLengths R, ∀ x, Integrable (fun ω => |H s ω x - H' s ω x|) P ∧
        ∫ ω, |H s ω x - H' s ω x| ∂P ≤ ((1 + M.window s R * M.cov R) *ᵥ absField (h - h')) x) ∧
      (h ≤ h' → ∀ᵐ ω ∂P, φ ω ≤ φ' ω ∧ ∀ s ∈ chainLengths R, H s ω ≤ H' s ω)

end Phi44Eps
