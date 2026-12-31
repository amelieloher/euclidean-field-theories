module

public import KPZ.Defs.SHF.Kernels
public import KPZ.Statements.Window
import KPZ.Proofs.SHF.Modulus.Steps

/-!
# The time modulus of the mollified flows

For `f ∈ C_c(ℝ² × ℝ²)` and `s < t`, the pairings
`𝒵_{s,t}(f)` of the mollified flows are continuous in `(s, t)` in probability, uniformly in the
mollified equation in units of `R_*` (`ε = e^{-2π/v}`, `0 < v ≤ 1`) and in the noise:
`E min(1, |𝒵_{s,t}(f) - 𝒵_{s',t'}(f)|) ≤ ε` for `|s' - s|, |t' - t| < δ(η, f, s, t, ε)`
(`TimeModulus.Stmt`, proved as `timeModulus`; the general window `𝔉(1)` is
`timeModulus_window`).

Route: only Theorem 3.1, through Corollary 3.3(i)
(`KPZ.SHF.junction_starts_partDeterministic`), `E 𝒵 = p` and Markov's inequality; no higher
moments. The modulus is in probability (a truncated mean), the form used by the tightness and
the continuity of the limit points (P0.5); an `L¹` modulus would need a uniform second moment.

Layout: `Modulus/Kernel` (tested kernels, heat smoothing, means), `Modulus/Split` (a free end
or start segment: Chapman–Kolmogorov), `Modulus/Removal` (removing a short segment, from
Corollary 3.3(i)), `Modulus/Smoothing` (the deterministic smoothing errors),
`Modulus/Combine` (bookkeeping), `Modulus/Moves` (end and start moves), `Modulus/Pairing`
(the pairing through tested kernels), `Modulus/Steps` (the assembly).
-/

open MeasureTheory Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF

/-- **Time modulus of the mollified flows in units of `R_*`**: for
`f ∈ C_c(ℝ² × ℝ²)`, `s < t` and `ε > 0` there is `δ > 0` with
`E min(1, |𝒵_{s,t}(f) - 𝒵_{s',t'}(f)|) ≤ ε` whenever `|s' - s| < δ` and `|t' - t| < δ`, for the
flow `𝒵` of the mollified equation with cut-off `e^{-2π/v}` and strength `0 < v ≤ 1` driven by
any regular white noise. -/
@[expose] public def TimeModulus.Stmt : Prop :=
  ∀ (η : Mollifier) (f : C_c(Plane × Plane, ℝ)) (s t : ℝ), s < t →
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ s' t' : ℝ, |s' - s| < δ → |t' - t| < δ →
      ∫⁻ ω, ENNReal.ofReal (min 1 |pairing (kernelFlow η (refCutoff v) v ξ) s t f ω -
        pairing (kernelFlow η (refCutoff v) v ξ) s' t' f ω|) ∂P ≤ ENNReal.ofReal ε

/-- The time modulus in the window `𝔉(1)`. -/
public theorem timeModulus_window (η : Mollifier) (f : C_c(Plane × Plane, ℝ)) {s t : ℝ}
    (hst : s < t) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (d v : ℝ), Window 1 d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (s' t' : ℝ), |s' - s| < δ → |t' - t| < δ →
      ∫⁻ ω, ENNReal.ofReal (min 1 |pairing (kernelFlow η d v ξ) s t f ω -
        pairing (kernelFlow η d v ξ) s' t' f ω|) ∂P ≤ ENNReal.ofReal ε :=
  ModulusProof.pairing_modulus η f hst hε

/-- The equation in units of `R_*` with `v ≤ 1` lies in the window `𝔉(1)`. -/
public theorem window_one_refCutoff {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    Window 1 (refCutoff v) v where
  d_pos := Real.exp_pos _
  v_pos := hv
  v_le := hv1
  log_le := by
    rw [one_div, Real.log_inv, refCutoff, Real.log_exp, neg_neg]
    have : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
      field_simp
    linarith

/-- **The time modulus.** -/
public theorem timeModulus : TimeModulus.Stmt := by
  intro η f s t hst ε hε
  obtain ⟨δ, hδ, h⟩ := timeModulus_window η f hst hε
  exact ⟨δ, hδ, fun v hv hv1 => h _ v (window_one_refCutoff hv hv1)⟩

end KPZ.SHF
