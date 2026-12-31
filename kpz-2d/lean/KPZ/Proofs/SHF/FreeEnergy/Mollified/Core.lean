module

public import KPZ.Statements.SHF.Fluctuations
public import KPZ.Defs.Strong.Units
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Proofs.SHF.FreeEnergy.Mollified.Sandwich
public import KPZ.Proofs.SHF.Fluctuations.Removal.OneStep
import KPZ.Proofs.SHF.FreeEnergy.Mollified.Chain
import KPZ.Proofs.Strong.BoxPlane
import KPZ.Proofs.Strong.Units
import KPZ.Proofs.Strong.Size
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Common.Autocorrelation

/-!
# The free energy in units of `R_*` (Theorem 6.3, (e.E.goal))

Source: `paper-shf/sections/06-fluctuations.tex:242-262` (Steps 1, 4 and 5 of the proof of
Theorem 6.3 `t.moll`).

For the equation in units of `R_*` (cutoff `e^{-2π/v}`, on the plane), `0 < v ≤ V` and `S ≥ 2`:
`‖G^{[0,S]}_{0,S}[μ] - γ(v) S‖_p ≤ C(p) (1/v + A_v(S))` for the two laws of ends
`μ = δ_{(0,0)}` (point to point) and `μ = δ_0 ⊗ p_S(y) dy` (point to plane, `coreLaw`).
The removals at the ends are `MollifiedEnds.chain`; the remaining gain with the noise during
`[1, S-1]` is compared with `γ S` by Corollary 7.3 of paper 2 (`KPZ.Strong.boxPlane`, with
`α = 1`), directly for `δ_{(0,0)}` and through the Gaussian sandwich
(`MollifiedEnds.plane_sandwich`) for `δ_0 ⊗ p_S`. The paper's Step 4 cites Lemma 4.1 and
Corollary 5.21 of paper 2 for `‖G_S - γS‖_p ≤ C(p) A(S)`; here this is the case `x = y = 0` of
Corollary 7.3, which contains it.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.MollifiedEnds

/-- The two laws of ends: `δ_0 ⊗ p_S(y) dy` (`true`, point to plane) and `δ_{(0,0)}` (`false`,
point to point). -/
@[expose] noncomputable def coreLaw (b : Bool) (S : ℝ) : Measure (Plane × Plane) :=
  if b then planeLaw S else Measure.dirac (0, 0)

theorem isProbabilityMeasure_coreLaw (b : Bool) {S : ℝ} (hS : 0 < S) :
    IsProbabilityMeasure (coreLaw b S) := by
  cases b
  · simp only [coreLaw, Bool.false_eq_true, ↓reduceIte]; infer_instance
  · simp only [coreLaw, ↓reduceIte]; exact isProbabilityMeasure_planeLaw hS

/-- The constant of Corollary 7.3 of paper 2 with `α = 1`. -/
noncomputable def boxConst (η : Mollifier) (V q : ℝ) : ℝ :=
  if h : 0 < V ∧ 1 ≤ q then Classical.choose (Strong.BoxPlane.proof η V h.1 1 q one_pos h.2) else 1

theorem boxConst_pos (η : Mollifier) (V q : ℝ) : 0 < boxConst η V q := by
  unfold boxConst
  split_ifs with h
  · exact (Classical.choose_spec (Strong.BoxPlane.proof η V h.1 1 q one_pos h.2)).1
  · exact one_pos

theorem boxConst_spec (η : Mollifier) {V q : ℝ} (hV : 0 < V) (hq : 1 ≤ q) :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsWhiteNoise ⊤ ξ P →
    ∀ v : ℝ, 0 < v → v ≤ V → ∀ t : ℝ, 2 ≤ t →
      let r := growthRadius η (Strong.starCutoff v) v P ξ t
      let X := fun ω => ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
        (|twoEndedHeight η (Strong.starCutoff v) v ξ 0 t (r • x) (r • y) ω -
            velocity η (Strong.starCutoff v) v P ξ * t| / (1 + ‖x‖ + ‖y‖) ^ (1 : ℝ))
      MemLp X (ENNReal.ofReal q) P ∧
        eLpNorm X (ENNReal.ofReal q) P ≤ ENNReal.ofReal (boxConst η V q * Strong.size η v P ξ t) := by
  have h : 0 < V ∧ 1 ≤ q := ⟨hV, hq⟩
  have hs := (Classical.choose_spec (Strong.BoxPlane.proof η V h.1 1 q one_pos h.2)).2
  unfold boxConst
  simp only [h, and_self, ↓reduceDIte]
  exact hs

/-- An `[0, ∞]`-valued function with finite `L^q` norm is finite almost everywhere. -/
theorem ae_lt_top_of_eLpNorm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX : AEStronglyMeasurable X P) {q : ℝ} (hq : 0 < q)
    (h : eLpNorm X (ENNReal.ofReal q) P < ⊤) : ∀ᵐ ω ∂P, X ω < ⊤ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hX,
    ENNReal.toReal_ofReal hq.le] at h
  have h2 : ∫⁻ ω, ‖X ω‖ₑ ^ q ∂P < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by positivity : (0 : ℝ) < 1 / q)).1 h
  filter_upwards [ae_lt_top' (hX.aemeasurable.enorm.pow_const q) h2.ne] with ω hω
  rw [enorm_eq_self] at hω
  exact (ENNReal.rpow_lt_top_iff_of_pos hq).1 hω

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem mass_dirac_twoEnded (S : ℝ) (ω : Ω) :
    mass η d v ξ (Icc 1 (S - 1)) 0 S (Kernel.const Ω (Measure.dirac (0, 0))) ω =
      twoEndedMass η d v ξ 0 S 0 0 ω := by
  simp only [twoEndedMass, zero_add]

omit [IsProbabilityMeasure P] in
theorem mass_planeLaw_twoEnded (S : ℝ) (ω : Ω) :
    mass η d v ξ (Icc 1 (S - 1)) 0 S (Kernel.const Ω (planeLaw S)) ω =
      ∫⁻ y, ENNReal.ofReal (heatKernel S y) * twoEndedMass η d v ξ 0 S 0 y ω := by
  simp only [mass, Kernel.const_apply, twoEndedMass, zero_add, lintegral_dirac]
  exact lintegral_planeLaw S _

/-- The pointwise bound for the gain with the noise during `[1, S-1]`, on the event where the
two-ended masses are the exponentials of the heights: with `M` a bound for the weighted
supremum of Corollary 7.3 (`α = 1`), `|G - γS| ≤ 1 + M + 2M²/A`. -/
theorem final_pointwise {S A γ M : ℝ} (hS : 0 < S) (hA : 1 ≤ A) (b : Bool) (ω : Ω)
    (hE : ∀ x y : Plane, twoEndedMass η d v ξ 0 S x y ω =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 S x y ω)))
    (hM : ∀ y : Plane, |twoEndedHeight η d v ξ 0 S 0 y ω - γ * S| ≤
      M * (1 + ‖y‖ / Real.sqrt (S * A))) :
    |gainOf η d v ξ (Icc 1 (S - 1)) 0 S (coreLaw b S) ω - γ * S| ≤ 1 + M + 2 * M ^ 2 / A := by
  cases b
  · simp only [gainOf, coreLaw, Bool.false_eq_true, ↓reduceIte, mass_dirac_twoEnded, hE,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    have h := hM 0
    simp only [norm_zero, zero_div, add_zero, mul_one] at h
    have : 0 ≤ 2 * M ^ 2 / A := by positivity
    linarith
  · simp only [gainOf, coreLaw, ↓reduceIte, mass_planeLaw_twoEnded, hE]
    exact plane_sandwich hS hA hM

end KPZ.SHF.MollifiedEnds
