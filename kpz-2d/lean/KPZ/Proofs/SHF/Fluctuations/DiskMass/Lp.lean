module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Probability.Notation

/-!
# Bounds in `L^p` used in the proof of Lemma 6.2 of the SHF paper

* `eLpNorm_le_quad`: if `|f| ≤ c₀ + |S| + k S²` almost surely and `‖S‖_{2p} ≤ B`, then
  `‖f‖_p ≤ c₀ + B + k B²` (the pattern of `TheoremCProof.lp_bound`).
* `eLpNorm_toReal_le`: `‖X.toReal‖_p ≤ ‖X‖_p` for `X : Ω → [0, ∞]`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

public section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- `‖X.toReal‖_p ≤ ‖X‖_p`. -/
theorem eLpNorm_toReal_le {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (p : ℝ≥0∞) :
    eLpNorm (fun ω => (X ω).toReal) p P ≤ eLpNorm X p P :=
  eLpNorm_mono_enorm (ENNReal.measurable_toReal.comp_aemeasurable hX).aestronglyMeasurable
    fun ω => by
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, enorm_eq_self]
    exact ENNReal.ofReal_toReal_le

/-- A `[0, ∞]`-valued variable with a finite `p`-norm (`0 < p < ∞`) is finite almost surely. -/
theorem ae_lt_top_of_eLpNorm {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {p : ℝ} (hp : 0 < p)
    (h : eLpNorm X (ENNReal.ofReal p) P ≠ ⊤) : ∀ᵐ ω ∂P, X ω < ⊤ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top
      hX.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le] at h
  simp only [enorm_eq_self] at h
  have h' : ∫⁻ ω, X ω ^ p ∂P ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at h
    exact h rfl
  filter_upwards [ae_lt_top' (hX.pow_const p) h'] with ω hω
  exact (ENNReal.rpow_lt_top_iff_of_pos hp).1 hω

/-- **The quadratic bound in `L^p`.** -/
theorem eLpNorm_le_quad [IsProbabilityMeasure P] {f S : Ω → ℝ}
    (hf : AEStronglyMeasurable f P) (hS : AEStronglyMeasurable S P) {c₀ k B p : ℝ}
    (hc₀ : 0 ≤ c₀) (hk : 0 ≤ k) (hB : 0 ≤ B) (hp : 1 ≤ p)
    (hSB : eLpNorm S (ENNReal.ofReal (2 * p)) P ≤ ENNReal.ofReal B)
    (h : ∀ᵐ ω ∂P, |f ω| ≤ c₀ + |S ω| + k * S ω ^ 2) :
    eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal (c₀ + B + k * B ^ 2) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have h2p : ENNReal.ofReal p * ENNReal.ofReal 2 = ENNReal.ofReal (2 * p) := by
    rw [← ENNReal.ofReal_mul (by linarith), mul_comm]
  have e1 : eLpNorm (fun ω => |S ω|) (ENNReal.ofReal p) P ≤ ENNReal.ofReal B := by
    have : eLpNorm (fun ω => |S ω|) (ENNReal.ofReal p) P = eLpNorm S (ENNReal.ofReal p) P := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm (p := ENNReal.ofReal p) S hS
    rw [this]
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans hSB
  have e2 : eLpNorm (fun ω => k * S ω ^ 2) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (k * B ^ 2) := by
    have hsm : (fun ω => k * S ω ^ 2) = k • fun ω => ‖S ω‖ ^ (2 : ℝ) := by
      funext ω
      simp [sq_abs]
    rw [hsm, eLpNorm_const_smul, eLpNorm_norm_rpow S hS two_pos, h2p, Real.enorm_eq_ofReal hk,
      ENNReal.ofReal_mul hk, ENNReal.ofReal_pow hB, ENNReal.rpow_two]
    gcongr
  have e3 : eLpNorm (fun _ : Ω => c₀) (ENNReal.ofReal p) P ≤ ENNReal.ofReal c₀ := by
    rw [eLpNorm_const _ (by positivity) (IsProbabilityMeasure.ne_zero P), measure_univ,
      ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal hc₀]
  have hsum : eLpNorm (fun ω => c₀ + |S ω| + k * S ω ^ 2) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal c₀ + ENNReal.ofReal B + ENNReal.ofReal (k * B ^ 2) := by
    have hfun : (fun ω => c₀ + |S ω| + k * S ω ^ 2) =
        ((fun _ => c₀) + fun ω => |S ω|) + fun ω => k * S ω ^ 2 := rfl
    rw [hfun]
    calc _ ≤ _ := eLpNorm_add_le hp1
      _ ≤ _ := add_le_add (eLpNorm_add_le hp1) le_rfl
      _ ≤ _ := add_le_add (add_le_add e3 e1) e2
  have hg : ∀ᵐ ω ∂P, ‖f ω‖ ≤ c₀ + |S ω| + k * S ω ^ 2 := by
    filter_upwards [h] with ω hω
    rwa [Real.norm_eq_abs]
  calc eLpNorm f (ENNReal.ofReal p) P
      ≤ eLpNorm (fun ω => c₀ + |S ω| + k * S ω ^ 2) (ENNReal.ofReal p) P :=
        eLpNorm_mono_ae_real hf hg
    _ ≤ _ := hsum
    _ = _ := by rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hc₀ hB]

end

end KPZ.SHF.DiskMassProof
