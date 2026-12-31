module

public import Phi44Eps.Statements.Foundations.P1b.PacketAndHeatBath
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.FreeState.Main
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# The observables of the critical Ising field

Paper `paper/phi44eps.tex`, lines 377, 5935, 9351. In the Ising model `φ(x)² = b` in every box that contains `x`. The function `min(1, |φ(x)² - b|)` is bounded and
continuous, so its mean vanishes in the free state, and `φ(x)² = b` for all `x` almost surely. Hence `∑ₓ |v(x)φ(x)| = √b ‖v‖_{ℓ¹}` almost surely, and `X_v` is bounded.

* `IsingPairing.sq_eq_of_isFreeState`: `φ(x)² = b` for all `x`, almost surely in every free state of the Ising model.
* `criticalIsingPairing`: the target.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

/-- In a finite Ising model `φ(x)² = b` almost surely. -/
private theorem IsingPairing.sq_spin_ferroLaw {X : Type*} [Fintype X] {b : ℝ} (hb : 0 ≤ b) (J : Matrix X X ℝ) (h : X → ℝ) (x : X) :
    ∀ᵐ φ ∂ferroLaw ⊤ b J h, φ x ^ 2 = b := by
  have h1 : ∀ᵐ s ∂singleSpin ⊤ b, s ^ 2 = b := by
    rw [singleSpin_top, ae_add_measure_iff]
    constructor <;> rw [ae_dirac_iff (measurableSet_eq_fun (by fun_prop) (by fun_prop))] <;> simp [Real.sq_sqrt hb]
  have h2 : ∀ᵐ φ ∂ferroRef ⊤ b X, φ x ^ 2 = b := (Measure.tendsto_eval_ae_ae (μ := fun _ : X => singleSpin ⊤ b) (i := x)).eventually h1
  rw [ferroLaw, ferroMeasure_eq]
  exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_le h2

/-- In a finite set that contains `x`, `φ(x)² = b` almost surely. -/
private theorem IsingPairing.sq_spin_boxLaw {b : ℝ} (hb : 0 ≤ b) (J : Site → ℝ) (h : Field) {Λ : Finset Site} {x : Site} (hx : x ∈ Λ) :
    ∀ᵐ φ ∂boxLaw ⊤ b J Λ h, φ x ^ 2 = b := by
  rw [boxLaw, ae_map_iff (measurable_extendZero Λ).aemeasurable (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  filter_upwards [IsingPairing.sq_spin_ferroLaw hb (kernelMatrix J Λ) (fun x => h x) ⟨x, hx⟩] with φ hφ
  simpa only [extendZero, hx, dite_true] using hφ

/-- **The spins of the Ising model on `ℤ³`**: in every free state with `g = ∞`, `φ(x)² = b` for all `x`, almost surely. -/
theorem IsingPairing.sq_eq_of_isFreeState {b : ℝ} (hb : 0 ≤ b) {J : Site → ℝ} {h : Field} {ν : Measure Field} (hν : IsFreeState ⊤ b J h ν) :
    ∀ᵐ φ ∂ν, ∀ x, φ x ^ 2 = b := by
  refine ae_all_iff.2 fun x => ?_
  have h0 (t : ℝ) : 0 ≤ min 1 |t ^ 2 - b| := le_min zero_le_one (abs_nonneg _)
  obtain ⟨h1, -, h2⟩ := hν.2 {x} (fun z => min 1 |z ⟨x, Finset.mem_singleton_self x⟩ ^ 2 - b|) (by fun_prop) ⟨1, fun z => by
    rw [abs_of_nonneg (h0 _), one_mul, one_mul]
    exact (min_le_left _ _).trans (Real.one_le_exp (Finset.sum_nonneg fun _ _ => abs_nonneg _))⟩
  have h3 : ∀ᶠ n in atTop, ∫ φ : Field, min 1 |φ x ^ 2 - b| ∂boxLaw ⊤ b J (box n) h = 0 := by
    filter_upwards [FreeState.tendsto_box.eventually_ge_atTop {x}] with n hn
    refine integral_eq_zero_of_ae ?_
    filter_upwards [IsingPairing.sq_spin_boxLaw hb J h (hn (Finset.mem_singleton_self x))] with φ hφ
    simp [hφ]
  have h4 : ∫ φ : Field, min 1 |φ x ^ 2 - b| ∂ν = 0 := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (h3.mono fun _ hn => hn.symm))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun φ : Field => h0 (φ x)) h1).1 h4] with φ hφ
  rcases min_choice 1 |φ x ^ 2 - b| with h5 | h5
  · exact absurd (h5.symm.trans hφ) one_ne_zero
  · exact sub_eq_zero.1 (abs_eq_zero.1 (h5.symm.trans hφ))

/-- If `φ(x)² = b` for all `x`, then `|v(x)φ(x)| = |v(x)|√b`. -/
private theorem IsingPairing.abs_mul_of_sq_eq {b : ℝ} {φ : Field} (hφ : ∀ x, φ x ^ 2 = b) (v : Field) (x : Site) :
    |v x * φ x| = |v x| * √b := by
  rw [abs_mul, ← hφ x, Real.sqrt_sq_eq_abs]

/-- If `φ(x)² = b` for all `x`, then for `v ∈ ℓ¹(ℤ³)` the series `X_v` converges absolutely. -/
private theorem IsingPairing.summable_of_sq_eq {b : ℝ} {φ : Field} (hφ : ∀ x, φ x ^ 2 = b) {v : Field} (hv : Summable fun x => |v x|) :
    Summable fun x => |v x * φ x| := by
  simp only [IsingPairing.abs_mul_of_sq_eq hφ v]
  exact hv.mul_right _

/-- If `φ(x)² = b` for all `x`, then `|X_v| ≤ √b ‖v‖_{ℓ¹}`. -/
private theorem IsingPairing.abs_fieldPairing_le {b : ℝ} {φ : Field} (hφ : ∀ x, φ x ^ 2 = b) {v : Field} (hv : Summable fun x => |v x|) :
    |fieldPairing v φ| ≤ ∑' x, |v x| * √b := by
  have h1 : Summable fun x => ‖v x * φ x‖ := by
    simp only [Real.norm_eq_abs]
    exact IsingPairing.summable_of_sq_eq hφ hv
  have h2 := norm_tsum_le_tsum_norm h1
  simp only [Real.norm_eq_abs, IsingPairing.abs_mul_of_sq_eq hφ v] at h2
  exact h2

/-- If the series `X_v` converges absolutely almost surely, then `X_v` is measurable. -/
private theorem IsingPairing.aestronglyMeasurable_fieldPairing {ν : Measure Field} {v : Field} (h : ∀ᵐ φ ∂ν, Summable fun x => |v x * φ x|) :
    AEStronglyMeasurable (fun φ : Field => fieldPairing v φ) ν := by
  have h1 (s : Finset Site) : Measurable fun φ : Field => ∑ x ∈ s, v x * φ x := by fun_prop
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Site)) (fun s => (h1 s).aestronglyMeasurable) ?_
  filter_upwards [h] with φ hφ
  exact hφ.of_abs.hasSum

/-- If `φ(x)² = b` for all `x` almost surely, then `X_v²` is integrable for `v ∈ ℓ¹(ℤ³)`. -/
private theorem IsingPairing.integrable_of_sq_eq {b : ℝ} {ν : Measure Field} [IsProbabilityMeasure ν] (hν : ∀ᵐ φ ∂ν, ∀ x, φ x ^ 2 = b) {v : Field}
    (hv : Summable fun x => |v x|) : Integrable (fun φ : Field => fieldPairing v φ ^ 2) ν := by
  have hmeas := IsingPairing.aestronglyMeasurable_fieldPairing (hν.mono fun φ hφ => IsingPairing.summable_of_sq_eq hφ hv)
  refine Integrable.of_bound (hmeas.pow 2) ((∑' x, |v x| * √b) ^ 2) (hν.mono fun φ hφ => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (IsingPairing.abs_fieldPairing_le hφ hv) 2

/-- **The observables of the critical Ising field** (lines 377, 5935, 9351): for `v ∈ ℓ¹(ℤ³)` the series `X_v` converges absolutely almost surely, and `X_v²` is
integrable. -/
theorem criticalIsingPairing : Phi44Eps.CriticalIsingPairing.Stmt := fun ε hc v hv => by
  have hν : IsFreeState ⊤ (-criticalMass ε ⊤) (interactionKernel ε (criticalMass ε ⊤) 0) 0 (criticalLaw ε ⊤) :=
    hc.latticeLawExists _ hc.criticalIsingMass
  have hP : IsProbabilityMeasure (criticalLaw ε ⊤) := hν.1
  have hsq := IsingPairing.sq_eq_of_isFreeState (neg_pos.2 (hc.criticalIsingMass rfl)).le hν
  exact ⟨hsq.mono fun φ hφ => IsingPairing.summable_of_sq_eq hφ hv, IsingPairing.integrable_of_sq_eq hsq hv⟩

end Phi44Eps.Proofs
