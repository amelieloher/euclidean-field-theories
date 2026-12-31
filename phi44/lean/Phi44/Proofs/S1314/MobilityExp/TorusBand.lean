module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.MobilityExp.ChainMarginal
import Phi44.Proofs.S1314.MobilityExp.JointNorm

/-!
# Reading Theorem 12.9 on the tuned torus (paper lines 4907–4911)

Theorem 12.9 bounds `W_R/R − √σ f(φ_j)` in the joint law of the spins and of `φ_j`. With the law of the spins given
`φ_j` (`spinsLawGiven_marginal`, from `ChainConsistency.Stmt` and `ChainDomination.Stmt`) the triangle inequality gives
`|‖W_R‖/R − √σ‖f‖| ≤` the bound (`torus_triangle`); with Lemma 13.10, `√σ‖f‖ = g_j√(I₀ + O(ε))` (`cubic_sqrt`).
-/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.MobilityExpAux

private theorem lintegral_sq_lt_top {X : Type*} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ}
    (hF : MemLp F 2 μ) : ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ ≠ ∞ := by
  have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) two_ne_zero ENNReal.ofNat_ne_top hF.eLpNorm_lt_top
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at this
  exact this.ne

private theorem enorm_real_mul_sq (c : ℝ) (z : ℂ) :
    ‖(c : ℂ) * z‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * ‖z‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), mul_pow, sq_abs]

private theorem lintegral_real_mul_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (c : ℝ) (F : X → ℂ) :
    (∫⁻ x, ‖(c : ℂ) * F x‖ₑ ^ 2 ∂μ).toReal = c ^ 2 * (∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ).toReal := by
  simp_rw [enorm_real_mul_sq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Theorem 12.9 read in `L²`**: the joint bound gives `|‖W‖/r − √σ‖f‖| ≤ D`. -/
public theorem torus_triangle (h11 : Phi44.ChainConsistency.Stmt) (h12 : Phi44.ChainDomination.Stmt)
    (b Q M : ℕ) [NeZero b] [NeZero Q] (mass g : ℝ) (hg : 0 < g) (j : ℕ) (hj : j ≤ M)
    (W : Phi44.TorusField (Phi44.levelSide Q b M 0) → ℂ) (hW : MemLp W 2 (Phi44.spinLaw b Q M mass g))
    (f : Phi44.TorusField (Phi44.levelSide Q b M j) → ℂ) (hf : MemLp f 2 (Phi44.levelLaw b Q M mass g j))
    {r σ Dd : ℝ} (hr : 0 < r) (hD : 0 ≤ Dd)
    (hJ : ∫⁻ ψ, ∫⁻ φ, ‖W φ / (r : ℂ) - (Real.sqrt σ : ℂ) * f ψ‖ₑ ^ 2
        ∂(Phi44.depthChain b Q M mass g).spinsLawGiven j hj ψ ∂Phi44.levelLaw b Q M mass g j ≤
      ENNReal.ofReal (Dd ^ 2)) :
    |Real.sqrt (Phi44.sqNorm (Phi44.spinLaw b Q M mass g) W).toReal / r -
        Real.sqrt σ * Real.sqrt (Phi44.sqNorm (Phi44.levelLaw b Q M mass g j) f).toReal| ≤ Dd := by
  obtain ⟨hm, hP, hbind⟩ := spinsLawGiven_marginal h11 h12 b Q M mass g hg j hj
  have hWr : MemLp (fun φ => ((r⁻¹ : ℝ) : ℂ) * W φ) 2 (Phi44.spinLaw b Q M mass g) := hW.const_mul _
  have hfs : MemLp (fun ψ => (Real.sqrt σ : ℂ) * f ψ) 2 (Phi44.levelLaw b Q M mass g j) := hf.const_mul _
  have hJ' : ∫⁻ ψ, ∫⁻ φ, ‖((r⁻¹ : ℝ) : ℂ) * W φ - (Real.sqrt σ : ℂ) * f ψ‖ₑ ^ 2
        ∂(Phi44.depthChain b Q M mass g).spinsLawGiven j hj ψ ∂Phi44.levelLaw b Q M mass g j ≤
      ENNReal.ofReal (Dd ^ 2) := by
    convert hJ using 6 with ψ φ
    rw [Complex.ofReal_inv, div_eq_inv_mul]
  have key := joint_sqrt_bound hm hP hbind hWr.aestronglyMeasurable.aemeasurable hfs.aestronglyMeasurable.aemeasurable hD hJ'
    (lintegral_sq_lt_top hWr) (lintegral_sq_lt_top hfs)
  change |Real.sqrt (∫⁻ x : Phi44.TorusField (Phi44.levelSide Q b M 0), ‖((r⁻¹ : ℝ) : ℂ) * W x‖ₑ ^ 2
      ∂Phi44.spinLaw b Q M mass g).toReal - Real.sqrt (∫⁻ y : Phi44.TorusField (Phi44.levelSide Q b M j),
      ‖(Real.sqrt σ : ℂ) * f y‖ₑ ^ 2 ∂Phi44.levelLaw b Q M mass g j).toReal| ≤ Dd at key
  rw [lintegral_real_mul_sq (Phi44.spinLaw b Q M mass g) r⁻¹ W,
    lintegral_real_mul_sq (Phi44.levelLaw b Q M mass g j) (Real.sqrt σ) f, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at key
  unfold Phi44.sqNorm
  rwa [inv_mul_eq_div] at key

/-- Lemma 13.10 read as `√σ ‖f‖ = g_j √(I₀ + O(ε))`. -/
public theorem cubic_sqrt {σ y c I ε : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (h : |σ / c ^ 2 * y - I| ≤ ε) :
    c * Real.sqrt (I - ε) ≤ Real.sqrt σ * Real.sqrt y ∧ Real.sqrt σ * Real.sqrt y ≤ c * Real.sqrt (I + ε) := by
  rw [abs_le] at h
  have e : Real.sqrt σ * Real.sqrt y = c * Real.sqrt (σ / c ^ 2 * y) := by
    rw [← Real.sqrt_mul hσ.le, div_mul_eq_mul_div, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hc.le]
    field_simp
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hc.le,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hc.le⟩

end Phi44.Proofs.MobilityExpAux
