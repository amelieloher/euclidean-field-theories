module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Phi44Eps.Proofs.S1112.Shifted.Compact
import Phi44Eps.Proofs.S1112.Shifted.Limit
import Phi44Eps.Proofs.S5.Sources.KernelMoments
import Phi44Eps.Proofs.S8.Replica.Derivative
import Phi44Eps.Proofs.S9.LatticeChain.Kernels

/-!
# The measure `𝒫_r` increases with the cutoff

Paper `paper/phi44eps.tex`, line 4278: "By Theorem `t.sign` it increases with `r`." The weights `R^{-α}G_{rR}(x)` of the points `x/R` increase with `r`, since the interaction increases with the cutoff.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Shifted

variable {ε : ℝ}

private theorem twoPoint_cut_mono (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} {lam : ℝ} (hg : IsFerroParam g (-lam)) {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') (x : Site) :
    twoPoint (cutLaw ε g lam r 0) x ≤ twoPoint (cutLaw ε g lam r' 0) x := by
  have hJ {t : ℝ} (ht : 0 < t) : IsInteractionKernel (interactionKernel ε lam (cutKernel ε t)) := by
    have h := Sources.isInteractionKernel_cut hε lam (ENNReal.ofReal_pos.2 ht)
    rwa [show cutKernelTop ε (ENNReal.ofReal t) = cutKernel ε t by simp [cutKernelTop, ENNReal.toReal_ofReal ht.le]] at h
  refine ReplicaWords.twoPoint_mono hg (hJ hr) (hJ (hr.trans_le hrr)) (fun y => ?_) x
  have := LatticeChain.cutKernel_le hε hr hrr y
  unfold interactionKernel
  linarith

/-- The integral of `ψ` against the measure that gives the point `x/k` the weight `k^{-α}G_{kr}(x)`. -/
private noncomputable def latticeForm (ε : ℝ) (ψ : Space → ℝ) (r k : ℝ) : ℝ≥0∞ :=
  ∑' x : Site, ENNReal.ofReal (k ^ (-alphaExp ε) * twoPoint (cutLaw ε 1 (criticalMass ε 1) (k * r) 0) x) * ENNReal.ofReal (ψ (scaledSite k x))

private theorem latticeForm_eq (hw : CriticalObjectsWellDefined ε 1) (ψ : Space → ℝ) {r k : ℝ} (hr : 0 < r) (hk : 0 < k) :
    latticeForm ε ψ r k = ENNReal.ofReal (scaledChi ε 1 (criticalMass ε 1) (k * r) * r ^ alphaExp ε) *
      ∫⁻ z, ENNReal.ofReal (ψ (r • z)) ∂runningProfile ε 1 (criticalMass ε 1) (k * r) := by
  have hkr := mul_pos hk hr
  have hχ : 0 < cutChi ε 1 (criticalMass ε 1) (k * r) := ENNReal.toReal_pos (hw.cutSusceptibility_pos _ hkr).ne' (hw.cutSusceptibility_lt_top _ hkr).ne
  have h0 : 0 ≤ scaledChi ε 1 (criticalMass ε 1) (k * r) * r ^ alphaExp ε :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hkr.le _) hχ.le) (Real.rpow_nonneg hr.le _)
  rw [lintegral_runningProfile, ← ENNReal.tsum_mul_left, latticeForm]
  refine tsum_congr fun x => ?_
  have e1 : r • scaledSite (k * r) x = scaledSite k x := by
    ext i
    simp only [scaledSite, siteToSpace, PiLp.smul_apply, smul_eq_mul]
    field_simp
  have e2 : k ^ (-alphaExp ε) * twoPoint (cutLaw ε 1 (criticalMass ε 1) (k * r) 0) x =
      scaledChi ε 1 (criticalMass ε 1) (k * r) * r ^ alphaExp ε * profileWeight ε 1 (criticalMass ε 1) (k * r) x := by
    have h3 := (Real.rpow_pos_of_pos hr (alphaExp ε)).ne'
    rw [scaledChi, profileWeight, Real.mul_rpow hk.le hr.le, Real.rpow_neg hr.le]
    field_simp
  rw [e1, e2, ENNReal.ofReal_mul h0, mul_assoc]

private theorem tendsto_latticeForm (hw : CriticalObjectsWellDefined ε 1)
    (hl : ∀ N : ℕ → ℝ, Tendsto N atTop atTop → ConvergesPolynomially (fun k => runningProfile ε 1 (criticalMass ε 1) (N k)) (fixedProfile ε) ∧
      Tendsto (fun k => scaledChi ε 1 (criticalMass ε 1) (N k)) atTop (𝓝 (fixedScaledChi ε)))
    {ψ : Space → ℝ} (hψ : IsCc ψ) (h0 : ∀ x, 0 ≤ ψ x) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ => latticeForm ε ψ r k) atTop (𝓝 (∫⁻ x, ENNReal.ofReal (ψ x) ∂fixedCutCov ε r)) := by
  obtain ⟨a1, a2⟩ := hl (fun k => k * r) (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖ψ x‖ ≤ M := hψ.1.bounded_above_of_compact_support hψ.2
  obtain ⟨b1, b2, b3⟩ := a1 (fun z => ψ (r • z)) (hψ.1.comp (continuous_const_smul r)) ⟨M, 0, fun z => by simpa using hM _⟩
  rw [lintegral_fixedCutCov ε r hψ.1.measurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal b1 (.of_forall fun z => h0 _)]
  refine (ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (a2.mul_const _)) (.inr ENNReal.ofReal_ne_top) (ENNReal.tendsto_ofReal b3) (.inr ENNReal.ofReal_ne_top)).congr' ?_
  filter_upwards [b2, eventually_gt_atTop 0] with k hk hk0
  rw [latticeForm_eq hw ψ hr (Nat.cast_pos.2 hk0), ofReal_integral_eq_lintegral_ofReal hk (.of_forall fun z => h0 _)]

/-- `𝒫_r ≤ 𝒫_{r'}` for `r ≤ r'` (line 4278). -/
theorem exists_fixedCutCov_mono (h : FixedPointUniqueness.partShapes.Stmt) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    0 < fixedScaledChi ε ∧ ∀ r r' : ℝ, 0 < r → r ≤ r' → IsFiniteMeasure (fixedCutCov ε r) → IsFiniteMeasure (fixedCutCov ε r') → fixedCutCov ε r ≤ fixedCutCov ε r' := by
  obtain ⟨ε₁, hε₁, H⟩ := exists_limits h
  refine ⟨min ε₁ (1 / 5), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨hw, hχ, hl⟩ := H ε h0 (hlt.trans_le (min_le_left _ _))
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0.le, (hlt.trans_le (min_le_right _ _)).le⟩
  refine ⟨hχ, fun r r' hr hrr hf hf' => le_of_forall_isCc fun ψ hψ hψ0 => ?_⟩
  refine le_of_tendsto_of_tendsto (tendsto_latticeForm hw hl hψ hψ0 hr) (tendsto_latticeForm hw hl hψ hψ0 (hr.trans_le hrr)) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk0
  have hk : 0 < (k : ℝ) := Nat.cast_pos.2 hk0
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hk.le _))) _
  exact twoPoint_cut_mono hε ⟨one_pos, fun h => by simp at h⟩ (mul_pos hk hr) (mul_le_mul_of_nonneg_left hrr hk.le) x

end Phi44Eps.Proofs.Shifted
