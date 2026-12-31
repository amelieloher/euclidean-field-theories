module

public import KPZ.Defs.SHF.Stationary
public import KPZ.Defs.SHF.Measurements
public import KPZ.Defs.Observation.Weak
public import KPZ.Statements.SHF.Coupling
public import KPZ.Statements.Sec10.Defs.Covariance
import KPZ.Proofs.SHF.Measurements.CovPrelimit
import KPZ.Proofs.SHF.Measurements.RescaleVariance
import KPZ.Proofs.SHF.Measurements.SeqFacts
import KPZ.Proofs.Strong.Measurements.Units
import KPZ.Proofs.Sec10.MeasurementReduction.StationaryCellVariance
import KPZ.Proofs.Sec07.Ordered.ScaleLaw
import KPZ.Proofs.Common.Cell

/-!
# The prelimit identities of Proposition 5.3

Source: `paper-shf/sections/05-coupling.tex:30-43` ((e.kappa.k)), `05-coupling.tex:89-93`
(Steps 1-3 of the proof of Proposition 5.3, `p.meas`) and `05-coupling.tex:56` (units of `R`).

For the data of Corollary 4.2 at any length `R₀`, `R > 0`, an index `k` with `ε_k ≤ 1`,
`L_k ≥ 8`, the stationary law `μ` of `(ε_k/R, v_k, L_k/R)` and any noise of the torus of side
`L_k/R`, with `halfU S k R y = ½E[U^{(k)}(0)U^{(k)}(y)]` (`T = R²`, original units):
* `prelimitCovariance_eq_halfU`: `κ^{(k)}_1(y/R) = halfU S k R y`;
* `pointVariance_eq_halfU`: `𝒱^{(k)}_R = K_1(0)⁻¹ halfU S k R 0`;
* `measuredNoise_eq_halfU`: `𝒬^{(k)}_R = R⁻² ∫_{cell L_k} halfU S k R`, and `halfU S k R` is
  integrable on the cell (`integrableOn_halfU`);
* `prelimit_bounds`: Lemma 5.2 at `(ε_k/R, v_k, L_k/R)`, in the units of `R₀`
  (`refCutoff v_k / (R/R₀) = ε_k/R`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace KPZ.SHF.MeasurementsProof

open Foundations

variable {η : Mollifier} {R₀ : ℝ}

/-- `½E[U^{(k)}(0)U^{(k)}(y)]` at `T = R²` for the two futures of the `k`-th equation. -/
@[expose] noncomputable def halfU (S : TwoFutureSequence η R₀) (k : ℕ) (R : ℝ) (y : Plane) : ℝ :=
  ∫ ω, (1 / 2 : ℝ) * ((measureHeight (R ^ 2) (S.measure k ((R ^ 2).toNNReal : ℝ) ω) 0 -
      measureHeight (R ^ 2) (heightMeasure (S.H2 k) R₀ ((R ^ 2).toNNReal : ℝ) ω) 0) *
    (measureHeight (R ^ 2) (S.measure k ((R ^ 2).toNNReal : ℝ) ω) y -
      measureHeight (R ^ 2) (heightMeasure (S.H2 k) R₀ ((R ^ 2).toNNReal : ℝ) ω) y)) ∂S.P k

theorem halfU_def (S : TwoFutureSequence η R₀) (k : ℕ) (R : ℝ) (y : Plane) :
    halfU S k R y =
      ∫ ω, (1 / 2 : ℝ) * ((measureHeight (R ^ 2) (S.measure k ((R ^ 2).toNNReal : ℝ) ω) 0 -
        measureHeight (R ^ 2) (heightMeasure (S.H2 k) R₀ ((R ^ 2).toNNReal : ℝ) ω) 0) *
      (measureHeight (R ^ 2) (S.measure k ((R ^ 2).toNNReal : ℝ) ω) y -
        measureHeight (R ^ 2) (heightMeasure (S.H2 k) R₀ ((R ^ 2).toNNReal : ℝ) ω) y))
        ∂S.P k := rfl

/-- `halfU` is the mean covariance `κ(R², R²; 0, y)` of the `k`-th stationary law. -/
theorem halfU_eq_smc (S : TwoFutureSequence η R₀) {k : ℕ} (hside : 8 ≤ S.side k)
    (heps : S.eps k ≤ 1) {R : ℝ} (hR : 0 < R) (y : Plane) :
    halfU S k R y = stationaryMeanCovariance η (S.eps k) (S.v k)
      ((S.P k).map (fun ω => center (ENNReal.ofReal (S.side k)) (S.H k 0 ω))) (S.P k) (S.ξ k)
      (R ^ 2) (R ^ 2) 0 y := by
  have hT : ((R ^ 2).toNNReal : ℝ) = R ^ 2 := Real.coe_toNNReal _ (sq_nonneg R)
  rw [halfU_def, hT]
  exact half_U_eq S hside heps (pow_pos hR 2) (pow_pos hR 2) y

/-- `κ_1(0)` is the mean conditional variance of `F_1(·, 0)`. -/
theorem prelimitCovariance_zero {d v : ℝ} {l : ℝ≥0∞} (μ : Measure Height) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) :
    prelimitCovariance η d v μ P ξ 1 0 =
      ∫ h, condVariance η d v P ξ 1 (fun h => smoothedHeight 1 h 0) h ∂μ := by
  unfold prelimitCovariance
  congr 1
  funext h
  simp only [condVariance, sub_self, ← two_mul]
  rw [variance_const_mul, show (fun _ : Ω => (0 : ℝ)) = 0 from rfl, variance_zero]
  ring

/-- `halfU` is integrable on the cell of side `L_k`. -/
theorem integrableOn_halfU (S : TwoFutureSequence η R₀) {k : ℕ} (hside : 8 ≤ S.side k)
    (heps : S.eps k ≤ 1) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (halfU S k R) (cell (ENNReal.ofReal (S.side k))) := by
  have hdl : ENNReal.ofReal (S.eps k) ≤ ENNReal.ofReal (S.side k) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have h := (stationaryMeanCellVariance η _ ENNReal.ofReal_lt_top (S.Ω k) (S.P k) (S.ξ k)
    (S.white k) (S.eps k) (S.v k) (S.eps_pos k) (S.v_pos k).le hdl _ ((S.stationary k).law 0)
    (R ^ 2) (R ^ 2) (sq_nonneg R) (pow_pos hR 2)).1
  have he : halfU S k R = stationaryMeanCovariance η (S.eps k) (S.v k)
      ((S.P k).map (fun ω => center (ENNReal.ofReal (S.side k)) (S.H k 0 ω))) (S.P k) (S.ξ k)
      (R ^ 2) (R ^ 2) 0 := funext fun y => halfU_eq_smc S hside heps hR y
  rw [he]
  exact h

section Identities

variable (S : TwoFutureSequence η R₀) {k : ℕ} (hside : 8 ≤ S.side k) (heps : S.eps k ≤ 1)
  {R : ℝ} (hR : 0 < R) {μ : Measure Height}
  (hμ : IsStationaryLaw η (S.eps k / R) (S.v k) (ENNReal.ofReal (S.side k / R)) μ)
  {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ξ' : NoiseSpace (ENNReal.ofReal (S.side k / R)) → Ω' → ℝ}
  (hξ' : IsRegularWhiteNoise _ ξ' P')
include hside heps hR hμ hξ'

/-- **The prelimit covariance is `½E[U(0)U(y)]`** ((e.kappa.k) in units of `R`). -/
theorem prelimitCovariance_eq_halfU (y : Plane) :
    prelimitCovariance η (S.eps k / R) (S.v k) μ P' ξ' 1 (R⁻¹ • y) = halfU S k R y := by
  have hl0 : 0 < S.side k := by linarith
  have hdl : ENNReal.ofReal (S.eps k) ≤ ENNReal.ofReal (S.side k) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  rw [halfU_eq_smc S hside heps hR y]
  exact prelimitCovariance_units (S.eps_pos k) (S.v_pos k).le hdl ENNReal.ofReal_lt_top
    (S.white k) ((S.stationary k).law 0) hR (ENNReal.ofReal_div_of_pos hR) hμ hξ' y

/-- **The prelimit point variance**: `𝒱^{(k)}_R = K_1(0)⁻¹ ½E[U(0)²]`. -/
theorem pointVariance_eq_halfU :
    Weak.pointVariance η (S.eps k / R) (S.v k) μ P' ξ' =
      (linearSmoothedCovariance η (S.eps k / R) (ENNReal.ofReal (S.side k / R)) 1 0)⁻¹ *
        halfU S k R 0 := by
  have h := prelimitCovariance_eq_halfU S hside heps hR hμ hξ' 0
  rw [smul_zero] at h
  unfold Weak.pointVariance
  rw [← prelimitCovariance_zero, h]

/-- **The prelimit noise measurement**: `𝒬^{(k)}_R = R⁻² ∫_{cell L_k} ½E[U(0)U(z)] dz`. -/
theorem measuredNoise_eq_halfU :
    Weak.measuredNoise η (S.eps k / R) (S.v k) μ P' ξ' =
      (R ^ 2)⁻¹ * ∫ z in cell (ENNReal.ofReal (S.side k)), halfU S k R z := by
  have hl0 : 0 < S.side k := by linarith
  have hdl : ENNReal.ofReal (S.eps k) ≤ ENNReal.ofReal (S.side k) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hsq : Real.sqrt (R ^ 2) = R := Real.sqrt_sq hR.le
  have hside' : ENNReal.ofReal (S.side k / R) =
      ENNReal.ofReal (S.side k) / ENNReal.ofReal (Real.sqrt (R ^ 2)) := by
    rw [hsq]
    exact ENNReal.ofReal_div_of_pos hR
  have h := Strong.MeasurementsProof.cell_integral_units (η := η) (S.eps_pos k) (S.v_pos k).le
    hdl ENNReal.ofReal_lt_top (S.white k) hξ' ((S.stationary k).law 0) (pow_pos hR 2) hside'
    zero_le_one
  -- the law `μ` is the dilated law of `H^{(k)}_0`
  have hlR := ENNReal.ofReal_div_of_pos (x := S.side k) hR
  rw [hlR] at hμ
  have hS := OrderedProof.ordered_scale_stationary (S.eps_pos k) (S.v_pos k).le hdl
    ENNReal.ofReal_lt_top hR ((S.stationary k).law 0) hμ
  have hfun : (fun h : Height => h.comp ⟨fun x => Real.sqrt (R ^ 2) • x, by fun_prop⟩) =
      rescaleHeight R := by
    funext h
    ext x
    show h (Real.sqrt (R ^ 2) • x) = h (R • x)
    rw [hsq]
  rw [hfun, hS.map_eq, hsq, mul_one] at h
  have he : stationaryMeanCovariance η (S.eps k) (S.v k)
      ((S.P k).map (fun ω => center (ENNReal.ofReal (S.side k)) (S.H k 0 ω))) (S.P k) (S.ξ k)
      (R ^ 2) (R ^ 2) 0 = halfU S k R := funext fun y => (halfU_eq_smc S hside heps hR y).symm
  rw [he] at h
  unfold Weak.measuredNoise
  rw [h, ENNReal.toReal_ofReal (div_nonneg hl0.le hR.le), ENNReal.toReal_ofReal hl0.le]
  field_simp

end Identities

/-- **Lemma 5.2 at `(ε_k/R, v_k, L_k/R)`**: `1 ≤ 𝒩` and `0 ≤ κ_1(z) ≤ C (1 + |z|)^{-3}` on the
cell, with `C` evaluated at `log₊(R/R₀)` (Lemma 5.2 is stated in the units of `R_* = R₀`). -/
theorem prelimit_bounds {C : ℝ → ℝ} (hC : ∀ (v R L : ℝ), 0 < v → v ≤ 1 → refCutoff v ≤ R →
      8 * R ≤ L → ∀ (μ : Measure Height),
      IsStationaryLaw η (refCutoff v / R) v (ENNReal.ofReal (L / R)) μ →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : NoiseSpace (ENNReal.ofReal (L / R)) → Ω → ℝ),
        IsRegularWhiteNoise (ENNReal.ofReal (L / R)) ξ P →
        1 ≤ spread μ ∧ spread μ ≤ C (max (Real.log R) 0) ∧
        ∀ y ∈ cell (ENNReal.ofReal (L / R)),
          0 ≤ prelimitCovariance η (refCutoff v / R) v μ P ξ 1 y ∧
          prelimitCovariance η (refCutoff v / R) v μ P ξ 1 y ≤
            C (max (Real.log R) 0) * (1 + ‖y‖) ^ (-3 : ℝ))
    (S : StationarySequence η R₀) {k : ℕ} (hv : S.v k ≤ 1) {R : ℝ} (hR : 0 < R)
    (heps : S.eps k ≤ R) (hside : 8 * R ≤ S.side k) {μ : Measure Height}
    (hμ : IsStationaryLaw η (S.eps k / R) (S.v k) (ENNReal.ofReal (S.side k / R)) μ)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ' : NoiseSpace (ENNReal.ofReal (S.side k / R)) → Ω' → ℝ}
    (hξ' : IsRegularWhiteNoise _ ξ' P') :
    1 ≤ spread μ ∧ ∀ y ∈ cell (ENNReal.ofReal (S.side k / R)),
      0 ≤ prelimitCovariance η (S.eps k / R) (S.v k) μ P' ξ' 1 y ∧
      prelimitCovariance η (S.eps k / R) (S.v k) μ P' ξ' 1 y ≤
        C (max (Real.log (R / R₀)) 0) * (1 + ‖y‖) ^ (-3 : ℝ) := by
  have hR₀ := length_pos S
  have hε := eps_eq S k
  have hcut : refCutoff (S.v k) = S.eps k / R₀ := by
    rw [hε]
    field_simp
  have hd : refCutoff (S.v k) / (R / R₀) = S.eps k / R := by
    rw [hcut]
    field_simp
  have hl : S.side k / R₀ / (R / R₀) = S.side k / R := by
    field_simp
  have h := hC (S.v k) (R / R₀) (S.side k / R₀) (S.v_pos k) hv
    (by rw [hcut]; exact div_le_div_of_nonneg_right heps hR₀.le)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hside hR₀.le)
  rw [hd, hl] at h
  obtain ⟨h1, -, h2⟩ := h μ hμ Ω' P' ξ' hξ'
  exact ⟨h1, h2⟩

end KPZ.SHF.MeasurementsProof
