module

public import Phi44Eps.Statements.S1314.Magnetisation
import Phi44Eps.Proofs.Foundations.Pressure.Main
import Phi44Eps.Proofs.S1314.LeeYang.Main
import Phi44Eps.Proofs.S1314.Magnetisation.Cubic
import Phi44Eps.Proofs.S1314.PressureComparison.Conjugate
import Phi44Eps.Proofs.S1314.PressureComparison.Profile
import Phi44Eps.Proofs.S1314.PressureComparison.Sandwich
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Series.Shape

/-!
# Lemma 13.2: comparison of the pressures

Target `pressureComparison : Phi44Eps.PressureComparison.Stmt`; paper `paper/phi44eps.tex`, lines 4700–4785.

`Profile.lean` gives the bounds of `f' = m` in units of `R`, `Sandwich.lean` the two inequalities between the pressures with and without cutoff, and `Conjugate.lean` the assertions on `ψ`. Here the
inequalities are written in units of `R`, the upper one is extended to `k = 0` by continuity, and the constants are chosen. They depend on `C_w` only through the constant of e.magn.cubic,
since `χ̄_R = y_R/d₁` lies between absolute constants.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace PressureComparison

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- `R³(p(λ,h) - p_R(λ,0))`, the pressure without cutoff in units of `R` (line 4751). -/
private noncomputable def freeGain (ε : ℝ) (g : ℝ≥0∞) (lam R k : ℝ) : ℝ := R ^ 3 * (pressure ε g lam 0 (fieldAtLength ε R k) - pressure ε g lam (cutKernel ε R) 0)

/-- The energy and the source in units of `R`. -/
private theorem unit_terms (hR : 0 < R) (M k k' : ℝ) :
    R ^ 3 * (cutMass ε R / 2 * M ^ 2 + (fieldAtLength ε R k - fieldAtLength ε R k') * M) =
      cutMass ε 1 / 2 * (R ^ ((3 - alphaExp ε) / 2) * M) ^ 2 + (k - k') * (R ^ ((3 - alphaExp ε) / 2) * M) := by
  have h1 := unit_mass ε hR
  have h2 := unit_field ε hR
  unfold fieldAtLength
  linear_combination M ^ 2 / 2 * h1 + (k - k') * M * h2

private theorem gain_lower (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {k k' : ℝ} (hk : 0 ≤ k) (hk' : 0 < k') :
    pressureGain ε g lam R k' + cutMass ε 1 / 2 * (R ^ ((3 - alphaExp ε) / 2) * magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k')) ^ 2 +
      (k - k') * (R ^ ((3 - alphaExp ε) / 2) * magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k')) ≤ freeGain ε g lam R k := by
  have h1 := mul_le_mul_of_nonneg_left (pressure_lower hε hgb hR (fieldAtLength_nonneg ε hR hk) (fieldAtLength_pos ε hR hk')) (pow_pos hR 3).le
  have h2 := unit_terms (ε := ε) hR (magnetisation ε g lam (cutKernel ε R) (fieldAtLength ε R k')) k k'
  unfold pressureGain freeGain
  linarith

/-- The upper bound for `k > 0`. -/
private theorem gain_upper {C : ℝ} (hR : 0 < R) {k k' : ℝ} (hk : 0 < k)
    (h : pressure ε g lam 0 (fieldAtLength ε R k) ≤ pressure ε g lam (cutKernel ε R) (fieldAtLength ε R k') + cutMass ε R / 2 * magnetisation ε g lam 0 (fieldAtLength ε R k) ^ 2 +
      (fieldAtLength ε R k - fieldAtLength ε R k') * magnetisation ε g lam 0 (fieldAtLength ε R k) + C / R ^ 3) :
    freeGain ε g lam R k ≤ pressureGain ε g lam R k' + cutMass ε 1 / 2 * scaledMagnetisation ε g lam R k ^ 2 + (k - k') * scaledMagnetisation ε g lam R k + C := by
  have h1 := mul_le_mul_of_nonneg_left h (pow_pos hR 3).le
  have h2 := unit_terms (ε := ε) hR (magnetisation ε g lam 0 (fieldAtLength ε R k)) k k'
  have h3 : R ^ 3 * (C / R ^ 3) = C := mul_div_cancel₀ _ (pow_pos hR 3).ne'
  have e : scaledMagnetisation ε g lam R k = R ^ ((3 - alphaExp ε) / 2) * magnetisation ε g lam 0 (fieldAtLength ε R k) := by
    rw [scaledMagnetisation, ite_eq_right hk.ne']
  rw [e]
  unfold pressureGain freeGain
  linarith

/-- The upper bound extends to `k = 0` by continuity (line 4784). -/
private theorem gain_upper_zero {C : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) {k' : ℝ}
    (h : ∀ k, 0 < k → freeGain ε g lam R k ≤ pressureGain ε g lam R k' + cutMass ε 1 / 2 * scaledMagnetisation ε g lam R k ^ 2 + (k - k') * scaledMagnetisation ε g lam R k + C) :
    freeGain ε g lam R 0 ≤ pressureGain ε g lam R k' + cutMass ε 1 / 2 * scaledMagnetisation ε g lam R 0 ^ 2 + (0 - k') * scaledMagnetisation ε g lam R 0 + C := by
  have hfield : Tendsto (fieldAtLength ε R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous (fieldAtLength ε R) := continuous_const.mul continuous_id
      simpa [fieldAtLength] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk using fieldAtLength_pos ε hR hk
  have hw : Tendsto (scaledMagnetisation ε g lam R) (𝓝[>] 0) (𝓝 (scaledMagnetisation ε g lam R 0)) := by
    have h1 := ((spontaneousMagnetisationExists ε g lam hε.1 hε.2 hgb.1 fun ht => neg_pos.1 (hgb.2 ht)).2.2.comp hfield).const_mul (R ^ ((3 - alphaExp ε) / 2))
    rw [scaledMagnetisation, ite_eq_left rfl]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [scaledMagnetisation, ite_eq_right (ne_of_gt hk)]
    rfl
  have hp : Tendsto (freeGain ε g lam R) (𝓝[>] 0) (𝓝 (freeGain ε g lam R 0)) := by
    have h1 := (magnetisationDerivative ε hε.1 hε.2 g lam hgb ⊤ ENNReal.zero_lt_top).1
    have e : cutKernelTop ε ⊤ = 0 := by simp [cutKernelTop]
    rw [e] at h1
    have h2 := ((h1 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).comp hfield
    have e0 : fieldAtLength ε R 0 = 0 := mul_zero _
    unfold freeGain
    rw [e0]
    exact (h2.sub_const _).const_mul _
  have hk : Tendsto (fun k : ℝ => k - k') (𝓝[>] 0) (𝓝 (0 - k')) := ((continuous_id.sub continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hp (((tendsto_const_nhds.add ((hw.pow 2).const_mul _)).add (hk.mul hw)).add_const C) ?_
  filter_upwards [self_mem_nhdsWithin] with k hk using h k hk

end PressureComparison

open _root_.Phi44Eps.Proofs.PressureComparison

/-- **Lemma 13.2** (`l.magn.jensen`, line 4701). -/
theorem pressureComparison : Phi44Eps.PressureComparison.Stmt := by
  obtain ⟨m₀, hm₀, Γ, hΓ, hG⟩ := KernelBounds.exists_Gamma_bounds
  obtain ⟨C₁, hC₁, hup⟩ := exists_pressure_upper
  filter_upwards [uniformFieldMagnetisationCubic] with Cw hCw
  obtain ⟨C, hC⟩ := hCw
  set C₂ : ℝ := |C| * (2 * Γ) / (6 * (m₀ / 2) ^ 6) + 8 * (2 * Γ) + C₁ with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set c : ℝ := min 1 (1 / (8 * C₂)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hcC : C₂ * c ^ 2 ≤ 1 / 8 := by
    have h1 : c ^ 2 ≤ 1 / (8 * C₂) := by
      calc c ^ 2 = c * c := sq c
        _ ≤ 1 * (1 / (8 * C₂)) := mul_le_mul (min_le_left _ _) (min_le_right _ _) hc0.le zero_le_one
        _ = _ := one_mul _
    calc C₂ * c ^ 2 ≤ C₂ * (1 / (8 * C₂)) := mul_le_mul_of_nonneg_left h1 hC₂0.le
      _ = 1 / 8 := by field_simp
  refine ⟨c, C₂, hc0, (hC.and (magnetisationWidth Cw one_pos one_pos)).mono ?_⟩
  rintro K - ⟨hcubic, -, hδ, -, -⟩ ε hε0 hε1 g lam R hgb hR hw
  have hε : ε ∈ Icc (0 : ℝ) (1 / 5) := ⟨hε0, hε1.trans (by norm_num)⟩
  have hp : IsFlowParam ε g lam := ⟨hε0, hε1, hgb⟩
  have hg0 : 0 ≤ runningCoupling ε g lam R := (runningEquations ε g lam R hp hR hw.chi_lt_top).1.coupling_pos.le
  -- the scaled susceptibility lies between absolute constants
  obtain ⟨hΓ1, hΓ2⟩ := hG (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith only [hε0, hε1])
  have hd : 0 < cutMass ε 1 := by
    rw [cutMass, Real.one_rpow]
    exact one_div_pos.2 (hm₀.trans_le hΓ1)
  have hXeq : scaledChi ε g lam R = Real.Gamma (1 - alphaExp ε / 2) * runningMass ε g lam R := by
    rw [runningMass_eq_mul_scaledChi, cutMass, Real.one_rpow, one_div, mul_inv_cancel_left₀ (hm₀.trans_le hΓ1).ne']
  have hδ' : K.δ ≤ 1 / 400 := hδ.trans (min_le_right _ _)
  have hy1 : 1 / 2 ≤ runningMass ε g lam R := by linarith [(abs_le.1 hw.mass).1]
  have hy2 : runningMass ε g lam R ≤ 2 := by linarith [(abs_le.1 hw.mass).2]
  have hX1 : m₀ / 2 ≤ scaledChi ε g lam R := by
    rw [hXeq, div_eq_mul_one_div]
    exact mul_le_mul hΓ1 hy1 (by norm_num) (hm₀.le.trans hΓ1)
  have hX2 : scaledChi ε g lam R ≤ 2 * Γ := by
    rw [hXeq, mul_comm 2 Γ]
    exact mul_le_mul hΓ2 hy2 (by linarith) hΓ.le
  have hX : 0 < scaledChi ε g lam R := (half_pos hm₀).trans_le hX1
  -- the bounds of `f'` with `|C|`
  have H := gainProfile (C := |C|) hε hgb hR hX hg0 fun k hk => by
    obtain ⟨-, h1, h2⟩ := hcubic ε hε0 hε1 g lam R k hgb hR hw hk
    refine ⟨h1, h2.trans ?_⟩
    gcongr
    exact le_abs_self C
  have hupper (k k' : ℝ) (hk : 0 < k) (hk' : 0 ≤ k') := gain_upper hR hk
    (hup ε hε g lam R hgb hR (fieldAtLength ε R k) (fieldAtLength ε R k') (fieldAtLength_pos ε hR hk) (fieldAtLength_nonneg ε hR hk'))
  refine comparison H (massExcess_eq hd.ne') (F := freeGain ε g lam R) (v := scaledMagnetisation ε g lam R) (C₁ := C₁) (fun k k' hk hk' => gain_lower hε hgb hR hk hk')
    (fun k k' hk hk' => ?_) hc0 ?_ ?_ hcC ?_
  · rcases hk.eq_or_lt with rfl | hk
    · exact gain_upper_zero hε hgb hR fun k hk => hupper k k' hk hk'
    · exact hupper k k' hk hk'
  · calc |C| * scaledChi ε g lam R / (6 * scaledChi ε g lam R ^ 6) ≤ |C| * (2 * Γ) / (6 * (m₀ / 2) ^ 6) := by gcongr
      _ ≤ C₂ := by
        have : 0 ≤ 8 * (2 * Γ) := by positivity
        rw [hC₂]
        linarith
  · have : 0 ≤ |C| * (2 * Γ) / (6 * (m₀ / 2) ^ 6) := by positivity
    rw [hC₂]
    linarith
  · have h1 : 0 ≤ |C| * (2 * Γ) / (6 * (m₀ / 2) ^ 6) := by positivity
    have h2 : 0 ≤ 8 * (2 * Γ) := by positivity
    rw [hC₂]
    linarith

end Phi44Eps.Proofs
