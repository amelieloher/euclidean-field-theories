module

public import KPZ.Statements.SHF.Coupling
import KPZ.Proofs.SHF.Coupling.Expansion
import KPZ.Proofs.DiskProblem.Neumann
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Lemma 5.1 of the SHF paper: the running coupling in the critical window

Source: `paper-shf/sections/05-coupling.tex:15-36` (Lemma 5.1, `l.u`, and its proof).

* `KPZ.SHF.runningCoupling_partExpansion`: (i) `u_ε = v - (I_ρ/2π) v² + O(v³)`
  (`RunningCoupling.partExpansion.Stmt`), with `C = 2‖ρ̃‖² + 1` and `v₀ = (8(1 + ‖ρ̃‖))⁻¹`,
  from `KPZ.SHF.Coupling.abs_cutoffFlux_sub_le` and `secondCoeff_eq`.
* `KPZ.SHF.runningCoupling_partLimit`: (ii) along `v_k → 0`, `ε_k = e^{-2π/v_k}`,
  `1/u^{(k)}_R = (1/u_{ε_k} - 1/v_k) + (2π)⁻¹ log(1/R) → (I_ρ - log R)/(2π) > 0`
  (`RunningCoupling.partLimit.Stmt`).
-/

open Filter Topology KPZ.DiskProblem KPZ.SHF.Coupling

namespace KPZ.SHF

private theorem small_coupling (η : Mollifier) {v : ℝ}
    (hv₀ : 0 ≤ v) (hv : v ≤ (8 * (1 + ‖potentialProfile η‖))⁻¹) :
    ‖v‖ * ‖potentialProfile η‖ < 1 / 4 := by
  let M := ‖potentialProfile η‖
  have hM : 0 ≤ M := norm_nonneg _
  have hB : 0 < 8 * (1 + M) := by positivity
  have ht : v * (8 * (1 + M)) ≤ 1 :=
    (le_div_iff₀ hB).mp (by simpa only [one_div] using hv)
  rw [Real.norm_of_nonneg hv₀]
  change v * M < 1 / 4
  linarith only [ht, hv₀]

/-- **Lemma 5.1(i)** (`05-coupling.tex:21`, proof `05-coupling.tex:26-30`):
`u_ε = v - (I_ρ/2π) v² + O(v³)` as `v → 0`. -/
public theorem runningCoupling_partExpansion : RunningCoupling.partExpansion.Stmt := by
  intro η
  let M := ‖potentialProfile η‖
  refine ⟨2 * M ^ 2 + 1, (8 * (1 + M))⁻¹, by positivity, by positivity, fun v hv hv₀ => ?_⟩
  have hs := small_coupling η hv.le hv₀
  have hhalf : ‖scaledProfileOperator (potentialProfile η) v‖ ≤ 1 / 2 :=
    (norm_scaledProfileOperator_le _ v).trans (hs.le.trans (by norm_num))
  rw [cutoffCoupling_eq_cutoffFlux η hs]
  have h := abs_cutoffFlux_sub_le η hhalf
  rw [secondCoeff_eq, abs_of_pos hv] at h
  have he : v - interactionLog η / (2 * Real.pi) * v ^ 2 =
      v + v ^ 2 * -(interactionLog η / (2 * Real.pi)) := by ring
  rw [he]
  refine h.trans ?_
  have hv3 : 0 ≤ v ^ 3 := by positivity
  change 2 * v ^ 3 * M ^ 2 ≤ (2 * M ^ 2 + 1) * v ^ 3
  nlinarith only [hv3]

/-- Along `v_k → 0`, `1/u_{ε_k} - 1/v_k → I_ρ/(2π)` (`05-coupling.tex:33`). -/
private theorem tendsto_inv_sub_inv (η : Mollifier) (v : ℕ → ℝ) (hv : ∀ k, 0 < v k)
    (hlim : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun k => 1 / cutoffCoupling η (v k) - 1 / v k) atTop
      (𝓝 (interactionLog η / (2 * Real.pi))) := by
  obtain ⟨C, v₀, hC, hv₀, hexp⟩ := runningCoupling_partExpansion η
  set a := interactionLog η / (2 * Real.pi)
  let u : ℕ → ℝ := fun k => cutoffCoupling η (v k)
  have hsmall : ∀ᶠ k in atTop, v k ≤ v₀ :=
    hlim.eventually (Iic_mem_nhds hv₀)
  have hb : ∀ᶠ k in atTop, |u k - (v k - a * v k ^ 2)| ≤ C * v k ^ 3 :=
    hsmall.mono fun k hk => hexp (v k) (hv k) hk
  -- `(v - u)/v² → a`
  have h₁ : Tendsto (fun k => (v k - u k) / v k ^ 2) atTop (𝓝 a) := by
    have hz : Tendsto (fun k => (v k - u k) / v k ^ 2 - a) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (hb.mono fun k hk => ?_) (by simpa using hlim.const_mul C)
      have hvk := hv k
      have he : (v k - u k) / v k ^ 2 - a = -(u k - (v k - a * v k ^ 2)) / v k ^ 2 := by
        field_simp
        ring
      have hv2 : (0 : ℝ) < v k ^ 2 := by positivity
      rw [he, norm_div, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hv2,
        div_le_iff₀ hv2]
      calc |u k - (v k - a * v k ^ 2)| ≤ C * v k ^ 3 := hk
        _ = C * v k * v k ^ 2 := by ring
    simpa using hz.add_const a
  -- `u/v → 1`
  have h₂ : Tendsto (fun k => u k / v k) atTop (𝓝 1) := by
    have hz : Tendsto (fun k => u k / v k - 1) atTop (𝓝 0) := by
      have hlim' : Tendsto (fun k => |a| * v k + C * v k ^ 2) atTop (𝓝 0) := by
        simpa using (hlim.const_mul |a|).add ((hlim.pow 2).const_mul C)
      refine squeeze_zero_norm' (hb.mono fun k hk => ?_) hlim'
      have hvk := hv k
      have he : u k / v k - 1 = ((u k - (v k - a * v k ^ 2)) - a * v k ^ 2) / v k := by
        field_simp
        ring
      rw [he, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hvk,
        div_le_iff₀ hvk]
      calc |u k - (v k - a * v k ^ 2) - a * v k ^ 2|
          ≤ |u k - (v k - a * v k ^ 2)| + |a * v k ^ 2| := abs_sub _ _
        _ ≤ C * v k ^ 3 + |a| * v k ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ v k ^ 2)]
          exact add_le_add hk le_rfl
        _ = (|a| * v k + C * v k ^ 2) * v k := by ring
    simpa using hz.add_const 1
  have hpos : ∀ᶠ k in atTop, 0 < u k / v k := h₂.eventually (lt_mem_nhds one_pos)
  have h₃ := h₁.div h₂ one_ne_zero
  rw [div_one] at h₃
  refine h₃.congr' (hpos.mono fun k hk => ?_)
  have hvk := (hv k).ne'
  have huk : u k ≠ 0 := fun h => by simp [h] at hk
  change (v k - u k) / v k ^ 2 / (u k / v k) = 1 / u k - 1 / v k
  field_simp

/-- **Lemma 5.1(ii)** (`05-coupling.tex:22-24`, proof `05-coupling.tex:32-35`): for strengths
`v_k → 0`, `ε_k = e^{-2π/v_k}` and `0 < R < e^{I_ρ}`, the running coupling `u^{(k)}_R` is positive
for large `k` and tends to `2π/log(e^{I_ρ}/R)`. -/
public theorem runningCoupling_partLimit : RunningCoupling.partLimit.Stmt := by
  intro η v hv hlim R hR hRI
  set I := interactionLog η
  let L : ℝ := I / (2 * Real.pi) - (2 * Real.pi)⁻¹ * Real.log R
  have hlogR : Real.log R < I := by
    simpa only [Real.log_exp] using Real.log_lt_log hR hRI
  have hL : 0 < L := by
    have : L = (I - Real.log R) / (2 * Real.pi) := by ring
    rw [this]
    exact div_pos (by linarith only [hlogR]) (by positivity)
  have hform (k : ℕ) : Weak.runningCoupling η (v k) (refCutoff (v k)) R =
      ((1 / cutoffCoupling η (v k) - 1 / v k) - (2 * Real.pi)⁻¹ * Real.log R)⁻¹ := by
    have hvk := (hv k).ne'
    rw [Weak.runningCoupling, refCutoff, Real.log_div hR.ne' (Real.exp_pos _).ne', Real.log_exp]
    congr 1
    field_simp
    ring
  have hin : Tendsto (fun k => (1 / cutoffCoupling η (v k) - 1 / v k) -
      (2 * Real.pi)⁻¹ * Real.log R) atTop (𝓝 L) :=
    (tendsto_inv_sub_inv η v hv hlim).sub_const _
  simp_rw [hform]
  refine ⟨(hin.eventually (lt_mem_nhds hL)).mono fun k hk => inv_pos.mpr hk, ?_⟩
  have hlim' := hin.inv₀ hL.ne'
  convert hlim' using 2
  rw [Real.log_div (Real.exp_pos _).ne' hR.ne', Real.log_exp]
  have : L = (I - Real.log R) / (2 * Real.pi) := by ring
  rw [this, inv_div]

end KPZ.SHF
