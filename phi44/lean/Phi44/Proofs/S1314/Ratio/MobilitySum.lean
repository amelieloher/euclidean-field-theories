module

public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S9.CriticalFlow
import Phi44.Proofs.S1314.MobilityExp.Sum
import Phi44.Proofs.S1314.MobilityExp.Constants

/-!
# Summing the zero-momentum bands for the relative mobility deficit

The derivative identity at line 5331 and the band summation at line 5340
turn the asymptotic squared response into the relative deficit.
-/

open Filter Set
open scoped Topology

namespace Phi44.Proofs.Ratio

/-- The mobility coefficient in (e.ratio2eta) from the squared-response
asymptotic (e.Wfinite). The band sums use the differentiable primitive
`α` and its limit. -/
public theorem mobility_deficit_of_response {a W : ℝ → ℝ} {b : ℕ} (hb : 1 < b)
    {η C Cf ρ : ℝ} (hη : 0 < η) (hCf : 0 ≤ Cf) {g : ℕ → ℝ}
    (hg : ∀ n, 0 < g n) (hgLim : Tendsto g atTop (𝓝 0))
    (hcomp : ∀ m i, g (m + i) ≤ ρ * g m)
    (hsum : Summable fun i => g i ^ 2)
    (htsum : ∀ m, |∑' i, g (m + i) ^ 2 - g m / betaStar b| ≤ Cf * g m ^ 2)
    (hmono : MonotoneOn a (Ioi 0)) (hlim : Tendsto a atTop (𝓝 η⁻¹))
    (hd : ∀ r, 0 < r → DifferentiableAt ℝ a r)
    (hW : ∀ r, W r = r ^ 3 / 2 * deriv a r)
    (hWup : ∀ n : ℕ, ∀ r ∈ Icc ((b : ℝ) ^ n) ((b : ℝ) ^ (n + 1)), W r ≤ (C * g n * r) ^ 2)
    (hBand : ∀ δ > (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ r ∈ Icc ((b : ℝ) ^ n) ((b : ℝ) ^ (n + 1)),
        |W r - (η⁻¹ * cubicIntegral) * (g n * r) ^ 2| ≤ δ * (g n * r) ^ 2) :
    ∀ ε > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ R ∈ Icc ((b : ℝ) ^ m) ((b : ℝ) ^ (m + 1)),
        |1 - η * a R - (Real.log (4 / 3) / (8 * Real.pi ^ 2)) * g m| ≤ ε * g m := by
  intro ε hε
  let β := betaStar b
  let I := η⁻¹ * cubicIntegral
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hb₀ : (0 : ℝ) < b := zero_lt_one.trans hb'
  have hlb : 0 < Real.log (b : ℝ) := Real.log_pos hb'
  have hβ : 0 < β := by dsimp [β, betaStar]; positivity
  have hI : 0 ≤ I := by
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)
    dsimp [I, cubicIntegral]
    positivity
  let δ := ε * β / (4 * η * Real.log (b : ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨k, hk⟩ := hBand δ hδ
  let B := 2 * C ^ 2 * Real.log (b : ℝ) * (2 * k + 1) * ρ ^ 2 +
    2 * Real.log (b : ℝ) * δ * Cf +
    2 * I * Real.log (b : ℝ) * (Cf + (2 * k + 1) * ρ ^ 2)
  have hB : Tendsto (fun m => B * g m) atTop (𝓝 0) := by
    simpa only [mul_zero] using hgLim.const_mul B
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (hB.eventually_lt_const (show 0 < ε / (2 * η) by positivity))
  refine ⟨m₀, fun m hm R hR => ?_⟩
  have hdev (r : ℝ) (hr : 0 < r) : deriv a r = 2 * W r / r ^ 3 := by
    rw [hW r]
    field_simp
  have hup (n : ℕ) (r : ℝ) (hr : r ∈ Icc ((b : ℝ) ^ n) ((b : ℝ) ^ (n + 1))) :
      deriv a r ≤ 2 * C ^ 2 * g n ^ 2 / r := by
    have hr₀ := (pow_pos hb₀ n).trans_le hr.1
    rw [hdev r hr₀]
    calc
      _ ≤ 2 * (C * g n * r) ^ 2 / r ^ 3 :=
        div_le_div_of_nonneg_right (by linarith only [hWup n r hr]) (by positivity)
      _ = _ := by field_simp
  have hlate (n : ℕ) (hn : 2 * k ≤ n) (r : ℝ) (hr : r ∈ Icc ((b : ℝ) ^ n) ((b : ℝ) ^ (n + 1))) :
      2 * (I - δ) * g n ^ 2 / r ≤ deriv a r ∧ deriv a r ≤ 2 * (I + δ) * g n ^ 2 / r := by
    have hr₀ := (pow_pos hb₀ n).trans_le hr.1
    have h := abs_le.mp (hk n (by omega) r hr)
    change -(δ * (g n * r) ^ 2) ≤ W r - I * (g n * r) ^ 2 ∧
      W r - I * (g n * r) ^ 2 ≤ δ * (g n * r) ^ 2 at h
    rw [hdev r hr₀]
    constructor
    · calc
        _ = 2 * ((I - δ) * (g n * r) ^ 2) / r ^ 3 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [h.1]) (by positivity)
    · calc
        _ ≤ 2 * ((I + δ) * (g n * r) ^ 2) / r ^ 3 :=
          div_le_div_of_nonneg_right (by linarith only [h.2]) (by positivity)
        _ = _ := by field_simp
  have he := MobilityExpAux.expansion_sum (m := m) (k := k) (I := I) (η := δ)
    hb' hmono hlim hd hup hlate hsum (htsum m) (hcomp m) hg hR hδ.le hI hCf
  have hconst : 2 * I * Real.log (b : ℝ) / β =
      η⁻¹ * (Real.log (4 / 3) / (8 * Real.pi ^ 2)) := by
    dsimp only [I]
    rw [show 2 * (η⁻¹ * cubicIntegral) * Real.log (b : ℝ) / β =
      η⁻¹ * (2 * cubicIntegral * Real.log (b : ℝ) / betaStar b) by dsimp only [β]; ring,
      ← MobilityExpAux.cstar_eq b hb]
  have hδeq : 2 * Real.log (b : ℝ) * δ / β = ε / (2 * η) := by
    dsimp only [δ]
    field_simp
    ring
  change |η⁻¹ - a R - 2 * I * Real.log (b : ℝ) / β * g m| ≤
    2 * Real.log (b : ℝ) * δ / β * g m + B * g m ^ 2 at he
  rw [hconst, hδeq] at he
  have hreal : |η⁻¹ - a R - η⁻¹ * (Real.log (4 / 3) / (8 * Real.pi ^ 2)) * g m| ≤
      (ε / η) * g m := by
    have hh := mul_le_mul_of_nonneg_right (hm₀ m hm).le (hg m).le
    rw [show ε / η * g m = 2 * (ε / (2 * η) * g m) by ring]
    linarith only [he, hh]
  rw [show 1 - η * a R - (Real.log (4 / 3) / (8 * Real.pi ^ 2)) * g m =
      η * (η⁻¹ - a R - η⁻¹ * (Real.log (4 / 3) / (8 * Real.pi ^ 2)) * g m) by field_simp, abs_mul, abs_of_pos hη]
  exact (mul_le_mul_of_nonneg_left hreal hη.le).trans_eq (by field_simp)

end Phi44.Proofs.Ratio
