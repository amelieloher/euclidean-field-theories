module

public import KPZ.Proofs.Sec10.Stationary.Moments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Ring

/-! Taking moments in the sublinear spatial estimate and the logarithmic
time estimate, Steps 2 and 3 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.StationaryProof

public theorem lp_const_add {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) {f : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) P) :
    MemLp (fun ω => b + f ω) (ENNReal.ofReal p) P ∧
      lpNorm (fun ω => b + f ω) (ENNReal.ofReal p) P ≤ b + lpNorm f (ENNReal.ofReal p) P := by
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hC : lpNorm (fun _ : Ω => b) (ENNReal.ofReal p) P = b := by
    have hP : P.real Set.univ = 1 := by simp [Measure.real]
    rw [lpNorm_const' (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hp)).ne' ENNReal.ofReal_ne_top,
      hP, Real.one_rpow, mul_one, Real.norm_of_nonneg hb]
  refine ⟨(memLp_const b).add hf, ?_⟩
  have h := lpNorm_add_le (memLp_const (μ := P) b) hp' (g := f)
  rwa [hC] at h

public theorem lp_nonneg_smul {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) (f : Ω → ℝ) :
    lpNorm (a • f) p P = a * lpNorm f p P := by
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg ha]

public theorem removal_grid_log {A r C : ℝ} (hA : 1 ≤ A) (hr : 1 ≤ r)
    (hlog : Real.log r ≤ C * A) :
    Real.log (1 + (2 * (⌈r⌉₊ + 1) + 1 : ℝ) ^ 2) ≤ (Real.log 50 + 2 * C) * A := by
  have hceil := Nat.ceil_lt_add_one (zero_le_one.trans hr)
  have he : (2 : ℝ) * (⌈r⌉₊ + 1) + 1 ≤ 7 * r := by linarith
  have he' : (1 : ℝ) + (2 * (⌈r⌉₊ + 1) + 1 : ℝ) ^ 2 ≤ 50 * r ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) * (⌈r⌉₊ + 1) + 1) he 2
    nlinarith only [hsq, one_le_pow₀ hr (n := 2)]
  have h := Real.log_le_log (by positivity) he'
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  have hh := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 50)) hA
  norm_num at h
  nlinarith only [h, hh, hlog]

private theorem cutoff_sublinear {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x θ : ℝ, 0 ≤ x → 0 ≤ θ →
      180 * ((1152 * (1 + x + θ)) ^ (10 / 11 : ℝ) + θ ^ (10 / 9 : ℝ)) ≤
        ε * x + C * (1 + θ ^ (10 / 9 : ℝ)) := by
  let a := (1152 : ℝ) ^ (10 / 11 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hlim := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 11 by norm_num)
  have hev : ∀ᶠ z : ℝ in atTop, z ^ (-(1 / 11) : ℝ) < ε / (180 * a) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  let B := max T 1
  let D := 180 * a * B ^ (10 / 11 : ℝ)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D + 180 + 2 * ε, by linarith, ?_⟩
  intro x θ hx hθ
  let z := 1 + x + θ
  have hz : 1 ≤ z := by dsimp [z]; linarith
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hpow : 180 * a * z ^ (10 / 11 : ℝ) ≤ ε * z + D := by
    by_cases hzB : z ≤ B
    · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hzpos.le hzB (by norm_num))
        (by positivity)).trans (le_add_of_nonneg_left (by positivity))
    · have hsmall := hT z ((le_max_left _ _).trans (le_of_not_ge hzB))
      have h := (lt_div_iff₀ (show 0 < 180 * a by positivity)).1 hsmall
      have he : z ^ (10 / 11 : ℝ) = z ^ (-(1 / 11) : ℝ) * z := by
        calc
          _ = z ^ (-(1 / 11) + 1 : ℝ) := by norm_num
          _ = z ^ (-(1 / 11) : ℝ) * z ^ (1 : ℝ) := Real.rpow_add hzpos _ _
          _ = _ := by rw [Real.rpow_one]
      rw [he]
      nlinarith only [mul_le_mul_of_nonneg_right h.le hzpos.le, hD₀]
  have hθpow : θ ≤ 1 + θ ^ (10 / 9 : ℝ) := by
    by_cases h : θ ≤ 1
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        (show (1 : ℝ) ≤ 10 / 9 by norm_num)
      rw [Real.rpow_one] at hh
      exact hh.trans (le_add_of_nonneg_left (by norm_num))
  rw [Real.mul_rpow (by norm_num : 0 ≤ (1152 : ℝ)) hzpos.le]
  change 180 * (a * z ^ (10 / 11 : ℝ) + θ ^ (10 / 9 : ℝ)) ≤ _
  dsimp only [z] at hpow
  have hθnonneg : 0 ≤ θ ^ (10 / 9 : ℝ) := by positivity
  nlinarith only [hpow, mul_le_mul_of_nonneg_left hθpow hε.le,
    mul_nonneg hD₀ hθnonneg, mul_nonneg hε.le hθnonneg]

public theorem spatial_step_norm {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {p A : ℝ}, 1 ≤ p → 1 ≤ A →
      ∀ {X Θ M : Ω → ℝ} {Y : Ω → ℝ≥0∞},
      (∀ ω, 0 ≤ X ω) → (∀ ω, 0 ≤ Θ ω) →
      MemLp X (ENNReal.ofReal p) P → MemLp Θ (ENNReal.ofReal (p * (10 / 9))) P →
      MemLp M (ENNReal.ofReal p) P → AEMeasurable Y P →
      (∀ᵐ ω ∂P, Y ω ≤ ENNReal.ofReal (180 * A *
          ((1152 * (1 + X ω + Θ ω)) ^ (10 / 11 : ℝ) + Θ ω ^ (10 / 9 : ℝ)) + 6 * M ω + 2)) →
      lpNorm (fun ω => (Y ω).toReal) (ENNReal.ofReal p) P / A ≤
        ε * lpNorm X (ENNReal.ofReal p) P +
        D * (1 + lpNorm Θ (ENNReal.ofReal (p * (10 / 9))) P ^ (10 / 9 : ℝ)) +
        6 * (lpNorm M (ENNReal.ofReal p) P / A) + 2 := by
  obtain ⟨D, hD, hsmall⟩ := cutoff_sublinear hε
  refine ⟨D, hD, ?_⟩
  intro Ω _ P _ p A hp hA X Θ M Y hX hΘ hXm hΘm hMm hYm hpoint
  let p' := ENNReal.ofReal p
  let Q : Ω → ℝ := fun ω => Θ ω ^ (10 / 9 : ℝ)
  let S : Ω → ℝ := fun ω => |M ω| / A
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hp' : 1 ≤ p' := by simpa only [p', ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨hQm, hQn⟩ := lp_power hp₀ (by norm_num : (0 : ℝ) < 10 / 9) hΘ hΘm
  have hSm : MemLp S p' P := by
    have he : S = A⁻¹ • (fun ω => |M ω|) := by funext ω; simp [S, div_eq_mul_inv, mul_comm]
    rw [he]
    exact hMm.abs.const_smul _
  have hSn : lpNorm S p' P = lpNorm M p' P / A := by
    have he : S = A⁻¹ • (fun ω => |M ω|) := by funext ω; simp [S, div_eq_mul_inv, mul_comm]
    rw [he, lp_nonneg_smul (inv_nonneg.mpr hA₀.le), lpNorm_fun_abs hMm.aestronglyMeasurable, div_eq_inv_mul]
  let W₀ : Ω → ℝ := ε • X
  let W₁ : Ω → ℝ := D • (fun ω => 1 + Q ω)
  let W₂ : Ω → ℝ := (6 : ℝ) • S
  let W := (W₀ + W₁ + W₂) + fun _ => 2
  have h₀ : MemLp W₀ p' P := hXm.const_smul _
  have h₁ : MemLp W₁ p' P := ((lp_const_add hp (by norm_num : (0 : ℝ) ≤ 1) hQm).1).const_smul _
  have h₂ : MemLp W₂ p' P := hSm.const_smul (6 : ℝ)
  have hWm : MemLp W p' P := ((h₀.add h₁).add h₂).add (memLp_const _)
  have hW (ω : Ω) : 0 ≤ W ω := by
    dsimp only [W, W₀, W₁, W₂, Q, S, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hxx := hX ω
    have htt := hΘ ω
    positivity
  have hpt : ∀ᵐ ω ∂P, |(Y ω).toReal / A| ≤ W ω := by
    filter_upwards [hpoint] with ω hω
    have habs : M ω ≤ |M ω| := le_abs_self _
    have h := mul_le_mul_of_nonneg_left (hsmall (X ω) (Θ ω) (hX ω) (hΘ ω)) hA₀.le
    have hd : A * S ω = |M ω| := by dsimp only [S]; rw [mul_div_cancel₀ _ hA₀.ne']
    have huv : 180 * A * ((1152 * (1 + X ω + Θ ω)) ^ (10 / 11 : ℝ) + Θ ω ^ (10 / 9 : ℝ)) +
        6 * M ω + 2 ≤ A * W ω := by
      dsimp only [W, W₀, W₁, W₂, Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith only [h, hd, habs, hA]
    have hle := hω.trans (ENNReal.ofReal_le_ofReal huv)
    rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hA₀.le), div_le_iff₀ hA₀, mul_comm]
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (mul_nonneg hA₀.le (hW ω))] at ht
  have hY := (real_lp_domination (hYm.ennreal_toReal.div_const A) hWm hpt).2
  have he : (fun ω => (Y ω).toReal / A) = A⁻¹ • (fun ω => (Y ω).toReal) := by
    funext ω
    simp [div_eq_mul_inv, mul_comm]
  rw [he, lp_nonneg_smul (inv_nonneg.mpr hA₀.le), ← div_eq_inv_mul] at hY
  have hC : lpNorm (fun _ : Ω => (2 : ℝ)) p' P = 2 := by
    have hP : P.real Set.univ = 1 := by simp [Measure.real]
    rw [lpNorm_const' (ENNReal.ofReal_pos.2 hp₀).ne' ENNReal.ofReal_ne_top, hP, Real.one_rpow, mul_one]
    norm_num
  have hbound := calc
    lpNorm W p' P ≤ lpNorm (W₀ + W₁ + W₂) p' P + 2 := by
      dsimp only [W]
      simpa only [hC] using lpNorm_add_le ((h₀.add h₁).add h₂) hp' (g := fun _ => 2)
    _ ≤ lpNorm (W₀ + W₁) p' P + lpNorm W₂ p' P + 2 :=
      add_le_add_left (lpNorm_add_le (h₀.add h₁) hp' (g := W₂)) _
    _ ≤ lpNorm W₀ p' P + lpNorm W₁ p' P + lpNorm W₂ p' P + 2 :=
      add_le_add_left (add_le_add_left (lpNorm_add_le h₀ hp' (g := W₁)) _) _
  refine hY.trans (hbound.trans ?_)
  dsimp only [W₀, W₁, W₂]
  rw [lp_nonneg_smul hε.le, lp_nonneg_smul hD.le,
    lp_nonneg_smul (by norm_num : (0 : ℝ) ≤ 6), hSn]
  have hh := (lp_const_add hp (by norm_num : (0 : ℝ) ≤ 1) hQm).2
  change lpNorm (fun ω => 1 + Q ω) p' P ≤ 1 + lpNorm Q p' P at hh
  change lpNorm Q p' P = _ at hQn
  rw [hQn] at hh
  linarith only [mul_le_mul_of_nonneg_left hh hD.le]

end KPZ.StationaryProof
