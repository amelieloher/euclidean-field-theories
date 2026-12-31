module

public import KPZ.Proofs.Sec11.Kernels.Moments
public import KPZ.Proofs.Sec11.Kernels.GridFamily
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Common cut times for comparing neighboring time intervals. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.KernelEstimates

variable {Cw : ℝ} {η : Mollifier}

public theorem duration_weight {β d D : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hd : 0 < d)
    (hD : 1 ≤ D) (hdD : d ≤ D) : d ^ β ≤ D :=
  (Real.rpow_le_rpow hd.le hdD hβ).trans
    ((Real.rpow_le_rpow_of_exponent_le hD hβ').trans_eq (Real.rpow_one D))

public theorem short_duration_weight {δ d ρ : ℝ} (hδ : 0 ≤ δ) (hδ' : 3 * δ / 4 ≤ 1)
    (hd : 0 ≤ d) (hρ : 0 < ρ) (hdρ : d ≤ 2 * ρ ^ (1 / 3 : ℝ)) :
    d ^ (3 * δ / 4) ≤ 2 * ρ ^ (δ / 4) := by
  have hh : 0 ≤ 3 * δ / 4 := by positivity
  calc
    _ ≤ (2 * ρ ^ (1 / 3 : ℝ)) ^ (3 * δ / 4) := Real.rpow_le_rpow hd hdρ hh
    _ = (2 : ℝ) ^ (3 * δ / 4) * ρ ^ (δ / 4) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ').trans_eq
        (Real.rpow_one 2)) (Real.rpow_nonneg hρ.le _)

public theorem time_pair_distance {s t s' t' ρ : ℝ}
    (h : |s - s'| + |t - t'| ≤ ρ) :
    (∀ a ∈ ({s, s'} : Finset ℝ), ∀ b ∈ ({s, s'} : Finset ℝ), |a - b| ≤ ρ) ∧
    (∀ a ∈ ({t, t'} : Finset ℝ), ∀ b ∈ ({t, t'} : Finset ℝ), |a - b| ≤ ρ) := by
  classical
  have hp : 0 ≤ ρ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans h
  have hs : |s - s'| ≤ ρ := by linarith [abs_nonneg (t - t')]
  have ht : |t - t'| ≤ ρ := by linarith [abs_nonneg (s - s')]
  have hh (r r' : ℝ) (hr : |r - r'| ≤ ρ) (a b : ℝ)
      (ha : a ∈ ({r, r'} : Finset ℝ)) (hb : b ∈ ({r, r'} : Finset ℝ)) : |a - b| ≤ ρ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · simpa only [sub_self, abs_zero] using hp
    · exact hr
    · rwa [abs_sub_comm]
    · simpa only [sub_self, abs_zero] using hp
  exact ⟨fun a ha b hb => hh s s' hs a b ha hb, fun a ha b hb => hh t t' ht a b ha hb⟩

@[expose] public noncomputable def cutStart (s s' ρ : ℝ) : ℝ := max s s' + ρ ^ (1 / 3 : ℝ)
@[expose] public noncomputable def cutEnd (t t' ρ : ℝ) : ℝ := min t t' - ρ ^ (1 / 3 : ℝ)

/-- The two short durations and the ordering of the common cuts. -/
public theorem time_cut_bounds {ε s t s' t' ρ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hst : ε ≤ t - s) (hρ : 0 < ρ)
    (hρs : ρ ≤ (ε / 8) ^ 3) (hd : |s - s'| + |t - t'| ≤ ρ) :
    let σ := ρ ^ (1 / 3 : ℝ)
    let u := cutStart s s' ρ
    let v := cutEnd t t' ρ
    u < v ∧
    (∀ a ∈ ({s, s'} : Finset ℝ), σ ≤ u - a ∧ u - a ≤ 2 * σ) ∧
    (∀ b ∈ ({t, t'} : Finset ℝ), σ ≤ b - v ∧ b - v ≤ 2 * σ) := by
  classical
  let σ := ρ ^ (1 / 3 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hρ _
  have hσ' : σ ≤ ε / 8 := by
    refine (Real.rpow_le_rpow hρ.le hρs (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have he : σ ^ 3 = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  have hσ1 : σ ≤ 1 := by linarith
  have hm : ρ ≤ σ := by
    rw [← he]
    nlinarith [mul_nonneg hσ.le (mul_nonneg hσ.le (sub_nonneg.2 hσ1)),
      mul_nonneg hσ.le (sub_nonneg.2 hσ1)]
  have hs := abs_le.1 (show |s - s'| ≤ ρ by linarith [abs_nonneg (t - t')])
  have ht := abs_le.1 (show |t - t'| ≤ ρ by linarith [abs_nonneg (s - s')])
  have hmax : max s s' ≤ s + ρ := max_le (by linarith) (by linarith [hs.1])
  have hmin : t - ρ ≤ min t t' := le_min (by linarith) (by linarith [ht.2])
  refine ⟨?_, ?_, ?_⟩
  · change max s s' + σ < min t t' - σ
    linarith only [hmax, hmin, hst, hσ', hm, hε]
  · intro a ha
    rcases Finset.mem_insert.1 ha with he | hr
    · rw [he]
      change σ ≤ max s s' + σ - s ∧ max s s' + σ - s ≤ 2 * σ
      exact ⟨by linarith [le_max_left s s'], by linarith⟩
    · rw [Finset.mem_singleton.1 hr]
      change σ ≤ max s s' + σ - s' ∧ max s s' + σ - s' ≤ 2 * σ
      have hh : max s s' ≤ s' + ρ := max_le (by linarith [hs.2]) (by linarith)
      exact ⟨by linarith [le_max_right s s'], by linarith⟩
  · intro b hb
    rcases Finset.mem_insert.1 hb with he | hr
    · rw [he]
      change σ ≤ t - (min t t' - σ) ∧ t - (min t t' - σ) ≤ 2 * σ
      exact ⟨by linarith [min_le_left t t'], by linarith⟩
    · rw [Finset.mem_singleton.1 hr]
      change σ ≤ t' - (min t t' - σ) ∧ t' - (min t t' - σ) ≤ 2 * σ
      have hh : t' - ρ ≤ min t t' := le_min (by linarith [ht.1]) (by linarith)
      exact ⟨by linarith [min_le_right t t'], by linarith⟩

public theorem landscape_crude {W : KernelScale Cw} {s t ε M D V α : ℝ}
    (hε : 0 < ε) (hst : ε / 2 ≤ t - s) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hV : 1 ≤ V) (hα : α ≤ 1) {ω : W.Ω} {x y : Plane}
    (hx : ‖x‖ < M) (hy : ‖y‖ < M)
    (hg : weightedGain α (fun x y => W.gain η s t x y ω) ≤ ENNReal.ofReal (D * V)) :
    |W.landscape η s t x y ω| ≤ (3 * D + 4 / ε) * M ^ 2 * V := by
  have hV0 := zero_lt_one.trans_le hV
  have hM0 := zero_lt_one.trans_le hM
  have hg' := (weighted_pointwise (mul_nonneg hD hV0.le) hg x y).trans
    (mul_le_mul_of_nonneg_left (linear_weight hα x y) (mul_nonneg hD hV0.le))
  have hd : ‖x - y‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith)
  have hdt : 0 < 2 * (t - s) := by linarith
  have hquad : ‖x - y‖ ^ 2 / (2 * (t - s)) ≤ 4 * M ^ 2 / ε := by
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd _) hdt.le).trans ?_
    rw [mul_pow]
    norm_num
    exact div_le_div_of_nonneg_left (by positivity) hε (by linarith)
  have hm2 : M ≤ M ^ 2 := by nlinarith [mul_nonneg hM0.le (sub_nonneg.2 hM)]
  have hterm : D * V * (1 + ‖x‖ + ‖y‖) ≤ 3 * D * M ^ 2 * V := by
    calc
      _ ≤ D * V * (3 * M ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hx, hy, hm2, hM]) (by positivity)
      _ = _ := by ring
  have hpc := hquad.trans (le_mul_of_one_le_right (by positivity) hV)
  have H := abs_sub (W.gain η s t x y ω) (‖x - y‖ ^ 2 / (2 * (t - s)))
  rw [KernelScale.gain, add_sub_cancel_right,
    abs_of_nonneg (div_nonneg (sq_nonneg _) hdt.le)] at H
  refine H.trans (add_le_add (hg'.trans hterm) hpc) |>.trans_eq ?_
  ring

end KPZ.KernelEstimates
