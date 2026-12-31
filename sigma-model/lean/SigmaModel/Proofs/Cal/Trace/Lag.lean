module

public import SigmaModel.Statements.Cal.Cancel
public import SigmaModel.Proofs.Cal.Cancel.Estimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strengths across the logarithmic lag in CalTrace, P2:L5143–5147,L5157

The lag fits in every sufficiently deep tower at fixed terminal strength.
-/

public section

namespace SigmaModel.CalTrace

open Filter Compact Stiff Cal
open scoped Topology

noncomputable section

/-- Over a logarithmic lag the noise, even summed over the lag, tends to zero. -/
theorem tendsto_lag_noise (Dlag : ℝ) :
    Tendsto (fun b : ℝ => (1 + (Dlag * Real.log b + 1)) * spinNoise b) atTop (𝓝 0) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hinv := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have ht : Tendsto (fun b : ℝ => 2*b^(-(1/2 : ℝ)) + Dlag*(Real.log b / b^(1/2 : ℝ)))
      atTop (𝓝 0) := by simpa only [mul_zero, add_zero] using
    (hinv.const_mul 2).add (hlog.const_mul Dlag)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  simp only [spinNoise, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hb.le]
  ring

/-- Bound the size of the coarse blocks in terms of the strength at the fine level. -/
theorem block_size_le {b Dlag : ℝ} (hb : 1 ≤ b) (hDlag : 0 ≤ Dlag) {L : ℕ} (hL : 2 ≤ L) :
    (L : ℝ) ^ ⌈Dlag * Real.log b⌉₊ ≤ L * b ^ (Dlag * Real.log L) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hc := (Nat.ceil_lt_add_one (mul_nonneg hDlag (Real.log_nonneg hb))).le
  rw [← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le hL' hc).trans_eq ?_
  rw [Real.rpow_add (zero_lt_one.trans_le hL'), Real.rpow_one, mul_comm]
  congr 1
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hL'), Real.rpow_def_of_pos hb']
  ring_nf

theorem separation_from_lag {b Dlag : ℝ} (hb : 4 ≤ b) (hDlag : 0 ≤ Dlag)
    {L dFine dCoarse : ℕ} (hL : 2 ≤ L) (hLb : (L : ℝ) ≤ b)
    (hDist : dFine ≤ L ^ ⌈Dlag * Real.log b⌉₊ * (dCoarse + 2))
    (hsep : b ^ (Dlag * Real.log L + 4) ≤ dFine) : b ≤ dCoarse := by
  have hb1 : 1 ≤ b := by linarith
  have hp := Real.rpow_pos_of_pos (by linarith : 0 < b) (Dlag * Real.log L)
  have hf : (dFine : ℝ) ≤ (L : ℝ) ^ ⌈Dlag * Real.log b⌉₊ * ((dCoarse : ℝ) + 2) := by
    exact_mod_cast hDist
  have he := (hsep.trans hf).trans (mul_le_mul_of_nonneg_right
    (block_size_le hb1 hDlag hL) (by positivity : 0 ≤ (dCoarse : ℝ) + 2))
  rw [Real.rpow_add (by linarith : 0 < b), show (4 : ℝ) = (4 : ℕ) by norm_num,
    Real.rpow_natCast, mul_right_comm, mul_comm (b ^ (Dlag * Real.log L)),
    mul_assoc] at he
  have h' : b ^ 4 ≤ (L : ℝ) * ((dCoarse : ℝ) + 2) := by
    apply le_of_mul_le_mul_left _ hp
    convert he using 1 <;> ring
  by_contra! hn
  have hL0 : 0 ≤ (L : ℝ) := by positivity
  have h'' : (L : ℝ) * ((dCoarse : ℝ) + 2) ≤ b * (b + 2) :=
    mul_le_mul hLb (by linarith) (by positivity) (by linarith)
  nlinarith [sq_nonneg (b^2 - 2*b), mul_nonneg (show 0 ≤ b - 4 by linarith) (sq_nonneg b)]

private theorem logScale_scale_le {C b : ℝ} (hC : 0 < C) (hb : 0 < b) :
    logScale (C^2*b) ≤ logScale b + C^2 := by
  unfold logScale
  by_cases hc1 : C ≤ 1
  · have hc2 : C^2 ≤ 1 := by nlinarith
    have hc3 := mul_le_mul_of_nonneg_right hc2 hb.le
    exact (Real.log_le_log (by positivity : 0 < 2 + C^2*b)
      (show 2 + C^2*b ≤ 2 + b by linarith)).trans (le_add_of_nonneg_right (sq_nonneg C))
  · have hc2 : 1 ≤ C^2 := by nlinarith
    calc
      Real.log (2 + C^2*b) ≤ Real.log (C^2*(2+b)) :=
        Real.log_le_log (by positivity) (by nlinarith only [hc2])
      _ = Real.log (C^2) + Real.log (2+b) := by
        rw [Real.log_mul (by positivity) (by positivity)]
      _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < C^2)]

private theorem logScale_nonneg {b : ℝ} (hb : 0 ≤ b) : 0 ≤ logScale b :=
  Real.log_nonneg (by linarith)

private theorem eventually_short_lag {C Dlag : ℝ} (hC : 0 < C) (hD : 0 < Dlag) :
    ∀ᶠ b : ℝ in atTop,
      C * ((⌈Dlag * Real.log b⌉₊ : ℕ) + logScale (C^2*b)) ≤ b/2 := by
  have hA := CalCancel.eventually_logScale_sq_le (1 / (8*C*(Dlag+2))) (by positivity)
  filter_upwards [hA, eventually_ge_atTop (8*C^3), eventually_ge_atTop 4] with b ha hbC hb4
  have hb : 0 < b := by linarith
  have hb1 : 1 ≤ b := by linarith
  have hlog := logScale_nonneg hb.le
  have hlog' : Real.log b ≤ logScale b := Real.log_le_log hb (by linarith)
  have hh : (⌈Dlag * Real.log b⌉₊ : ℝ) ≤ Dlag * logScale b + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hD.le (Real.log_nonneg hb1))).le.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hlog' hD.le) _)
  have hs : logScale b ≤ (1+logScale b)^2 := by nlinarith only [hlog, sq_nonneg (logScale b)]
  have h₁ : (1 : ℝ) ≤ (1+logScale b)^2 := by nlinarith only [hlog, sq_nonneg (logScale b)]
  have hsq : (⌈Dlag * Real.log b⌉₊ : ℝ) + logScale b ≤ (Dlag+2)*(1+logScale b)^2 := by
    nlinarith only [hh, hs, h₁, mul_le_mul_of_nonneg_left hs hD.le]
  have hA' : C*(Dlag+2)*(1+logScale b)^2 ≤ b/8 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at ha
    nlinarith only [ha]
  have hbound := (mul_le_mul_of_nonneg_left hsq hC.le).trans
    (show C * ((Dlag+2)*(1+logScale b)^2) ≤ b/8 by simpa only [mul_assoc] using hA')
  have he := mul_le_mul_of_nonneg_left (logScale_scale_le hC hb) hC.le
  nlinarith only [hbound, he, hbC, hb.le]

private theorem lag_comparison {C H b b' : ℝ} (hC : 0 < C)
    {d d' δ : ℕ} (hdd' : d' + δ = d)
    (hi : (H + (d : ℝ))/C ≤ b ∧ b ≤ C*(H + (d : ℝ)))
    (hk : (H + (d' : ℝ))/C ≤ b' ∧ b' ≤ C*(H + (d' : ℝ)))
    (hshort : C * (δ : ℝ) ≤ b/2) :
    b/(4*C^2) ≤ b' ∧ b' ≤ C^2*b := by
  refine ⟨CalCancel.strength_across hC (hdd'.symm ▸ hi.2) hk.1 hshort, ?_⟩
  have h₀ : (d' : ℝ) ≤ d := by exact_mod_cast (by omega : d' ≤ d)
  calc
    b' ≤ C*(H + (d' : ℝ)) := hk.2
    _ ≤ C*(H + (d : ℝ)) := mul_le_mul_of_nonneg_left (add_le_add_right h₀ H) hC.le
    _ ≤ C^2*b := by
      have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hC).mp hi.1) hC.le
      nlinarith only [h]

/-- Simultaneously choose the first coarser level and control the strengths in the interval. -/
theorem lag_levels {H C Dlag bMin : ℝ} (hH : 1 ≤ H) (hC : 0 < C)
    (hD : 0 < Dlag) :
    ∃ N : ℕ, ∀ {s : Schedule} {hs : s.Valid} {D : Chain s hs} {i : Fin (s.J+1)}
      {C₁ c ρ : ℝ}, s.H = H → D.ClockBounds C C₁ c ρ → N ≤ depth i →
      let b := D.b i.val
      bMin ≤ b ∧ ∃ w : Fin (s.J+1), i < w ∧ w.val - i.val = ⌈Dlag * Real.log b⌉₊ ∧
        logScale (D.b w.val) ≤ depth w ∧
        ∀ k : Fin (s.J+1), i ≤ k → k ≤ w →
          b / (4*C^2) ≤ D.b k.val ∧ D.b k.val ≤ C^2 * b := by
  have hB : ∀ᶠ b : ℝ in atTop, C*H ≤ b/4 := by
    filter_upwards [eventually_ge_atTop (4*C*H)] with b hb using by linarith
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((eventually_short_lag hC hD).and (hB.and (eventually_ge_atTop (max 4 bMin))))
  obtain ⟨N, hN⟩ := exists_nat_gt (C * max K (max 4 bMin))
  refine ⟨N, fun {s hs D i C₁ c ρ} hSH hclock hi => ?_⟩
  dsimp only
  let b := D.b i.val
  have hclock' (k : Fin (s.J+1)) :
      (H + (depth k : ℝ))/C ≤ D.b k.val ∧ D.b k.val ≤ C*(H + (depth k : ℝ)) := by
    simpa only [depth, hSH] using (hclock.2.2.2.2.1 k.val (by omega)).2
  have hi' : (N : ℝ) ≤ depth i := by exact_mod_cast hi
  have hb : max K (max 4 bMin) ≤ b := by
    have hh := (div_le_iff₀ hC).mp (hclock' i).1
    apply le_of_mul_le_mul_right _ hC
    rw [mul_comm]
    linarith only [hi', hN, hh, hH]
  obtain ⟨hsmall, hbH, hh⟩ := hK b ((le_max_left _ _).trans hb)
  have hb4 : 4 ≤ b := (le_max_left _ _).trans hh
  have hb1 : 1 < b := by linarith only [hb4]
  have hbpos : 0 < b := zero_lt_one.trans hb1
  let h : ℕ := ⌈Dlag * Real.log b⌉₊
  have hpos : 0 < h := Nat.ceil_pos.mpr (mul_pos hD (Real.log_pos hb1))
  have hlog := logScale_nonneg (mul_nonneg (sq_nonneg C) hbpos.le)
  have hshort : C * (h : ℝ) ≤ b/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hlog) hC.le).trans hsmall
  have hroom : (h : ℝ) + logScale (C^2*b) ≤ depth i := by
    apply le_of_mul_le_mul_left _ hC
    have hlow := (hclock' i).2
    linarith only [show b ≤ C*(H + (depth i : ℝ)) from hlow, hsmall, hbH, hbpos.le]
  have hdepth : h ≤ depth i := by exact_mod_cast (le_add_of_nonneg_right hlog).trans hroom
  let w : Fin (s.J+1) := ⟨i.val+h, by
    have := i.isLt
    unfold depth at hdepth
    omega⟩
  have hw : i < w := by show i.val < i.val+h; omega
  have hlag : w.val - i.val = h := by change i.val+h-i.val = h; omega
  have hlevel (k : Fin (s.J+1)) (hik : i ≤ k) (hkw : k ≤ w) :
      b / (4*C^2) ≤ D.b k.val ∧ D.b k.val ≤ C^2 * b := by
    have hd : depth k + (k.val - i.val) = depth i := by
      unfold depth
      have : i.val ≤ k.val := hik
      have := k.isLt
      omega
    have hh' : k.val - i.val ≤ h := (Nat.sub_le_sub_right hkw _).trans_eq hlag
    exact lag_comparison hC hd (hclock' i) (hclock' k)
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hh') hC.le).trans hshort)
  refine ⟨(le_max_right _ _).trans hh, w, hw, hlag, ?_, hlevel⟩
  have hlogw : logScale (D.b w.val) ≤ logScale (C^2*b) := by
    have hpos' : 0 < D.b w.val :=
      (zero_lt_one.trans_le hH).trans_le (hSH ▸ hclock.2.2.1 w.val (by omega))
    exact Real.log_le_log (by linarith only [hpos'])
      (add_le_add_right (hlevel w hw.le le_rfl).2 _)
  have hdw : (depth w : ℝ) + (h : ℝ) = depth i := by
    have hd' : depth w + h = depth i := by
      change s.J - (i.val + h) + h = s.J - i.val
      unfold depth at hdepth
      omega
    exact_mod_cast hd'
  exact hlogw.trans (by linarith only [hroom, hdw])

end
end SigmaModel.CalTrace
