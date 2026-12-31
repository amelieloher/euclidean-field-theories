module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-!
# Interpolation across stop intervals

For Proposition 1.1, the matched endpoints have asymptotically equal
normalizing weights. Antitonicity then controls susceptibility between them
(paper line 3033), including when successive intervals overlap.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs

private theorem chi_interval_or_gap {l u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) (N : ℕ) (hNx : x ≤ u N) :
    ∃ n ≥ N, x ∈ Set.Icc (l n) (u n) ∨ u (n + 1) < x ∧ x < l n := by
  classical
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hu.eventually_lt_const hx)
  have he : ∃ k : ℕ, u (N + k) < x := ⟨K, hK _ (Nat.le_add_left K N)⟩
  have hn := Nat.find_spec he
  cases hidx : Nat.find he with
  | zero =>
    rw [hidx, Nat.add_zero] at hn
    exact (hn.not_ge hNx).elim
  | succ k =>
    have hku : x ≤ u (N + k) := le_of_not_gt (Nat.find_min he (hidx ▸ Nat.lt_succ_self k))
    refine ⟨N + k, Nat.le_add_right _ _, ?_⟩
    by_cases hkl : l (N + k) ≤ x
    · exact Or.inl ⟨hkl, hku⟩
    · rw [hidx, ← Nat.add_assoc] at hn
      exact Or.inr ⟨hn, lt_of_not_ge hkl⟩

private theorem chi_mul_error {p q c δ : ℝ} (hδ₁ : δ ≤ 1)
    (hp : |p - c| < δ) (hq : |q - 1| < δ) :
    |p * q - c| < δ * (|c| + 2) := by
  have hp' : |p| ≤ |c| + 1 := by
    calc
      |p| = |(p - c) + c| := by rw [sub_add_cancel]
      _ ≤ |p - c| + |c| := abs_add_le _ _
      _ ≤ |c| + 1 := by linarith
  calc
    |p * q - c| = |p * (q - 1) + (p - c)| := by congr 1; ring
    _ ≤ |p| * |q - 1| + |p - c| := by simpa only [abs_mul] using abs_add_le (p * (q - 1)) (p - c)
    _ < (|c| + 1) * δ + δ :=
      add_lt_add_of_le_of_lt (mul_le_mul hp' hq.le (abs_nonneg _) (by positivity)) hp
    _ = δ * (|c| + 2) := by ring

/-- An asymptotic on shrinking closed intervals extends to all positive
arguments if the endpoint weights agree asymptotically across the gaps. -/
public theorem chi_tendsto_of_stop_intervals {f w : ℝ → ℝ} {l u : ℕ → ℝ} {c : ℝ}
    (hf : AntitoneOn f (Set.Ioi 0)) (hf₀ : ∀ x > 0, 0 ≤ f x)
    (hw : MonotoneOn w (Set.Ioi 0)) (hw₀ : ∀ x > 0, 0 < w x)
    (hl : ∀ n, 0 < l n) (hlu : ∀ n, l n ≤ u n)
    (hu : Tendsto u atTop (𝓝 0))
    (hfit : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (l n) (u n), |f x * w x - c| < δ)
    (hgap : Tendsto (fun n => w (l n) / w (u (n + 1))) atTop (𝓝 1)) :
    Tendsto (fun x => f x * w x) (𝓝[>] 0) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min 1 (ε / (|c| + 2))
  have hscale : 0 < |c| + 2 := by positivity
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε hscale)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (|c| + 2) ≤ ε := (le_div_iff₀ hscale).mp (min_le_right _ _)
  have hδ' : δ ≤ ε := by
    have := abs_nonneg c
    nlinarith
  have hu₀ (n : ℕ) := (hl n).trans_le (hlu n)
  have hgap' := Metric.tendsto_nhds.mp hgap δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hfit δ hδ).and hgap')
  refine (mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u N, hu₀ N, ?_⟩)
  intro x hx
  obtain ⟨n, hn, hcase⟩ := chi_interval_or_gap (l := l) hu hx.1 N hx.2.le
  change dist (f x * w x) c < ε
  rw [Real.dist_eq]
  rcases hcase with hmem | ⟨hleft, hright⟩
  · exact ((hN n hn).1 x hmem).trans_le hδ'
  · let a := u (n + 1)
    let b := l n
    have ha : 0 < a := hu₀ _
    have hb : 0 < b := hl _
    have hwab : w a ≤ w b := hw ha hb (hleft.trans hright).le
    have hwa : 0 < w a := hw₀ a ha
    have hwb : 0 < w b := hw₀ b hb
    have hq : |w b / w a - 1| < δ := by
      simpa only [Real.dist_eq] using (hN n hn).2
    have hqInv : |w a / w b - 1| < δ := by
      rw [div_sub_one hwb.ne', abs_div, abs_of_pos hwb]
      rw [div_sub_one hwa.ne', abs_div, abs_of_pos hwa, abs_sub_comm] at hq
      exact (div_le_div_of_nonneg_left (abs_nonneg _) hwa hwab).trans_lt hq
    have hpA := (hN (n + 1) (by omega)).1 a ⟨hlu _, le_rfl⟩
    have hpB := (hN n hn).1 b ⟨le_rfl, hlu _⟩
    have hhi := (chi_mul_error hδ₁ hpA hq).trans_le hδε
    have hlo := (chi_mul_error hδ₁ hpB hqInv).trans_le hδε
    have hhi' : (f a * w a) * (w b / w a) = f a * w b := by field_simp
    have hlo' : (f b * w b) * (w a / w b) = f b * w a := by field_simp
    rw [hhi'] at hhi
    rw [hlo'] at hlo
    have hupper : f x * w x ≤ f a * w b :=
      mul_le_mul (hf ha hx.1 hleft.le) (hw hx.1 hb hright.le) (hw₀ x hx.1).le (hf₀ a ha)
    have hlower : f b * w a ≤ f x * w x :=
      mul_le_mul (hf hx.1 hb hright.le) (hw ha hx.1 hleft.le) hwa.le (hf₀ x hx.1)
    exact abs_lt.mpr ⟨(abs_lt.mp hlo).1.trans_le (sub_le_sub_right hlower _),
      (sub_le_sub_right hupper _).trans_lt (abs_lt.mp hhi).2⟩

private noncomputable def chiWeight (x : ℝ) : ℝ :=
  x / (max 1 (-Real.log x)) ^ (1 / 3 : ℝ)

private theorem chiWeight_pos {x : ℝ} (hx : 0 < x) : 0 < chiWeight x :=
  div_pos hx (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _)

private theorem chiWeight_eq {x : ℝ} (hx : 0 < x) (hsmall : x ≤ Real.exp (-1)) :
    chiWeight x = x / |Real.log x| ^ (1 / 3 : ℝ) := by
  have hlog := (Real.log_le_iff_le_exp hx).2 hsmall
  rw [chiWeight, abs_of_nonpos (hlog.trans (by norm_num)), max_eq_right (by linarith)]

private theorem chiWeight_mono : MonotoneOn chiWeight (Set.Ioi 0) := by
  intro x hx y hy hxy
  unfold chiWeight
  have hlog := Real.strictMonoOn_log.monotoneOn hx hy hxy
  have hd :
      max 1 (-Real.log y) ^ (1 / 3 : ℝ) ≤ max 1 (-Real.log x) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (zero_le_one.trans (le_max_left _ _))
      (max_le_max le_rfl (neg_le_neg hlog)) (by norm_num)
  exact div_le_div_of_nonneg_right hxy (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    |>.trans (div_le_div_of_nonneg_left hy.le
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _) hd)

private theorem chiWeight_ratio {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ha₀ : Tendsto a atTop (𝓝 0)) (hb₀ : Tendsto b atTop (𝓝 0))
    (hr : Tendsto (fun n => a n / b n) atTop (𝓝 1)) :
    Tendsto (fun n => chiWeight (a n) / chiWeight (b n)) atTop (𝓝 1) := by
  have halog : Tendsto (fun n => Real.log (a n)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ha₀, Eventually.of_forall ha⟩)
  have heq : ∀ᶠ n in atTop, Real.log (a n) < -1 ∧ Real.log (b n) < -1 := by
    have hex := Real.exp_pos (-1)
    filter_upwards [ha₀.eventually_lt_const hex, hb₀.eventually_lt_const hex] with n han hbn
    exact ⟨(Real.log_lt_iff_lt_exp (ha n)).2 han, (Real.log_lt_iff_lt_exp (hb n)).2 hbn⟩
  have hdiff : Tendsto (fun n => Real.log (a n) - Real.log (b n)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
    rw [Real.log_one] at h
    exact h.congr fun n => Real.log_div (ha n).ne' (hb n).ne'
  have hlogratio : Tendsto (fun n => (-Real.log (b n)) / (-Real.log (a n))) atTop (𝓝 1) := by
    have h := (hdiff.mul halog.inv_tendsto_atBot).neg.const_add (1 : ℝ)
    rw [mul_zero, neg_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [heq] with n hn
    have han : Real.log (a n) ≠ 0 := by linarith [hn.1]
    change 1 + -((Real.log (a n) - Real.log (b n)) * (Real.log (a n))⁻¹) = _
    field_simp
    ring
  have hp := (Real.continuousAt_rpow_const 1 (1 / 3 : ℝ)
      (Or.inl one_ne_zero)).tendsto.comp hlogratio
  have h := hr.mul hp
  rw [Real.one_rpow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [heq] with n hn
  have han : 0 < -Real.log (a n) := by linarith [hn.1]
  have hbn : 0 < -Real.log (b n) := by linarith [hn.2]
  simp only [Function.comp_apply, chiWeight, max_eq_right (by linarith [hn.1] : 1 ≤ -Real.log (a n)),
    max_eq_right (by linarith [hn.2] : 1 ≤ -Real.log (b n)), Real.div_rpow hbn.le han.le]
  have haPow := (Real.rpow_pos_of_pos han (1 / 3 : ℝ)).ne'
  have hbPow := (Real.rpow_pos_of_pos hbn (1 / 3 : ℝ)).ne'
  field_simp

/-- Step 5 with the weight from the statement of Proposition 1.1. The
arguments are distances above the critical mass. -/
public theorem chi_log_tendsto_of_stop_intervals {f : ℝ → ℝ} {l u : ℕ → ℝ} {c : ℝ}
    (hf : AntitoneOn f (Set.Ioi 0)) (hf₀ : ∀ x > 0, 0 ≤ f x)
    (hl : ∀ n, 0 < l n) (hlu : ∀ n, l n ≤ u n)
    (hu : Tendsto u atTop (𝓝 0))
    (hfit : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (l n) (u n),
      |f x * x / |Real.log x| ^ (1 / 3 : ℝ) - c| < δ)
    (hgap : Tendsto (fun n => l n / u (n + 1)) atTop (𝓝 1)) :
    Tendsto (fun x => f x * x / |Real.log x| ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 c) := by
  have hl₀ : Tendsto l atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun n => (hl n).le) hlu
  have hu₁ : Tendsto (fun n => u (n + 1)) atTop (𝓝 0) :=
    hu.comp (strictMono_nat_of_lt_succ (fun _ => Nat.lt_succ_self _)).tendsto_atTop
  have hfit' (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ n in atTop, ∀ x ∈ Set.Icc (l n) (u n), |f x * chiWeight x - c| < δ := by
    filter_upwards [hfit δ hδ, hu.eventually_lt_const (Real.exp_pos (-1))] with n hFn hun x hx
    rw [chiWeight_eq ((hl n).trans_le hx.1) (hx.2.trans hun.le), ← mul_div_assoc]
    exact hFn x hx
  refine (chi_tendsto_of_stop_intervals hf hf₀ chiWeight_mono (fun _ => chiWeight_pos) hl hlu hu
    hfit' (chiWeight_ratio hl (fun n => (hl (n + 1)).trans_le (hlu (n + 1))) hl₀ hu₁ hgap)).congr' ?_
  have hnear : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < Real.exp (-1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos _))
  filter_upwards [self_mem_nhdsWithin, hnear] with x hx hxsmall
  rw [chiWeight_eq hx hxsmall.le, mul_div_assoc]

end Phi44.Proofs
