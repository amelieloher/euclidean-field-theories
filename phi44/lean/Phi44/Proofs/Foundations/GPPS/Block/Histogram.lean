module

public import Phi44.Proofs.Foundations.GPPS.Block.Binomial
public import Phi44.Proofs.Foundations.GPPS.Block.Scale
import Phi44.Proofs.Foundations.GPPS.Block.SingleLaw
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The rescaled binomial histogram and convergence of its moments -/

open Filter MeasureTheory Set Phi44.GPPS
open scoped Topology

namespace Phi44.Proofs.GPPS.Block

private noncomputable def center (g : ℝ) (N : ℕ) (k : ℝ) : ℝ :=
  spinScale g N * (2 * k - N)

private noncomputable def height (g lam : ℝ) (N k : ℕ) : ℝ :=
  Real.sqrt N * (N.choose k : ℝ) / (2 : ℝ) ^ N *
    Real.exp (blockExchange g lam N * (2 * (k : ℝ) - N) ^ 2 / 2)

private noncomputable def cell (g : ℝ) (N : ℕ) (k : ℝ) : Set ℝ :=
  Ico (center g N k - spinScale g N) (center g N k + spinScale g N)

private noncomputable def density (g lam : ℝ) (N p : ℕ) : ℝ → ℝ :=
  ∑ k ∈ Finset.range (N + 1), (cell g N k).indicator
    (fun _ => height g lam N k * center g N k ^ p)

private noncomputable def index (g : ℝ) (N : ℕ) (z : ℝ) : ℤ :=
  ⌊(z + spinScale g N * N + spinScale g N) / (2 * spinScale g N)⌋

private theorem cell_iff (g : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) (k : ℤ) (z : ℝ) :
    z ∈ cell g N k ↔ index g N z = k := by
  have hd := spinScale_pos g hg N hN
  rw [index, Int.floor_eq_iff]
  unfold cell center
  simp only [mem_Ico]
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

private theorem density_eq (g lam : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) (p : ℕ)
    (z : ℝ) (k : ℕ) (hk : k ≤ N) (hi : index g N z = k) :
    density g lam N p z = height g lam N k * center g N k ^ p := by
  unfold density
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · have hm := (cell_iff g hg N hN (k : ℤ) z).2 hi
    rw [Int.cast_natCast] at hm
    rw [indicator_of_mem hm]
  · intro j _ hj
    rw [indicator_of_notMem]
    intro hm
    have hh := (cell_iff g hg N hN (j : ℤ) z).mp hm
    rw [hi] at hh
    exact hj (by exact_mod_cast hh.symm)
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

private theorem density_zero (g lam : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) (p : ℕ)
    (z : ℝ) (hi : ¬ (0 ≤ index g N z ∧ index g N z ≤ N)) :
    density g lam N p z = 0 := by
  unfold density
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k hk
  rw [indicator_of_notMem]
  intro hm
  have hh := (cell_iff g hg N hN (k : ℤ) z).mp hm
  apply hi
  rw [hh]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩

private theorem cell_integral (g lam : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) (p : ℕ) :
    (∫ z, density g lam N p z) = (2 * spinScale g N) *
      ∑ k ∈ Finset.range (N + 1), height g lam N k * center g N k ^ p := by
  have hd := spinScale_pos g hg N hN
  have hi (k : ℕ) : IntegrableOn (fun _ : ℝ => height g lam N k * center g N k ^ p)
      (cell g N k) := by
    exact integrableOn_const (by unfold cell; simp [Real.volume_Ico]) (enorm_ne_top)
  unfold density
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun k _ => (hi k).integrable_indicator (show MeasurableSet (cell g N k) from measurableSet_Ico))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_indicator (show MeasurableSet (cell g N k) from measurableSet_Ico),
    setIntegral_const]
  unfold cell
  simp only [measureReal_def, Real.volume_Ico,
    show center g N k + spinScale g N - (center g N k - spinScale g N) =
      2 * spinScale g N by ring, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hd.le)]

private theorem center_identity (g : ℝ) (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    center g N k = (spinScale g N * N) * magnetization k (N - k) := by
  have hN' : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold center magnetization
  rw [Nat.cast_sub hk]
  field_simp [hN']
  ring

private theorem quartic_identity (g : ℝ) (hg : 0 < g) (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    (N : ℝ) * magnetization k (N - k) ^ 4 / 12 =
      g / 4 * center g N k ^ 4 := by
  rw [center_identity g N k hN hk, mul_pow, radius_pow_four g hg N hN]
  field_simp
  ring

private theorem height_eq (g lam : ℝ) (hg : 0 < g) (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    height g lam N k =
      binomialPrefactor k (N - k) * Real.exp
        (-(N : ℝ) * (entropy (magnetization k (N - k)) - magnetization k (N - k) ^ 2 / 2)
          - ((8 + lam) / 2) * center g N k ^ 2) := by
  have hb := binomial_entropy k (N - k)
  rw [Nat.add_sub_of_le hk] at hb
  rw [← Nat.cast_add, Nat.add_sub_of_le hk] at hb
  unfold height
  rw [hb, mul_assoc, ← Real.exp_add, blockExchange_eq g lam hg N hN]
  congr 2
  have ht : magnetization k (N - k) = (2 * (k : ℝ) - N) / N := by
    unfold magnetization
    rw [Nat.cast_sub hk]
    ring_nf
  rw [ht]
  unfold center
  field_simp
  ring

private theorem sqrt_mul_exp_bound (N : ℕ) :
    Real.sqrt N * Real.exp (-(N : ℝ) / 384) ≤ 384 := by
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hs : Real.sqrt N ≤ 1 + (N : ℝ) := by
    nlinarith [Real.sq_sqrt hN, sq_nonneg (Real.sqrt N - 1)]
  have he := Real.add_one_le_exp ((N : ℝ) / 384)
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

private theorem height_bound (g lam : ℝ) (hg : 0 < g) :
    ∃ C : ℝ, 0 < C ∧ ∀ N k, 0 < N → k ≤ N →
      0 ≤ height g lam N k ∧ height g lam N k ≤
        C * Real.exp (-(g / 8) * center g N k ^ 4 - ((8 + lam) / 2) * center g N k ^ 2) := by
  obtain ⟨B, hB, hB₁, hB₂⟩ := binomialPrefactor_bounds
  refine ⟨384 * B, by linarith, ?_⟩
  intro N k hN hk
  let t := magnetization k (N - k)
  let s := center g N k
  let P := binomialPrefactor k (N - k)
  let V := -(g / 8) * s ^ 4 - ((8 + lam) / 2) * s ^ 2
  have hE := entropy_quartic_le t (abs_magnetization_le _ _)
  have hQ : (N : ℝ) * t ^ 4 / 12 = g / 4 * s ^ 4 := quartic_identity g hg N k hN hk
  have hP₀ : 0 ≤ P := (hB₁ _ _).1
  have h₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hT := mul_le_mul_of_nonneg_left hE h₀
  rw [height_eq g lam hg N k hN hk]
  change 0 ≤ P * Real.exp _ ∧ P * Real.exp _ ≤ (384 * B) * Real.exp V
  refine ⟨mul_nonneg hP₀ (Real.exp_pos _).le, ?_⟩
  by_cases ht : |t| ≤ 1 / 2
  · have hP := hB₂ k (N - k) (by rwa [Nat.add_sub_of_le hk]) ht
    apply mul_le_mul (hP.trans (by linarith)) _ (Real.exp_pos _).le (by positivity)
    rw [Real.exp_le_exp]
    have hp : 0 ≤ g * s ^ 4 := by positivity
    unfold V
    linarith only [hT, hQ, hp]
  · have hq : (1 / 2 : ℝ) ^ 4 ≤ t ^ 4 := by
      rw [← (show Even (4 : ℕ) by decide).pow_abs t]
      exact pow_le_pow_left₀ (by norm_num) (le_of_not_ge ht) _
    have hq' := mul_le_mul_of_nonneg_left hq h₀
    have he : -(N : ℝ) * (entropy t - t ^ 2 / 2) - ((8 + lam) / 2) * s ^ 2 ≤
        -(N : ℝ) / 384 + V := by
      unfold V
      norm_num at hq'
      linarith only [hT, hQ, hq']
    change P * Real.exp (-(N : ℝ) * (entropy t - t ^ 2 / 2) - _) ≤ _
    have hPB := (hB₁ k (N - k)).2
    rw [← Nat.cast_add, Nat.add_sub_of_le hk] at hPB
    calc
      _ ≤ (B * Real.sqrt N) * Real.exp (-(N : ℝ) / 384 + V) :=
        mul_le_mul hPB (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
      _ = (B * (Real.sqrt N * Real.exp (-(N : ℝ) / 384))) * Real.exp V := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (sqrt_mul_exp_bound N) (by linarith : 0 ≤ B)
        rw [mul_comm B 384] at h
        exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

private theorem center_close (g : ℝ) (hg : 0 < g) (N : ℕ) (hN : 0 < N) (z : ℝ) :
    |center g N (index g N z) - z| ≤ spinScale g N := by
  have hc := (cell_iff g hg N hN (index g N z) z).2 rfl
  change center g N (index g N z) - spinScale g N ≤ z ∧
    z < center g N (index g N z) + spinScale g N at hc
  rw [abs_le]
  exact ⟨by linarith [hc.2], by linarith [hc.1]⟩

private theorem index_valid_eventually (g : ℝ) (hg : 0 < g) (z : ℝ) :
    ∀ᶠ N in atTop, 0 ≤ index g N z ∧ index g N z ≤ N := by
  filter_upwards [(tendsto_radius g hg).eventually_gt_atTop (|z| + 1),
    (tendsto_order.mp (tendsto_spinScale g)).2 1 zero_lt_one, eventually_gt_atTop (0 : ℕ)]
    with N hr hd hN
  have hc := abs_le.mp (center_close g hg N hN z)
  have hδ := spinScale_pos g hg N hN
  change |z| + 1 < spinScale g N * N at hr
  have hlo : -(spinScale g N * N) < center g N (index g N z) := by
    linarith [neg_abs_le z, hc.1]
  have hhi : center g N (index g N z) < spinScale g N * N := by
    linarith [le_abs_self z, hc.2]
  unfold center at hlo hhi
  have hlo' : (0 : ℝ) ≤ index g N z := by
    by_contra! h
    have := mul_neg_of_pos_of_neg hδ h
    nlinarith only [hlo, this]
  have hhi' : (index g N z : ℝ) ≤ N := by
    by_contra! h
    have := mul_pos hδ (sub_pos.mpr h)
    nlinarith only [hhi, this]
  exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩

private theorem density_pointwise (g lam : ℝ) (hg : 0 < g) (z : ℝ) (p : ℕ) :
    Tendsto (fun N => density g lam N p z) atTop
      (𝓝 ((Real.sqrt 2 * (Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi))) *
        (Real.exp (-(g / 4) * z ^ 4 - ((8 + lam) / 2) * z ^ 2) * z ^ p))) := by
  let k N := (index g N z).toNat
  let l N := N - k N
  let s N := center g N (k N)
  let t N := magnetization (k N) (l N)
  have hi : ∀ᶠ N in atTop, 0 < N ∧ k N ≤ N ∧ index g N z = (k N : ℤ) := by
    filter_upwards [index_valid_eventually g hg z, eventually_gt_atTop (0 : ℕ)] with N h hN
    have hk : (k N : ℤ) = index g N z := Int.toNat_of_nonneg h.1
    exact ⟨hN, by exact_mod_cast hk.trans_le h.2, hk.symm⟩
  have hs : Tendsto s atTop (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hi, (tendsto_order.mp (tendsto_spinScale g)).2 ε hε] with N h hδ
    rw [Real.dist_eq]
    have hc := center_close g hg N h.1 z
    rw [h.2.2, Int.cast_natCast] at hc
    exact hc.trans_lt hδ
  have ht : Tendsto t atTop (𝓝 0) := by
    have h := hs.mul ((tendsto_radius g hg).inv_tendsto_atTop)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hi] with N hN
    change s N * (spinScale g N * N)⁻¹ = t N
    dsimp only [s, t, l]
    rw [center_identity g N (k N) hN.1 hN.2.1]
    have hz : spinScale g N * (N : ℝ) ≠ 0 :=
      (mul_pos (spinScale_pos g hg N hN.1) (Nat.cast_pos.mpr hN.1)).ne'
    rw [mul_comm _ (magnetization _ _), mul_inv_cancel_right₀ hz]
  have hmid := (tendsto_order.mp ht).1 (-1 / 2) (by norm_num)
    |>.and ((tendsto_order.mp ht).2 (1 / 2) (by norm_num))
  have hkl : ∀ᶠ N : ℕ in atTop, (N : ℝ) / 4 ≤ k N ∧ (N : ℝ) / 4 ≤ l N := by
    filter_upwards [hi, hmid] with N hN hmid'
    have hsum : k N + l N = N := Nat.add_sub_of_le hN.2.1
    have hsum' : (k N : ℝ) + (l N : ℝ) = N := by exact_mod_cast hsum
    have ht' : t N * N = (k N : ℝ) - l N := by
      dsimp only [t, magnetization]
      rw [hsum', div_mul_cancel₀ _ (Nat.cast_pos.mpr hN.1).ne']
    have h₁ := mul_le_mul_of_nonneg_right hmid'.1.le (Nat.cast_nonneg (α := ℝ) N)
    have h₂ := mul_le_mul_of_nonneg_right hmid'.2.le (Nat.cast_nonneg (α := ℝ) N)
    rw [ht'] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hkl, eventually_ge_atTop (4 * b)] with N h hb
    have hh : (4 * b : ℝ) ≤ N := by exact_mod_cast hb
    exact_mod_cast (show (b : ℝ) ≤ k N by linarith [h.1])
  have hl : Tendsto l atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hkl, eventually_ge_atTop (4 * b)] with N h hb
    have hh : (4 * b : ℝ) ≤ N := by exact_mod_cast hb
    exact_mod_cast (show (b : ℝ) ≤ l N by linarith [h.2])
  have hQ : ∀ᶠ N : ℕ in atTop, (N : ℝ) * t N ^ 4 / 12 = g / 4 * (s N) ^ 4 := by
    filter_upwards [hi] with N hN
    exact quartic_identity g hg N (k N) hN.1 hN.2.1
  have herror : Tendsto (fun N : ℕ =>
      (N : ℝ) * (entropy (t N) - (t N ^ 2 / 2 + t N ^ 4 / 12))) atTop (𝓝 0) := by
    have hlim := ((hs.pow 4).const_mul (6 * g)).mul (ht.pow 2)
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun N => mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr (entropy_quartic_le _ (abs_magnetization_le _ _)))
    · filter_upwards [hmid, hQ] with N hm hQ'
      have herr := entropy_quartic_error (t N) (abs_le.mpr ⟨by linarith [hm.1], hm.2.le⟩)
      have hh := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α := ℝ) N)
      rw [(show Even (6 : ℕ) by decide).pow_abs] at hh
      calc
        _ ≤ _ := hh
        _ = _ := by linear_combination (24 * t N ^ 2) * hQ'
  have hexp := ((herror.neg.sub ((hs.pow 4).const_mul (g / 4))).sub
    ((hs.pow 2).const_mul ((8 + lam) / 2))).exp
  simp only [← Real.exp_eq_exp_ℝ, neg_zero, zero_sub] at hexp
  simp only [neg_mul]
  have hP := tendsto_binomialPrefactor hk hl ht
  apply (hP.mul (hexp.mul (hs.pow p))).congr'
  filter_upwards [hi, hQ] with N hN hQ'
  rw [density_eq g lam hg N hN.1 p z (k N) hN.2.1 hN.2.2,
    height_eq g lam hg N (k N) hN.1 hN.2.1]
  simp only [s, t, l]
  rw [← mul_assoc]
  congr 2
  congr 1
  dsimp only [s, t, l] at hQ'
  linarith only [hQ']

private theorem density_dominated (g lam : ℝ) (hg : 0 < g) (p : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ z, ‖density g lam N p z‖ ≤
      B * ((1 + |z| ^ p) * Real.exp (-(z ^ 2))) := by
  obtain ⟨C, hC, hheight⟩ := height_bound g lam hg
  let a := g / 8
  let b := (8 + lam) / 2
  let K := (2 - b) ^ 2 / (4 * a)
  have ha : 0 < a := by positivity
  have hK : 4 * a * K = (2 - b) ^ 2 := by dsimp [K]; field_simp
  have hquad (s : ℝ) : -a * s ^ 4 - b * s ^ 2 ≤ K - 2 * s ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * a by positivity)
    simp only [mul_sub, hK]
    nlinarith only [sq_nonneg (2 * a * s ^ 2 - (2 - b))]
  refine ⟨C * Real.exp (K + 2) * 2 ^ p, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_order.mp (tendsto_spinScale g)).2 1 zero_lt_one] with N hN hδ
  intro z
  by_cases hi : 0 ≤ index g N z ∧ index g N z ≤ N
  · let k := (index g N z).toNat
    let s := center g N k
    have hk : (k : ℤ) = index g N z := Int.toNat_of_nonneg hi.1
    have hkN : k ≤ N := by exact_mod_cast hk.trans_le hi.2
    rw [density_eq g lam hg N hN p z k hkN hk.symm, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hheight N k hN hkN).1, abs_pow]
    have hclose := center_close g hg N hN z
    rw [← hk, Int.cast_natCast] at hclose
    change |s - z| ≤ spinScale g N at hclose
    have hs : |s| ≤ 1 + |z| := by
      calc
        |s| = |s - z + z| := by ring_nf
        _ ≤ |s - z| + |z| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hsq : z ^ 2 ≤ 2 * s ^ 2 + 2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hclose.trans hδ.le) 2
      rw [sq_abs] at hh
      nlinarith only [hh, sq_nonneg (2 * s - z)]
    have hp : |s| ^ p ≤ 2 ^ p * (1 + |z| ^ p) := by
      by_cases hz : |z| ≤ 1
      · exact (pow_le_pow_left₀ (abs_nonneg _) (hs.trans (by linarith)) _).trans
          (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
      · calc
          _ ≤ (2 * |z|) ^ p := pow_le_pow_left₀ (abs_nonneg _) (hs.trans (by linarith)) _
          _ = 2 ^ p * |z| ^ p := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    have hE : -a * s ^ 4 - b * s ^ 2 ≤ K + 2 - z ^ 2 := (hquad s).trans (by linarith)
    calc
      _ ≤ C * Real.exp (K + 2 - z ^ 2) * (2 ^ p * (1 + |z| ^ p)) :=
        mul_le_mul ((hheight N k hN hkN).2.trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) hC.le)) hp
          (by positivity) (by positivity)
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  · rw [density_zero g lam hg N hN p z hi, norm_zero]
    positivity

private theorem integrable_gaussian_power (p : ℕ) :
    Integrable (fun z : ℝ => (1 + |z| ^ p) * Real.exp (-(z ^ 2))) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (p : ℝ))
    (lt_of_lt_of_le neg_one_lt_zero (Nat.cast_nonneg p))
  have hg := integrable_exp_neg_mul_sq (b := 1) one_pos
  have hp : Integrable (fun z : ℝ => |z| ^ p * Real.exp (-(z ^ 2))) := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _), neg_one_mul] using h.norm
  have hg' : Integrable (fun z : ℝ => Real.exp (-(z ^ 2))) := by
    simpa only [neg_one_mul] using hg
  rw [show (fun z : ℝ => (1 + |z| ^ p) * Real.exp (-(z ^ 2))) =
      (fun z : ℝ => Real.exp (-(z ^ 2))) + (fun z : ℝ => |z| ^ p * Real.exp (-(z ^ 2))) from
      funext fun _ => by simp only [add_mul, one_mul, Pi.add_apply]]
  exact hg'.add hp

private theorem density_integral_tendsto (g lam : ℝ) (hg : 0 < g) (p : ℕ) :
    Tendsto (fun N => ∫ z, density g lam N p z) atTop
      (𝓝 ((Real.sqrt 2 * (Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi))) *
        (∫ z, Real.exp (-(g / 4) * z ^ 4 - ((8 + lam) / 2) * z ^ 2) * z ^ p))) := by
  obtain ⟨B, _, hB⟩ := density_dominated g lam hg p
  rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ => B * ((1 + |z| ^ p) * Real.exp (-(z ^ 2))))
  · refine Eventually.of_forall fun N => Measurable.aestronglyMeasurable ?_
    unfold density
    rw [show (∑ k ∈ Finset.range (N + 1), _) = (fun z => ∑ k ∈ Finset.range (N + 1), _) from
      funext fun _ => Finset.sum_apply _ _ _]
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.indicator (show MeasurableSet (cell g N k) from measurableSet_Ico)
  · exact hB.mono fun _ h => Eventually.of_forall h
  · exact (integrable_gaussian_power p).const_mul B
  · exact Eventually.of_forall fun z => density_pointwise g lam hg z p

/-- Convergence of complete-block magnetization moments in binomial form. -/
public theorem binomial_moment_tendsto (g lam : ℝ) (hg : 0 < g) (p : ℕ) :
    Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) *
        Real.exp (blockExchange g lam N * (2 * (k : ℝ) - N) ^ 2 / 2) *
          (spinScale g N * (2 * (k : ℝ) - N)) ^ p) /
      (∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) *
        Real.exp (blockExchange g lam N * (2 * (k : ℝ) - N) ^ 2 / 2)))
      atTop (𝓝 ((∫ z : ℝ, Real.exp (-(g / 4) * z ^ 4 - ((8 + lam) / 2) * z ^ 2) * z ^ p) /
        ∫ z : ℝ, Real.exp (-(g / 4) * z ^ 4 - ((8 + lam) / 2) * z ^ 2))) := by
  let c := Real.sqrt 2 * (Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi))
  have hc : 0 < c := by dsimp [c]; positivity
  have hz : 0 < (∫ z : ℝ, Real.exp (-(g / 4) * z ^ 4 - ((8 + lam) / 2) * z ^ 2)) := by
    exact integral_exp_pos (integrable_single_density g lam hg)
  let M q := ∫ z : ℝ, Real.exp (-(g / 4) * z ^ 4 - ((8 + lam) / 2) * z ^ 2) * z ^ q
  have h := (density_integral_tendsto g lam hg p).div (density_integral_tendsto g lam hg 0)
    (by simpa only [pow_zero, mul_one] using (mul_pos hc hz).ne')
  change Tendsto _ _ (𝓝 (c * M p / (c * M 0))) at h
  rw [mul_div_mul_left _ _ hc.ne'] at h
  simp only [M, pow_zero, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  simp only [Pi.div_apply]
  rw [cell_integral g lam hg N hN p, cell_integral g lam hg N hN 0,
    mul_div_mul_left _ _ (by have := spinScale_pos g hg N hN; positivity)]
  have he (k : ℕ) : height g lam N k = (Real.sqrt N / (2 : ℝ) ^ N) *
      ((N.choose k : ℝ) * Real.exp (blockExchange g lam N * (2 * (k : ℝ) - N) ^ 2 / 2)) := by
    unfold height
    ring
  simp only [center, he, mul_assoc, ← Finset.mul_sum, pow_zero, mul_one]
  rw [mul_div_mul_left _ _ (by positivity : Real.sqrt N / (2 : ℝ) ^ N ≠ 0)]

end Phi44.Proofs.GPPS.Block
