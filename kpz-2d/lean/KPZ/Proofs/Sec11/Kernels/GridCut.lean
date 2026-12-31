module

public import KPZ.Proofs.Sec11.Kernels.Grid
public import KPZ.Proofs.Sec11.Kernels.CutMass
public import KPZ.Proofs.Sec11.Kernels.Short
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The cut error on a lattice of mesh `1/T`. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.KernelEstimates

variable {η : Mollifier} {Cw δ cStar G : ℝ}

@[expose] public noncomputable def testGrid (T M : ℝ) : Finset (Fin 4 → ℤ) :=
  grid ⌈(M + 2) * T⌉₊

@[expose] public noncomputable def gridEndpoints (T : ℝ) (m : Fin 4 → ℤ) : Plane × Plane :=
  endpointCoordinates (latticeCoords T⁻¹ m)

public theorem grid_contains_neighbors {T M : ℝ} (hT : 1 ≤ T) {w : Fin 4 → ℝ}
    (hx : ‖(endpointCoordinates w).1‖ < M) (hy : ‖(endpointCoordinates w).2‖ < M)
    (m : Fin 4 → ℤ) (hm : ∀ i, |m i - floorCoords T⁻¹ w i| ≤ 1) : m ∈ testGrid T M := by
  have ht := zero_lt_one.trans_le hT
  apply grid_near_floor (inv_pos.2 ht) _ hx hy m hm
  have hi : T * T⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hceil := Nat.le_ceil ((M + 2) * T)
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc, mul_comm T 2, mul_assoc, hi, ← mul_assoc T, hi, one_mul, mul_one]
  nlinarith only [hceil, hT]

private theorem grid_card_bound {T M : ℝ} (hT : 1 ≤ T) (hM : 1 ≤ M) :
    ((testGrid T M).card : ℝ) ≤ (2 * M + 7)^4 * T^4 := by
  have h := Nat.ceil_lt_add_one (a := (M + 2) * T) (by positivity)
  have he : 2 * (⌈(M + 2) * T⌉₊ : ℝ) + 1 ≤ (2 * M + 7) * T := by nlinarith
  rw [testGrid, grid_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) he _

/-- Exceptional samples where one of the tested removal defects exceeds a fixed
multiple of the fluctuation scale. -/
@[expose] public def badCutGrid (W : KernelScale Cw) (η : Mollifier) (M s u t level : ℝ) : Set W.Ω :=
  ⋃ m ∈ testGrid W.T M, {ω |
    level * W.size η W.T < |cutDefect W η s u t (gridEndpoints W.T m).1 (gridEndpoints W.T m).2 ω|}

public theorem eventually_admissible (S : ℕ → KernelScale Cw) (hS : IsJointScaling η S)
    {s t : ℝ} (hst : s < t) : ∀ᶠ n in atTop, (S n).T * s + 2 ≤ (S n).T * t := by
  filter_upwards [(hS.1.atTop_mul_const (sub_pos.2 hst)).eventually_ge_atTop 2] with n hn
  linarith only [hn]

public theorem badCutGrid_tendsto (hCw : 1 ≤ Cw) (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S) {M s u t level : ℝ}
    (hM : 1 ≤ M) (hs : s < u) (ht : u < t) (hlevel : 0 < level) :
    Tendsto (fun n => (S n).P (badCutGrid (S n) η M s u t level)) atTop (𝓝 0) := by
  obtain ⟨C, hC, htail⟩ := cutDefect_tail (η := η) hCw
  have hG : 0 < G := zero_lt_one.trans_le hg.2.2.2.1
  let c := level * G⁻¹
  have hc : 0 < c := mul_pos hlevel (inv_pos.2 hG)
  let D := (2 * M + 7) ^ 4 * (16 * C)
  let U := fun n => ((S n).T / 2) ^ δ
  have hT : Tendsto (fun n => (S n).T / 2) atTop atTop := by
    simpa only [div_eq_mul_inv] using hS.1.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hU : Tendsto U atTop atTop := (tendsto_rpow_atTop hg.1).comp hT
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4 / δ) c hc).comp hU
  have hu : Tendsto (fun n => ENNReal.ofReal (D * (U n ^ (4 / δ) * Real.exp (-c * U n))))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => D * (U n ^ (4 / δ) * Real.exp (-c * U n))) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := D)).mul hl
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hlim
  refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hS.1.eventually_ge_atTop 2, eventually_admissible S hS hs,
    eventually_admissible S hS ht] with n hn hsu hut
  let W := S n
  have ht₀ : 0 < W.T := by linarith [show 2 ≤ W.T from hn]
  have hpow : U n ^ (4 / δ) = (W.T / 2) ^ (4 : ℕ) := by
    change ((W.T / 2) ^ δ) ^ (4 / δ) = _
    rw [← Real.rpow_mul (by positivity), show δ * (4 / δ) = 4 by field_simp [hg.1.ne']]
    norm_num
  have hA := size_lower W hg hn
  have hb (m : Fin 4 → ℤ) :=
    htail W s u t hsu hut (gridEndpoints W.T m).1 (gridEndpoints W.T m).2
      (level * W.size η W.T) (mul_nonneg hlevel.le (size_pos W η _).le)
  calc
    _ ≤ ∑ m ∈ testGrid W.T M, ENNReal.ofReal (C * Real.exp (-(level * W.size η W.T))) :=
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m _ => hb m)
    _ = ENNReal.ofReal (((testGrid W.T M).card : ℝ) * (C * Real.exp (-(level * W.size η W.T)))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (show 0 ≤ ((testGrid W.T M).card : ℝ) by positivity),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((2 * M + 7) ^ 4 * W.T ^ 4) * (C * Real.exp (-c * U n))) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul (grid_card_bound (by linarith) hM) _ (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le
      change G⁻¹ * U n ≤ W.size η W.T at hA
      dsimp [c]
      linarith only [mul_le_mul_of_nonneg_left hA hlevel.le]
    _ = _ := by rw [hpow]; congr 1; dsimp [D]; ring

public theorem size_tendsto_atTop (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S) :
    Tendsto (fun n => (S n).size η (S n).T) atTop atTop := by
  have hG : 0 < G := zero_lt_one.trans_le hg.2.2.2.1
  have hT : Tendsto (fun n => (S n).T / 2) atTop atTop := by
    simpa only [div_eq_mul_inv] using hS.1.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop hg.1).comp hT).const_mul_atTop (inv_pos.2 hG))
  filter_upwards [hS.1.eventually_ge_atTop 2] with n hn
  exact size_lower (S n) hg hn

private theorem eventually_laplace_error (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S) {D level : ℝ}
    (hD : 0 < D) (hlevel : 0 < level) :
    ∀ᶠ n in atTop, 1 / (S n).size η (S n).T ≤ level ∧
      Real.log (D * ((S n).radius η ^ 2)) / (S n).size η (S n).T ≤ level := by
  have hA := size_tendsto_atTop hg hS
  have hl : Tendsto (fun n => Real.log ((S n).size η (S n).T) / (S n).size η (S n).T)
      atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hA
  filter_upwards [hA.eventually_ge_atTop (1 / level),
    hS.1.eventually_ge_atTop 2, eventually_log_small hg hS hD (half_pos hlevel),
    hl.eventually_lt_const (half_pos hlevel)] with n ha ht hd hl'
  let W := S n
  have hA' := size_pos W η W.T
  have ht' : 0 < W.T := by linarith [show 2 ≤ W.T from ht]
  refine ⟨?_, ?_⟩
  · have hh := (div_le_iff₀ hlevel).1 ha
    exact (div_le_iff₀ hA').2 (by simpa only [mul_comm] using hh)
  · rw [radius_sq W η ht'.le, ← mul_assoc, Real.log_mul (mul_pos hD ht').ne' hA'.ne',
      add_div]
    have hh := div_le_div_of_nonneg_right (le_abs_self (Real.log (D * W.T))) hA'.le
    linarith only [hh, hd, hl']

/-- The lattice cut error is small away from the exceptional removal event and
provided the two weighted gains have a fixed upper bound. -/
public theorem grid_cut_good (hg : HasUniformGrowthBounds η Cw δ cStar G)
    {S : ℕ → KernelScale Cw} (hS : IsJointScaling η S) {M s u t level B α : ℝ}
    (hM : 1 ≤ M) (hs : s < u) (ht : u < t) (hlevel : 0 < level) (hB : 0 ≤ B) (hα : α ≤ 1) :
    ∀ᶠ n in atTop, ∀ ω : (S n).Ω,
      ω ∉ badCutGrid (S n) η M s u t (level / 2) →
      weightedGain α (fun x z => (S n).gain η s u x z ω) ≤ ENNReal.ofReal B →
      weightedGain α (fun z y => (S n).gain η u t z y ω) ≤ ENNReal.ofReal B →
      ∀ m ∈ testGrid (S n).T M,
      let xy := gridEndpoints (S n).T m
      ‖xy.1‖ < M → ‖xy.2‖ < M →
      |(S n).landscape η s t xy.1 xy.2 ω -
        (⨆ z, (S n).landscape η s u xy.1 z ω + (S n).landscape η u t z xy.2 ω)| ≤ level := by
  let κ := ((u - s) + (t - u)) / (2 * (u - s) * (t - u))
  have hk : 0 < κ := div_pos (add_pos (sub_pos.2 hs) (sub_pos.2 ht))
    (mul_pos (mul_pos two_pos (sub_pos.2 hs)) (sub_pos.2 ht))
  let N := 1 + 20 * (t - s) * M * B
  let D := Real.pi * (N ^ 2 + 1 / (κ / 2))
  have hD : 0 < D := by dsimp [D]; positivity
  filter_upwards [hS.1.eventually_ge_atTop 2, eventually_admissible S hS hs,
    eventually_admissible S hS ht, eventually_laplace_error hg hS hD (half_pos hlevel)]
    with n hn hsu hut hE ω hbad h₁ h₂ m hm
  let W := S n
  let xy := gridEndpoints W.T m
  have hT : 0 < W.T := by linarith [show 2 ≤ W.T from hn]
  have hA := size_pos W η W.T
  dsimp only
  intro hx hy
  obtain ⟨_, _, hi, hj, hlo, hhi⟩ := cut_laplace W hT hsu hut hM hB hα h₁ h₂ hx hy
  have he := cut_identity W hT hs ht xy.1 xy.2 ω hi hj
  have hcut : |cutDefect W η s u t xy.1 xy.2 ω| ≤ level / 2 * W.size η W.T := by
    apply le_of_not_gt
    intro hh
    exact hbad (mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hm, hh⟩⟩)
  have hu : Real.log (Real.pi * W.radius η ^ 2 * (N ^ 2 + 1 / (W.size η W.T * (κ / 2)))) /
      W.size η W.T ≤ level / 2 := by
    have hh₀ : 0 < Real.pi * W.radius η ^ 2 * (N ^ 2 + 1 / (W.size η W.T * (κ / 2))) :=
      mul_pos (mul_pos Real.pi_pos (sq_pos_of_pos (radius_pos W η hT)))
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (one_div_pos.2 (mul_pos hA (half_pos hk))))
    refine le_trans (div_le_div_of_nonneg_right (Real.log_le_log hh₀ ?_) hA.le) hE.2
    have hh : 1 / (W.size η W.T * (κ / 2)) ≤ 1 / (κ / 2) := by
      apply one_div_le_one_div_of_le (half_pos hk)
      exact le_mul_of_one_le_left (half_pos hk).le (size_ge_one W η _)
    calc
      _ ≤ Real.pi * W.radius η ^ 2 * (N ^ 2 + 1 / (κ / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by positivity)
      _ = D * W.radius η ^ 2 := by dsimp [D]; ring
  have habs : |cutDefect W η s u t xy.1 xy.2 ω / W.size η W.T| ≤ level / 2 := by
    rw [abs_div, abs_of_pos hA]
    exact (div_le_iff₀ hA).2 hcut
  change |W.landscape η s t xy.1 xy.2 ω - _| ≤ level
  rw [he]
  have hl := (neg_le_neg hE.1).trans (by simpa only [neg_div, neg_one_mul] using hlo)
  have hr := hhi.trans hu
  obtain ⟨hd₁, hd₂⟩ := abs_le.1 habs
  exact abs_le.2 ⟨by linarith only [hl, hd₁], by linarith only [hr, hd₂]⟩

end KPZ.KernelEstimates
