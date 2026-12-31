module

public import KPZ.Proofs.Sec05.Kernel.GaussianSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The integral before the bridge reaches the initial separation

The early part uses the distance to the lattice. On each later dyadic interval a coordinate
with speed comparable to the planar speed gives the one-dimensional estimate of
Step 2 of the proof of Proposition 5.6.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval

namespace KPZ.Kernel

@[expose] public noncomputable def movingWeight (l : ℝ≥0∞) (r : ℝ → ℝ) (z a : Plane) (s : ℝ) :=
  periodicGaussSum l (r s) (z + s • a) / s

private theorem measurable_movingWeight (l : ℝ≥0∞) {r : ℝ → ℝ} (hr : Measurable r)
    (z a : Plane) : Measurable (movingWeight l r z a) :=
  (measurable_periodicGaussSum l hr (by fun_prop)).div measurable_id

private theorem movingWeight_nonneg (l : ℝ≥0∞) (r : ℝ → ℝ) (z a : Plane) {s : ℝ}
    (hs : 0 ≤ s) : 0 ≤ movingWeight l r z a s :=
  div_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) hs

private theorem separation_lower (l : ℝ≥0∞) {ρ s : ℝ} (z a : Plane)
    (hρ : ρ ≤ torusNorm l z) (hs : 0 ≤ s) (ha : s * ‖a‖ ≤ ρ / 2) :
    ρ / 2 ≤ torusNorm l (z + s • a) := by
  have hne : (lattice l).Nonempty := ⟨0, ⟨0, by ext i; simp⟩⟩
  apply (Metric.le_infDist hne).2
  intro β hβ
  rw [dist_eq_norm]
  have h := hρ.trans (Metric.infDist_le_dist_of_mem (x := z) hβ)
  rw [dist_eq_norm] at h
  have he : z - β = (z + s • a - β) - s • a := by abel
  rw [he] at h
  have htriangle := norm_sub_le (z + s • a - β) (s • a)
  rw [norm_smul, Real.norm_of_nonneg hs] at htriangle
  linarith only [h, ha, htriangle]

private theorem slowly_moving_bound {B : ℝ} (hB : 0 ≤ B)
    (hgauss : ∀ {l : ℝ≥0∞} {r a : ℝ}, 1 ≤ l.toReal → 0 < r → r ≤ 1 / 2 →
      0 ≤ a → ∀ z, a ≤ torusNorm l z →
      periodicGaussSum l r z ≤ B * Real.exp (-a ^ 2 / (8 * r ^ 2)))
    {l : ℝ≥0∞} (hl : 1 ≤ l.toReal) {r : ℝ → ℝ} {z a : Plane} {ρ s : ℝ}
    (hρ₀ : 0 < ρ) (hρ : ρ ≤ torusNorm l z) (hs : 0 < s) (hr : 0 < r s)
    (hr₁ : r s ≤ 1 / 2) (hrs : r s ^ 2 ≤ s) (ha : s * ‖a‖ ≤ ρ / 2) :
    movingWeight l r z a s ≤ 32 * B / ρ ^ 2 := by
  have h := hgauss hl hr hr₁ (by positivity : 0 ≤ ρ / 2) (z + s • a)
    (separation_lower l z a hρ hs.le ha)
  have he : Real.exp (-(ρ / 2) ^ 2 / (8 * r s ^ 2)) ≤ 32 * s / ρ ^ 2 := by
    let x := (ρ / 2) ^ 2 / (8 * r s ^ 2)
    have hx : 0 < x := by dsimp only [x]; positivity
    have hex := Real.add_one_le_exp x
    have hx' : x ≤ Real.exp x := by linarith only [hex]
    rw [neg_div]
    change Real.exp (-x) ≤ _
    rw [Real.exp_neg]
    calc
      (Real.exp x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx hx'
      _ = 32 * r s ^ 2 / ρ ^ 2 := by
        dsimp only [x]
        field_simp [hr.ne', hρ₀.ne']
        ring
      _ ≤ _ := by gcongr
  unfold movingWeight
  apply (div_le_iff₀ hs).2
  calc
    _ ≤ B * Real.exp (-(ρ / 2) ^ 2 / (8 * r s ^ 2)) := h
    _ ≤ B * (32 * s / ρ ^ 2) := mul_le_mul_of_nonneg_left he hB
    _ = _ := by ring

private theorem exists_large_coord (a : Plane) : ∃ i : Fin 2, ‖a‖ / 2 ≤ |a i| := by
  by_contra! h
  have hpos : 0 < ‖a‖ := by linarith only [h 0, abs_nonneg (a 0)]
  have h₀ := pow_lt_pow_left₀ (h 0) (abs_nonneg (a 0)) (by decide : 2 ≠ 0)
  have h₁ := pow_lt_pow_left₀ (h 1) (abs_nonneg (a 1)) (by decide : 2 ≠ 0)
  rw [sq_abs] at h₀ h₁
  have he := EuclideanSpace.real_norm_sq_eq a
  rw [Fin.sum_univ_two] at he
  nlinarith only [h₀, h₁, he, sq_nonneg ‖a‖]

private theorem gauss1_mono {L b c : ℝ} (hL : 0 < L) (hb : 0 < b) (hbc : b ≤ c)
    (x : ℝ) : gauss1 L b x ≤ gauss1 L c x := by
  apply (summable_gauss1 hL hb x).tsum_le_tsum _ (summable_gauss1 hL (hb.trans_le hbc) x)
  intro k
  apply Real.exp_le_exp.mpr
  simp only [neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hb hbc

private theorem gauss1_affine_interval_le {L b c : ℝ} (hL : 1 ≤ L) (hb : 0 < b)
    (hb₁ : b ≤ 4) (hc : c ≠ 0) (x : ℝ) {u v : ℝ} (huv : u ≤ v) :
    (∫ s in u..v, gauss1 L b (x + s * c)) ≤
      |c|⁻¹ * (1 + (v - u) * |c| / L) * Real.sqrt (Real.pi * b) := by
  simp_rw [add_comm x, mul_comm _ c]
  rw [intervalIntegral.integral_comp_mul_add _ hc]
  rcases lt_or_gt_of_ne hc with hc₀ | hc₀
  · have h : c * v + x ≤ c * u + x :=
      add_le_add_left (mul_le_mul_of_nonpos_left huv hc₀.le) x
    have he := gauss1_interval_le hL hb hb₁ h
    rw [← neg_neg (∫ s in c * u + x..c * v + x, gauss1 L b s),
      ← intervalIntegral.integral_symm, smul_neg, ← neg_smul, smul_eq_mul, ← inv_neg,
      abs_of_neg hc₀]
    rw [show (v - u) * -c = (c * u + x) - (c * v + x) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (neg_nonneg.mpr hc₀.le))
  · have h : c * u + x ≤ c * v + x := by gcongr
    rw [smul_eq_mul, abs_of_pos hc₀, mul_assoc,
      show (v - u) * c = (c * v + x) - (c * u + x) by ring]
    exact mul_le_mul_of_nonneg_left (gauss1_interval_le hL hb hb₁ h) (inv_nonneg.mpr hc₀.le)

private theorem dyadic_chunk (B : ℝ) (hB : 0 ≤ B)
    (hGauss : ∀ {L b : ℝ}, 1 ≤ L → 0 < b → b ≤ 4 → ∀ x,
      0 ≤ gauss1 L b x ∧ gauss1 L b x ≤ 1 + B * b)
    {l : ℝ≥0∞} (hl : 1 ≤ l.toReal) {r : ℝ → ℝ} (hm : Measurable r)
    (z a : Plane) (i : Fin 2) (ha : 0 < |a i|) {σ b : ℝ}
    (hσ : 0 < σ) (hσb : σ ≤ b) (hb₂ : b ≤ 2 * σ) (hσ₁ : σ ≤ 1 / 2)
    (hr : ∀ s ∈ Ioc σ b, 0 < r s ∧ r s ^ 2 ≤ s) :
    (∫ s in σ..b, movingWeight l r z a s) ≤
      ((1 + 4 * B) * Real.sqrt (8 * Real.pi)) *
        (1 / (|a i| * Real.sqrt σ) + Real.sqrt σ / l.toReal) := by
  let L := l.toReal
  let c := a i
  let H := 1 + 4 * B
  have hL : 0 < L := zero_lt_one.trans_le hl
  have h₈ : 8 * σ ≤ 4 := by linarith only [hσ₁]
  have h₈₀ : 0 < 8 * σ := by positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let F (s : ℝ) := gauss1 L (8 * σ) (z i + s * c)
  have hc : c ≠ 0 := abs_ne_zero.mp ha.ne'
  have hF : IntervalIntegrable F volume σ (2 * σ) := by
    apply intervalIntegrable_iff.2
    have : IsFiniteMeasure (volume.restrict (uIoc σ (2 * σ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
    have hFm : Measurable F := measurable_gauss1 L measurable_const (by fun_prop)
    apply Integrable.mono' (integrable_const (1 + B * (8 * σ))) hFm.aestronglyMeasurable
    exact ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg (hGauss hl h₈₀ h₈ _).1]
      exact (hGauss hl h₈₀ h₈ _).2
  have hF₀ (s : ℝ) : 0 ≤ F s := (hGauss hl h₈₀ h₈ _).1
  have hmono (s : ℝ) (hs : s ∈ Ioc σ b) :
      movingWeight l r z a s ≤ (H / σ) * F s := by
    obtain ⟨hr₀, hr₂⟩ := hr s hs
    have hvar : 4 * r s ^ 2 ≤ 8 * σ := by linarith only [hr₂, hs.2, hb₂]
    have hb' : 4 * r s ^ 2 ≤ 4 := hvar.trans h₈
    have hb₀ : 0 < 4 * r s ^ 2 := by positivity
    have hproj (j : Fin 2) : (z + s • a) j = z j + s * a j := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hga (j : Fin 2) : 0 ≤ gauss1 L (4 * r s ^ 2) ((z + s • a) j) :=
      (hGauss hl hb₀ hb' _).1
    have hgb (j : Fin 2) : gauss1 L (4 * r s ^ 2) ((z + s • a) j) ≤ H :=
      (hGauss hl hb₀ hb' _).2.trans (by simpa only [H, mul_comm 4 B] using
        (add_le_add_right (mul_le_mul_of_nonneg_left hb' hB) 1))
    have hgf : gauss1 L (4 * r s ^ 2) ((z + s • a) i) ≤ F s := by
      rw [hproj]
      exact gauss1_mono hL hb₀ hvar _
    have hK : periodicGaussSum l (r s) (z + s • a) ≤ H * F s := by
      rw [periodicGaussSum_product hL hr₀]
      fin_cases i
      · rw [mul_comm H]
        exact mul_le_mul hgf (hgb 1) (hga 1) (hF₀ s)
      · exact mul_le_mul (hgb 0) hgf (hga 1) hH
    unfold movingWeight
    calc
      _ ≤ H * F s / s := div_le_div_of_nonneg_right hK (hσ.trans hs.1).le
      _ ≤ H * F s / σ := div_le_div_of_nonneg_left (mul_nonneg hH (hF₀ s)) hσ hs.1.le
      _ = _ := by ring
  have hsub : uIcc σ b ⊆ uIcc σ (2 * σ) := by
    rw [uIcc_of_le hσb, uIcc_of_le (hσb.trans hb₂)]
    exact Icc_subset_Icc_right hb₂
  have hFi := (hF.mono_set hsub).const_mul (H / σ)
  have hw : IntegrableOn (movingWeight l r z a) (Ioc σ b) := by
    exact hFi.1.mono' (measurable_movingWeight l hm z a).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => by
        rw [Real.norm_of_nonneg (movingWeight_nonneg l r z a (hσ.trans hs.1).le)]
        exact hmono s hs)
  have hfirst : (∫ s in σ..b, movingWeight l r z a s) ≤
      (H / σ) * ∫ s in σ..(2 * σ), F s := by
    rw [← intervalIntegral.integral_const_mul]
    apply le_trans _ (intervalIntegral.integral_mono_interval le_rfl hσb hb₂
      (ae_of_all _ fun s => mul_nonneg (div_nonneg hH hσ.le) (hF₀ s))
      (hF.const_mul _))
    rw [intervalIntegral.integral_of_le hσb, intervalIntegral.integral_of_le hσb]
    exact setIntegral_mono_on hw hFi.1 measurableSet_Ioc hmono
  have hbound := gauss1_affine_interval_le hl h₈₀ h₈ hc (z i)
    (show σ ≤ 2 * σ by linarith only [hσ])
  apply hfirst.trans ((mul_le_mul_of_nonneg_left hbound (div_nonneg hH hσ.le)).trans_eq _)
  rw [show 2 * σ - σ = σ by ring,
    show Real.pi * (8 * σ) = (8 * Real.pi) * σ by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 8 * Real.pi)]
  have hsqrt := Real.sqrt_pos.2 hσ
  have hsq := Real.sq_sqrt hσ.le
  change _ = H * Real.sqrt (8 * Real.pi) * _
  change _ = H * Real.sqrt (8 * Real.pi) * (1 / (|c| * Real.sqrt σ) + Real.sqrt σ / L)
  field_simp [hσ.ne', ha.ne', hL.ne', hsqrt.ne']
  rw [hsq]
  ring

private theorem moving_intervalIntegrable {l : ℝ≥0∞} (hl : 1 ≤ l.toReal)
    {r : ℝ → ℝ} (hm : Measurable r) (z a : Plane) {α b : ℝ} (hα : 0 < α) (hab : α ≤ b)
    (hr : ∀ s ∈ Ioc α b, 0 < r s ∧ r s ≤ 1) :
    IntervalIntegrable (movingWeight l r z a) volume α b := by
  obtain ⟨C, hC, h⟩ := periodicGaussSum_bound
  apply intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.2
  have : IsFiniteMeasure (volume.restrict (Ioc α b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  apply Integrable.mono' (integrable_const ((1 + C) / α))
    (measurable_movingWeight l hm z a).aestronglyMeasurable
  apply (ae_restrict_mem measurableSet_Ioc).mono
  intro s hs
  have hs₀ := hα.trans hs.1
  obtain ⟨hrs, hrs₁⟩ := hr s hs
  rw [Real.norm_of_nonneg (movingWeight_nonneg l r z a hs₀.le)]
  unfold movingWeight
  have hK := (h hl hrs hrs₁ (z + s • a)).2
  have hK' := hK.trans (add_le_add_right
    (mul_le_of_le_one_right hC (pow_le_one₀ hrs.le hrs₁)) 1)
  exact (div_le_div_of_nonneg_right hK' hs₀.le).trans
    (div_le_div_of_nonneg_left (by positivity) hα hs.1.le)

private theorem dyadic_arithmetic {σ c L : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hL : 0 < L) :
    1 / (c * Real.sqrt σ) + Real.sqrt σ / L ≤
      4 * ((-(1 / (c * Real.sqrt (2 * σ))) + Real.sqrt (2 * σ) / L) -
        (-(1 / (c * Real.sqrt σ)) + Real.sqrt σ / L)) := by
  have h₂ : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith only [this, Real.sqrt_nonneg (2 : ℝ)]
  have hs := Real.sqrt_pos.2 hσ
  have hroot : 4 / 3 * Real.sqrt σ ≤ Real.sqrt (2 * σ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right h₂ hs.le
  have hh : 1 / (c * Real.sqrt (2 * σ)) ≤ (3 / 4) * (1 / (c * Real.sqrt σ)) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (mul_pos hc hs)]
    have he := mul_le_mul_of_nonneg_left hroot (show 0 ≤ (3 / 4) * c by positivity)
    linarith only [he]
  have hk : Real.sqrt σ / L ≤ 4 * (Real.sqrt (2 * σ) / L - Real.sqrt σ / L) := by
    rw [← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hL.le
    linarith only [hroot, hs.le]
  linarith only [hh, hk]

private theorem far_integral_le (B : ℝ) (hB : 0 ≤ B)
    (hGauss : ∀ {L b : ℝ}, 1 ≤ L → 0 < b → b ≤ 4 → ∀ x,
      0 ≤ gauss1 L b x ∧ gauss1 L b x ≤ 1 + B * b)
    {l : ℝ≥0∞} (hl : 1 ≤ l.toReal) {r : ℝ → ℝ} (hm : Measurable r)
    (z a : Plane) (i : Fin 2) (ha : 0 < |a i|) {α b : ℝ}
    (hα : 0 < α) (hab : α ≤ b) (hb : b ≤ 1 / 2)
    (hr : ∀ s ∈ Ioc α b, 0 < r s ∧ r s ≤ 1 ∧ r s ^ 2 ≤ s) :
    (∫ s in α..b, movingWeight l r z a s) ≤
      (4 * ((1 + 4 * B) * Real.sqrt (8 * Real.pi))) *
        (1 / (|a i| * Real.sqrt α) + Real.sqrt (2 * b) / l.toReal) := by
  let L := l.toReal
  let c := |a i|
  let K := (1 + 4 * B) * Real.sqrt (8 * Real.pi)
  let p (k : ℕ) := 2 ^ k * α
  let q (k : ℕ) := min b (p k)
  let P (s : ℝ) := -(1 / (c * Real.sqrt s)) + Real.sqrt s / L
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hp₀ : p 0 = α := by simp [p]
  have hp (k : ℕ) : 0 < p k := by dsimp only [p]; positivity
  have hpstep (k : ℕ) : p (k + 1) = 2 * p k := by simp only [p, pow_succ]; ring
  have hpm : Monotone p := fun _ _ h => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) h) hα.le
  have hex : ∃ k : ℕ, b ≤ p k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b / α) (show (1 : ℝ) < 2 by norm_num)
    exact ⟨k, ((div_lt_iff₀ hα).1 hk).le⟩
  let N := Nat.find hex
  have hN : b ≤ p N := Nat.find_spec hex
  have hlt (k : ℕ) (hk : k < N) : p k < b := lt_of_not_ge (Nat.find_min hex hk)
  have hlast : p N ≤ 2 * b := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, hp₀]
      linarith only [hab, hα]
    · have h' := Nat.sub_lt h (by decide : 0 < 1)
      have hh := hlt (N - 1) h'
      have hN' : N - 1 + 1 = N := Nat.sub_add_cancel h
      rw [← hN', hpstep]
      linarith only [hh]
  have hq₀ : q 0 = α := by simp only [q, hp₀, min_eq_right hab]
  have hqN : q N = b := min_eq_left hN
  have hqm : Monotone q := fun _ _ hk => min_le_min_left b (hpm hk)
  have hqi (k : ℕ) : IntervalIntegrable (movingWeight l r z a) volume (q k) (q (k + 1)) := by
    have hb' : q (k + 1) ≤ b := min_le_left _ _
    have hα' : α ≤ q k := by rw [← hq₀]; exact hqm (Nat.zero_le k)
    apply moving_intervalIntegrable hl hm z a (hα.trans_le hα') (hqm (Nat.le_succ k))
    intro s hs
    have h := hr s ⟨hα'.trans_lt hs.1, hs.2.trans hb'⟩
    exact ⟨h.1, h.2.1⟩
  have hlocal (k : ℕ) (hk : k ∈ Finset.range N) :
      (∫ s in q k..q (k + 1), movingWeight l r z a s) ≤
        (4 * K) * (P (p (k + 1)) - P (p k)) := by
    have hp' := hlt k (Finset.mem_range.mp hk)
    have hq : q k = p k := min_eq_right hp'.le
    have hb₂ : q (k + 1) ≤ 2 * p k := hpstep k ▸ min_le_right _ _
    have hpk : p k ≤ 1 / 2 := hp'.le.trans hb
    have hle : p k ≤ q (k + 1) := hq ▸ hqm (Nat.le_succ k)
    rw [hq]
    have hchunk := dyadic_chunk B hB hGauss hl hm z a i ha (hp k) hle hb₂ hpk (by
      intro s hs
      have hh := hr s ⟨(hp₀ ▸ hpm (Nat.zero_le k)).trans_lt hs.1,
        hs.2.trans (min_le_left _ _)⟩
      exact ⟨hh.1, hh.2.2⟩)
    apply hchunk.trans
    have hh := mul_le_mul_of_nonneg_left (dyadic_arithmetic (hp k) ha hL) hK
    calc
      _ ≤ K * (4 * (P (p (k + 1)) - P (p k))) := by simpa only [hpstep, P] using hh
      _ = _ := by ring
  calc
    (∫ s in α..b, movingWeight l r z a s) =
        ∑ k ∈ Finset.range N, ∫ s in q k..q (k + 1), movingWeight l r z a s := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hqi k), hq₀, hqN]
    _ ≤ ∑ k ∈ Finset.range N, (4 * K) * (P (p (k + 1)) - P (p k)) :=
      Finset.sum_le_sum hlocal
    _ = (4 * K) * (P (p N) - P α) := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [hp₀] using (Finset.sum_range_sub (fun k => P (p k)) N)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hlast) hL.le
      have hpa : 0 ≤ Real.sqrt α / L := by positivity
      have hpn : 0 ≤ 1 / (c * Real.sqrt (p N)) := by positivity
      dsimp only [P]
      linarith only [ht, hpa, hpn]

private theorem near_integral_le (B : ℝ) (hB : 0 ≤ B)
    (hgauss : ∀ {l : ℝ≥0∞} {r a : ℝ}, 1 ≤ l.toReal → 0 < r → r ≤ 1 / 2 →
      0 ≤ a → ∀ z, a ≤ torusNorm l z →
      periodicGaussSum l r z ≤ B * Real.exp (-a ^ 2 / (8 * r ^ 2)))
    {l : ℝ≥0∞} (hl : 1 ≤ l.toReal) {r : ℝ → ℝ} (hm : Measurable r)
    {z a : Plane} {ρ b : ℝ} (hρ₀ : 0 < ρ) (hρ : ρ ≤ torusNorm l z)
    (hb : 0 ≤ b) (hb₂ : b ≤ ρ ^ 2) (ha : b * ‖a‖ ≤ ρ / 2)
    (hr : ∀ s ∈ Ioc 0 b, 0 < r s ∧ r s ≤ 1 / 2 ∧ r s ^ 2 ≤ s) :
    IntervalIntegrable (movingWeight l r z a) volume 0 b ∧
      (∫ s in (0 : ℝ)..b, movingWeight l r z a s) ≤ 32 * B := by
  let M := 32 * B / ρ ^ 2
  have hh (s : ℝ) (hs : s ∈ Ioc 0 b) : movingWeight l r z a s ≤ M := by
    obtain ⟨hr₀, hr₁, hr₂⟩ := hr s hs
    exact slowly_moving_bound hB hgauss hl hρ₀ hρ hs.1 hr₀ hr₁ hr₂
      ((mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans ha)
  have : IsFiniteMeasure (volume.restrict (Ioc 0 b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hi : IntegrableOn (movingWeight l r z a) (Ioc 0 b) := by
    apply Integrable.mono' (integrable_const M) (measurable_movingWeight l hm z a).aestronglyMeasurable
    apply (ae_restrict_mem measurableSet_Ioc).mono
    intro s hs
    rw [Real.norm_of_nonneg (movingWeight_nonneg l r z a hs.1.le)]
    exact hh s hs
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 hi, ?_⟩
  calc
    (∫ s in (0 : ℝ)..b, movingWeight l r z a s) ≤ ∫ _s in (0 : ℝ)..b, M := by
      rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
      exact setIntegral_mono_on hi (integrable_const M) measurableSet_Ioc hh
    _ ≤ _ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hb₂ (by dsimp only [M]; positivity)).trans_eq (by
        dsimp only [M]
        field_simp [hρ₀.ne'])

/-- Uniform integrability and the moving-pair bound of Step 2 of the proof of Proposition 5.6. The
hypotheses on the width are those used in this estimate, so the same bound applies at any terminal
time at most one. -/
public theorem moving_integral_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l.toReal → ∀ {r : ℝ → ℝ}, Measurable r →
      ∀ (z a : Plane) {ρ b : ℝ}, 0 ≤ b → b ≤ 1 / 2 → b ≤ ρ ^ 2 →
        0 ≤ ρ → ρ ≤ torusNorm l z →
        (∀ s ∈ Ioc 0 b, 0 < r s ∧ r s ≤ 1 / 2 ∧ r s ^ 2 ≤ s) →
        IntervalIntegrable (movingWeight l r z a) volume 0 b ∧
          (∫ s in (0 : ℝ)..b, movingWeight l r z a s) ≤ C := by
  obtain ⟨B, hB, hBg⟩ := periodicGaussSum_off_lattice
  obtain ⟨A, hA, hAg⟩ := gauss1_bound
  let K := 4 * ((1 + 4 * A) * Real.sqrt (8 * Real.pi))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨32 * B + 5 * K, by positivity, ?_⟩
  intro l hl r hm z a ρ b hb hb₁ hb₂ hρ hρz hr
  rcases hb.eq_or_lt with rfl | hb₀
  · exact ⟨IntervalIntegrable.refl, by rw [intervalIntegral.integral_same]; positivity⟩
  have hρ₀ : 0 < ρ := by
    by_contra! h
    have hh := le_antisymm h hρ
    subst ρ
    simp only [zero_pow (by decide : 2 ≠ 0)] at hb₂
    exact hb₀.not_ge hb₂
  by_cases ha : b * ‖a‖ ≤ ρ / 2
  · obtain ⟨hi, hle⟩ := near_integral_le B hB hBg hl hm hρ₀ hρz hb₀.le hb₂ ha hr
    exact ⟨hi, hle.trans (by linarith only [hK])⟩
  have han : 0 < ‖a‖ := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos hb₀.le h
    linarith only [not_le.mp ha, hh, hρ₀]
  let α := ρ / 2 / ‖a‖
  have hα : 0 < α := by dsimp only [α]; positivity
  have hab : α ≤ b := (div_le_iff₀ han).2 (not_le.mp ha).le
  have hαa : α * ‖a‖ = ρ / 2 := div_mul_cancel₀ _ han.ne'
  obtain ⟨hi, hnear⟩ := near_integral_le B hB hBg hl hm hρ₀ hρz hα.le (hab.trans hb₂)
    hαa.le (fun s hs => hr s ⟨hs.1, hs.2.trans hab⟩)
  obtain ⟨i, hia⟩ := exists_large_coord a
  have hia₀ : 0 < |a i| := (by positivity : 0 < ‖a‖ / 2).trans_le hia
  have hw (s : ℝ) (hs : s ∈ Ioc α b) : 0 < r s ∧ r s ≤ 1 ∧ r s ^ 2 ≤ s := by
    obtain ⟨hp, hu, hq⟩ := hr s ⟨hα.trans hs.1, hs.2⟩
    exact ⟨hp, hu.trans (by norm_num), hq⟩
  have hj := moving_intervalIntegrable hl hm z a hα hab fun s hs =>
    ⟨(hw s hs).1, (hw s hs).2.1⟩
  have hfar := far_integral_le A hA hAg hl hm z a i hia₀ hα hab hb₁ hw
  have hsqrt : Real.sqrt α ≤ ρ := (Real.sqrt_le_iff).2 ⟨hρ, hab.trans hb₂⟩
  have hprod : 1 / 4 ≤ |a i| * Real.sqrt α := by
    have hs := Real.sqrt_pos.2 hα
    have hmul := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ ‖a‖ * Real.sqrt α by positivity)
    rw [show ‖a‖ * Real.sqrt α * Real.sqrt α = α * ‖a‖ by
      rw [mul_assoc, ← sq, Real.sq_sqrt hα.le, mul_comm], hαa] at hmul
    have hg : 1 / 2 ≤ ‖a‖ * Real.sqrt α := by
      apply (le_of_mul_le_mul_right _ hρ₀)
      linarith only [hmul]
    have hh := mul_le_mul_of_nonneg_right hia hs.le
    linarith only [hg, hh]
  have hterm₁ : 1 / (|a i| * Real.sqrt α) ≤ 4 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hprod]
  have hterm₂ : Real.sqrt (2 * b) / l.toReal ≤ 1 := by
    apply (div_le_one₀ (zero_lt_one.trans_le hl)).2
    apply le_trans _ hl
    exact (Real.sqrt_le_iff).2 ⟨zero_le_one, by linarith only [hb₁]⟩
  refine ⟨hi.trans hj, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  have hsum : 1 / (|a i| * Real.sqrt α) + Real.sqrt (2 * b) / l.toReal ≤ 5 := by
    linarith only [hterm₁, hterm₂]
  exact add_le_add hnear (hfar.trans ((mul_le_mul_of_nonneg_left hsum hK).trans_eq (mul_comm K 5)))

end KPZ.Kernel
