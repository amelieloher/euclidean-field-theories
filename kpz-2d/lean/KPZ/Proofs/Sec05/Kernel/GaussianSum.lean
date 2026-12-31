module

public import KPZ.Statements.Sec05.Gauss
import KPZ.Proofs.Sec05.Grid.Heat
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Periodic Gaussian bounds for the moving endpoint

The periodised planar Gaussian factors into one-dimensional sums. Centering in a lattice
cell singles out the unit leading coefficient used in Step 3 of the proof of Proposition 5.6.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace KPZ.Kernel

@[expose] public noncomputable def gauss1 (L b x : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-(x - L * (k : ℝ)) ^ 2 / b)

private theorem centered_scalar {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ∃ k : ℤ, |x - L * (k : ℝ)| ≤ L / 2 := by
  let k := ⌊x / L + 1 / 2⌋
  have ha := Int.floor_le (x / L + 1 / 2)
  have hb := Int.lt_floor_add_one (x / L + 1 / 2)
  refine ⟨k, abs_le.2 ⟨?_, ?_⟩⟩
  · have h := (le_div_iff₀ hL).mp (show (k : ℝ) - 1 / 2 ≤ x / L by linarith only [ha])
    linarith only [h]
  · have h := (div_le_iff₀ hL).mp (show x / L ≤ (k : ℝ) + 1 / 2 by linarith only [hb])
    linarith only [h]

private theorem centered_lower {L y : ℝ} (hL : 0 < L) (hy : |y| ≤ L / 2) (k : ℤ) :
    L / 2 * |(k : ℝ)| ≤ |y - L * (k : ℝ)| := by
  by_cases hk : k = 0
  · simpa only [hk, Int.cast_zero, abs_zero, mul_zero] using abs_nonneg (y - L * (k : ℝ))
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have ht := abs_sub y (y - L * (k : ℝ))
  rw [show y - (y - L * (k : ℝ)) = L * (k : ℝ) by ring, abs_mul, abs_of_pos hL] at ht
  nlinarith only [ht, hy, mul_le_mul_of_nonneg_left hk₁ hL.le]

private theorem gauss1_shift (L b x : ℝ) (j : ℤ) :
    gauss1 L b (x + L * j) = gauss1 L b x := by
  unfold gauss1
  rw [← (Equiv.addRight j).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.coe_addRight, Int.cast_add]
  congr 2
  ring

private theorem centered_term_le {L b y : ℝ} (hL : 0 < L) (hb : 0 < b)
    (hy : |y| ≤ L / 2) (k : ℤ) :
    Real.exp (-(y - L * (k : ℝ)) ^ 2 / b) ≤
      Real.exp (-(L ^ 2 / (4 * b)) * (|k|.toNat : ℝ)) := by
  have h := pow_le_pow_left₀ (by positivity) (centered_lower hL hy k) 2
  rw [sq_abs] at h
  have hk : (|k|.toNat : ℝ) = |(k : ℝ)| := by
    exact_mod_cast (Int.toNat_of_nonneg (abs_nonneg k))
  have hk₂ : |(k : ℝ)| ≤ |(k : ℝ)| ^ 2 := by
    rw [← hk]
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) |k|.toNat
  apply Real.exp_le_exp.mpr
  rw [hk, ← neg_div, div_mul_eq_mul_div, ← div_div]
  apply div_le_div_of_nonneg_right _ hb.le
  nlinarith only [h, mul_le_mul_of_nonneg_left hk₂ (sq_nonneg L)]

public theorem summable_gauss1 {L b : ℝ} (hL : 0 < L) (hb : 0 < b) (x : ℝ) :
    Summable fun k : ℤ => Real.exp (-(x - L * (k : ℝ)) ^ 2 / b) := by
  obtain ⟨j, hj⟩ := centered_scalar hL x
  let y := x - L * (j : ℝ)
  let q := Real.exp (-(L ^ 2 / (4 * b)))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hnat : Summable fun k : ℕ => q ^ k :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq
  have hint : Summable fun k : ℤ => q ^ |k|.toNat := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hnat, by simpa using hnat⟩
  apply (Equiv.addRight j).summable_iff.mp
  apply hint.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
  rw [← Real.exp_nat_mul]
  have harg : x - L * ((k + j : ℤ) : ℝ) = y - L * (k : ℝ) := by
    simp only [y, Int.cast_add]
    ring
  simpa only [Equiv.coe_addRight, harg, q, mul_comm (|k|.toNat : ℝ)] using
    centered_term_le hL hb hj k

private noncomputable def latticeEquiv (l : ℝ≥0∞) (hl : l.toReal ≠ 0) :
    (Fin 2 → ℤ) ≃ lattice l := Equiv.ofInjective
  (fun m => l.toReal • (WithLp.toLp 2 fun i => (m i : ℝ)) : (Fin 2 → ℤ) → Plane)
  (by
    intro m k h
    funext i
    have hc := congrArg (fun z : Plane => z i) h
    change l.toReal * (m i : ℝ) = l.toReal * (k i : ℝ) at hc
    exact_mod_cast mul_left_cancel₀ hl hc)

public theorem periodicGaussSum_product {l : ℝ≥0∞} (hl : 0 < l.toReal)
    {r : ℝ} (hr : 0 < r) (z : Plane) :
    periodicGaussSum l r z = gauss1 l.toReal (4 * r ^ 2) (z 0) *
      gauss1 l.toReal (4 * r ^ 2) (z 1) := by
  let b := 4 * r ^ 2
  let f (i : Fin 2) (j : ℤ) := Real.exp (-(z i - l.toReal * (j : ℝ)) ^ 2 / b)
  have hb : 0 < b := by dsimp only [b]; positivity
  have hs (i : Fin 2) : Summable (f i) := summable_gauss1 hl hb _
  have h (m : Fin 2 → ℤ) :
      Real.exp (-‖z - (latticeEquiv l hl.ne' m : Plane)‖ ^ 2 / (4 * r ^ 2)) =
        f 0 (m 0) * f 1 (m 1) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hc (i : Fin 2) : (z - (latticeEquiv l hl.ne' m : Plane)) i =
        z i - l.toReal * (m i : ℝ) := rfl
    simp only [hc, f, ← Real.exp_add, b]
    congr 1
    ring
  unfold periodicGaussSum gauss1
  rw [← (latticeEquiv l hl.ne').tsum_eq]
  simp_rw [h]
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  exact (tsum_mul_tsum_of_summable_norm (hs 0).norm (hs 1).norm).symm

/-- At small variance, the contribution outside the nearest scalar lattice point is of order
the variance, uniformly for side lengths at least one. -/
public theorem gauss1_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L b : ℝ}, 1 ≤ L → 0 < b → b ≤ 4 → ∀ x,
      0 ≤ gauss1 L b x ∧ gauss1 L b x ≤ 1 + B * b := by
  let Q := Real.exp (-(1 / 16 : ℝ))
  have hQ : Q < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨8 / (1 - Q), by positivity, ?_⟩
  intro L b hL hb hb₁ x
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨j, hj⟩ := centered_scalar hL₀ x
  let y := x - L * (j : ℝ)
  let q := Real.exp (-(L ^ 2 / (4 * b)))
  have hq₀ : 0 ≤ q := (Real.exp_pos _).le
  have hqQ : q ≤ Q := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith only [hb₁, pow_le_pow_left₀ zero_le_one hL 2]
  have hq₁ : q < 1 := hqQ.trans_lt hQ
  let F (k : ℤ) := q ^ |k|.toNat
  have hs : Summable F := by
    have hg := summable_geometric_of_lt_one hq₀ hq₁
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa [F] using hg, by simpa [F] using hg⟩
  have heven : Function.Even F := fun k => by simp [F]
  have hseries : (∑' k : ℤ, F k) = 1 + 2 * q / (1 - q) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hs]
    have hp := tsum_pnat_eq_tsum_succ (f := fun k : ℕ => F (k : ℤ))
    change F 0 + 2 • (∑' k : ℕ+, (fun k : ℕ => F (k : ℤ)) k) = _
    rw [hp]
    have hF (k : ℕ) : F (k : ℤ) = q ^ k := by simp [F]
    simp only [show F 0 = 1 by simp [F], hF, pow_succ, tsum_mul_right,
      tsum_geometric_of_lt_one hq₀ hq₁, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hcenter : gauss1 L b x = gauss1 L b y := by
    rw [← gauss1_shift L b y j]
    congr 1
    exact (sub_add_cancel _ _).symm
  have hqsmall : q ≤ 4 * b := by
    have hpos : 0 < L ^ 2 / (4 * b) := by positivity
    have hex := Real.add_one_le_exp (L ^ 2 / (4 * b))
    have hle : L ^ 2 / (4 * b) ≤ Real.exp (L ^ 2 / (4 * b)) := by linarith only [hex]
    change Real.exp (-(L ^ 2 / (4 * b))) ≤ _
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc
      1 ≤ L ^ 2 := by nlinarith only [pow_le_pow_left₀ zero_le_one hL 2]
      _ = 4 * b * (L ^ 2 / (4 * b)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  refine ⟨tsum_nonneg fun _ => (Real.exp_pos _).le, ?_⟩
  rw [hcenter]
  calc
    gauss1 L b y ≤ ∑' k : ℤ, F k := by
      apply (summable_gauss1 hL₀ hb y).tsum_le_tsum _ hs
      intro k
      simpa only [F, q, ← Real.exp_nat_mul, mul_comm (|k|.toNat : ℝ)] using
        centered_term_le hL₀ hb hj k
    _ = 1 + 2 * q / (1 - q) := hseries
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      apply add_le_add_right
      apply div_le_div₀ (by positivity) _ (sub_pos.mpr hQ) (sub_le_sub_left hqQ _)
      linarith only [hqsmall]

/-- Only one planar Gaussian can contribute a leading term of size one. -/
public theorem periodicGaussSum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞} {r : ℝ}, 1 ≤ l.toReal → 0 < r → r ≤ 1 → ∀ z,
      0 ≤ periodicGaussSum l r z ∧ periodicGaussSum l r z ≤ 1 + C * r ^ 2 := by
  obtain ⟨B, hB, hgauss⟩ := gauss1_bound
  refine ⟨8 * B + 16 * B ^ 2, by positivity, ?_⟩
  intro l r hl hr hr₁ z
  have hb : 4 * r ^ 2 ≤ 4 := by nlinarith only [pow_le_pow_left₀ hr.le hr₁ 2]
  have h₀ := hgauss hl (by positivity : 0 < 4 * r ^ 2) hb (z 0)
  have h₁ := hgauss hl (by positivity : 0 < 4 * r ^ 2) hb (z 1)
  rw [periodicGaussSum_product (zero_lt_one.trans_le hl) hr]
  refine ⟨mul_nonneg h₀.1 h₁.1, ?_⟩
  calc
    _ ≤ (1 + B * (4 * r ^ 2)) ^ 2 := by
      rw [pow_two (1 + B * (4 * r ^ 2))]
      exact mul_le_mul h₀.2 h₁.2 h₁.1 (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr₁ 2)
        (show 0 ≤ B ^ 2 * r ^ 2 by positivity)
      nlinarith only [hh]

public theorem measurable_gauss1 {A : Type*} [MeasurableSpace A] (L : ℝ)
    {b x : A → ℝ} (hb : Measurable b) (hx : Measurable x) :
    Measurable fun a => gauss1 L (b a) (x a) := by
  apply Measurable.tsum
  intro k
  fun_prop

public theorem measurable_periodicGaussSum {A : Type*} [MeasurableSpace A] (l : ℝ≥0∞)
    {r : A → ℝ} {z : A → Plane} (hr : Measurable r) (hz : Measurable z) :
    Measurable fun a => periodicGaussSum l (r a) (z a) := by
  let f (m : Fin 2 → ℤ) : lattice l := ⟨_, ⟨m, rfl⟩⟩
  have : Countable (lattice l) := Function.Surjective.countable (f := f) (by
    rintro ⟨x, ⟨m, rfl⟩⟩
    exact ⟨m, rfl⟩)
  apply Measurable.tsum
  intro k
  fun_prop

private theorem summable_plane {l : ℝ≥0∞} (hl : 0 < l.toReal) {r : ℝ} (hr : 0 < r)
    (z : Plane) :
    Summable fun β : lattice l => Real.exp (-‖z - (β : Plane)‖ ^ 2 / (4 * r ^ 2)) := by
  have ht : 0 < 2 * r ^ 2 := by positivity
  have h := (grid_summable_heat hl ht z).mul_left (2 * Real.pi * (2 * r ^ 2))
  refine h.congr fun β => ?_
  rw [heatKernel, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  congr 2
  ring

/-- Keeping half of the Gaussian exponent gives uniform decay away from the lattice. -/
public theorem periodicGaussSum_off_lattice :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {l : ℝ≥0∞} {r a : ℝ}, 1 ≤ l.toReal → 0 < r → r ≤ 1 / 2 →
      0 ≤ a → ∀ z, a ≤ torusNorm l z →
      periodicGaussSum l r z ≤ B * Real.exp (-a ^ 2 / (8 * r ^ 2)) := by
  obtain ⟨C, hC, hgauss⟩ := periodicGaussSum_bound
  refine ⟨1 + C, by positivity, ?_⟩
  intro l r a hl hr hr₁ ha z hz
  let R := Real.sqrt 2 * r
  have hR : 0 < R := by dsimp only [R]; positivity
  have hR₂ : R ^ 2 = 2 * r ^ 2 := by
    dsimp only [R]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := by
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hR₁ : R ≤ 1 := by
    calc
      R ≤ 2 * (1 / 2) := mul_le_mul hsqrt hr₁ hr.le (by norm_num)
      _ = 1 := by norm_num
  have hL : 0 < l.toReal := zero_lt_one.trans_le hl
  have hb (β : lattice l) : a ≤ ‖z - (β : Plane)‖ := hz.trans (by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem β.property)
  calc
    periodicGaussSum l r z ≤ Real.exp (-a ^ 2 / (8 * r ^ 2)) * periodicGaussSum l R z := by
      unfold periodicGaussSum
      rw [← tsum_mul_left]
      apply (summable_plane hL hr z).tsum_le_tsum _ ((summable_plane hL hR z).mul_left _)
      intro β
      rw [← Real.exp_add, hR₂]
      apply Real.exp_le_exp.mpr
      have hh := pow_le_pow_left₀ ha (hb β) 2
      have hd : 0 < 8 * r ^ 2 := by positivity
      have he := div_le_div_of_nonneg_right hh hd.le
      rw [show 4 * (2 * r ^ 2) = 8 * r ^ 2 by ring,
        show -‖z - (β : Plane)‖ ^ 2 / (4 * r ^ 2) =
          -(2 * (‖z - (β : Plane)‖ ^ 2 / (8 * r ^ 2))) by ring]
      simpa only [neg_div] using (show
        -(2 * (‖z - (β : Plane)‖ ^ 2 / (8 * r ^ 2))) ≤
          -(a ^ 2 / (8 * r ^ 2)) + -(‖z - (β : Plane)‖ ^ 2 / (8 * r ^ 2))
        by linarith only [he])
    _ ≤ _ := by
      rw [mul_comm (1 + C)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (hgauss hl hR hR₁ z).2.trans (add_le_add_right
        (mul_le_of_le_one_right hC (pow_le_one₀ hR.le hR₁)) 1)

private theorem gauss1_intervalIntegrable {L b : ℝ} (hL : 1 ≤ L) (hb : 0 < b)
    (hb₁ : b ≤ 4) (x y : ℝ) : IntervalIntegrable (gauss1 L b) volume x y := by
  obtain ⟨B, _, hB⟩ := gauss1_bound
  apply intervalIntegrable_iff.2
  have : IsFiniteMeasure (volume.restrict (uIoc x y)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  apply Integrable.mono' (integrable_const (1 + B * b))
    (measurable_gauss1 L measurable_const measurable_id).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    change ‖gauss1 L b z‖ ≤ _
    rw [Real.norm_of_nonneg (hB hL hb hb₁ z).1]
    exact (hB hL hb hb₁ z).2

private theorem gauss1_period_integral {L b : ℝ} (hL : 1 ≤ L) (hb : 0 < b)
    (hb₁ : b ≤ 4) : (∫ x in (0 : ℝ)..L, gauss1 L b x) = Real.sqrt (Real.pi * b) := by
  let G := AddSubgroup.zmultiples L
  let f (x : ℝ) := Real.exp (-b⁻¹ * x ^ 2)
  let F (x : ℝ) := ENNReal.ofReal (f x)
  have f_nonneg (x : ℝ) : 0 ≤ f x := (Real.exp_pos _).le
  have hf : Integrable f := integrable_exp_neg_mul_sq (inv_pos.mpr hb)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let e : ℤ ≃ G := Equiv.ofInjective (fun k : ℤ => k • L) (by
    intro i j h
    change i • L = j • L at h
    rw [zsmul_eq_mul, zsmul_eq_mul] at h
    exact_mod_cast mul_right_cancel₀ hL₀.ne' h)
  have hdom := isAddFundamentalDomain_Ioc hL₀ (0 : ℝ)
  let : VAddInvariantMeasure G ℝ volume :=
    ⟨fun c s _ => measure_preimage_add _ _ _⟩
  have hsum : (∫⁻ x, F x) = ∑' k : ℤ, ∫⁻ x in Ioc 0 L, F (x - L * k) := by
    rw [hdom.lintegral_eq_tsum' F, ← e.tsum_eq]
    simp only [zero_add]
    refine tsum_congr fun k => ?_
    have he : (e k : ℝ) = k • L := rfl
    congr 1
    funext x
    change F (-(e k : ℝ) + x) = _
    congr 1
    rw [he, zsmul_eq_mul]
    ring
  have hnon (x : ℝ) : 0 ≤ gauss1 L b x := tsum_nonneg fun _ => (Real.exp_pos _).le
  rw [intervalIntegral.integral_of_le hL₀.le]
  have hi := (gauss1_intervalIntegrable hL hb hb₁ 0 L).1
  apply ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnon) (Real.sqrt_nonneg _) |>.mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnon)]
  have he (x : ℝ) : ENNReal.ofReal (gauss1 L b x) = ∑' k : ℤ, F (x - L * k) := by
    have H (k : ℤ) : f (x - L * k) = Real.exp (-(x - L * k) ^ 2 / b) := by
      unfold f
      congr 1
      ring
    simp only [F, H, gauss1]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
      (summable_gauss1 hL₀ hb x)
  simp_rw [he]
  rw [lintegral_tsum (f := fun (k : ℤ) x => F (x - L * k)) (fun k => (show Measurable (fun x => F (x - L * k)) by
    unfold F f; fun_prop).aemeasurable), ← hsum,
    ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ f_nonneg)]
  simp only [f, integral_gaussian, div_inv_eq_mul]

/-- Integration along one scalar period gives the mass of a single Gaussian, regardless of the
starting phase. Covering a longer interval with whole periods gives the bound in Step 2 of the proof
of Proposition 5.6. -/
public theorem gauss1_interval_le {L b : ℝ} (hL : 1 ≤ L) (hb : 0 < b) (hb₁ : b ≤ 4)
    {x y : ℝ} (hxy : x ≤ y) :
    (∫ z in x..y, gauss1 L b z) ≤ (1 + (y - x) / L) * Real.sqrt (Real.pi * b) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hp : Function.Periodic (gauss1 L b) L := fun z => by
    simpa only [Int.cast_one, mul_one] using gauss1_shift L b z 1
  let k := ⌈(y - x) / L⌉
  have hk : y ≤ x + k • L := by
    rw [zsmul_eq_mul]
    have h := (div_le_iff₀ hL₀).1 (Int.le_ceil ((y - x) / L))
    linarith only [h]
  have hh : (∫ z in x..y, gauss1 L b z) ≤ ∫ z in x..x + k • L, gauss1 L b z :=
    intervalIntegral.integral_mono_interval le_rfl hxy hk
      (ae_of_all _ fun z => tsum_nonneg fun _ => (Real.exp_pos _).le)
      (gauss1_intervalIntegrable hL hb hb₁ _ _)
  rw [hp.intervalIntegral_add_zsmul_eq k x (gauss1_intervalIntegrable hL hb hb₁),
    hp.intervalIntegral_add_eq x 0, zero_add, gauss1_period_integral hL hb hb₁, zsmul_eq_mul] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have := Int.ceil_lt_add_one ((y - x) / L)
  linarith only [this]

end KPZ.Kernel
