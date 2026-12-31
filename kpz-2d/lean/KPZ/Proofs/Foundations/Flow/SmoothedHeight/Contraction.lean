module

public import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Semigroup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform contraction of periodic heat averages

On a fixed positive finite torus, representatives of centres can be chosen within a
bounded distance of any prescribed point. A Gaussian at half the time and at the
prescribed point is a common lower bound, up to a constant, for all translated Gaussian
rows acting on periodic functions. This proves the exponential contraction used in
Step 1 of the proof of Lemma 7.1.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.HeightHeat

private theorem near_lattice (l : ℝ≥0∞) (hl : 0 < l.toReal) (x : Plane) :
    ∃ a ∈ lattice l, ‖x - a‖ ≤ 2 * l.toReal := by
  let m (i : Fin 2) : ℤ := ⌊x i / l.toReal⌋
  let a : Plane := l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))
  have ha : a ∈ lattice l := ⟨m, rfl⟩
  have hx (i : Fin 2) : |(x - a) i| ≤ l.toReal := by
    have h₁ := (le_div_iff₀ hl).mp (Int.floor_le (x i / l.toReal))
    have h₂ := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one (x i / l.toReal))
    simp only [abs_le, PiLp.sub_apply, a, PiLp.smul_apply, smul_eq_mul, m]
    constructor <;> nlinarith only [h₁, h₂, hl]
  refine ⟨a, ha, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  nlinarith only [sq_abs ((x - a) 0), sq_abs ((x - a) 1),
    pow_le_pow_left₀ (abs_nonneg _) (hx 0) 2, pow_le_pow_left₀ (abs_nonneg _) (hx 1) 2,
    sq_nonneg l.toReal]

private theorem gaussian_row_le {a R : ℝ} (ha : 1 / 4 ≤ a)
    {x y : Plane} (hxy : ‖x - y‖ ≤ R) (z : Plane) :
    heatKernel a (x - z) ≤ (2 * Real.exp (2 * R ^ 2)) * heatKernel (2 * a) (y - z) := by
  have ha' : 0 < a := by linarith
  have hnorm := norm_add_le (y - x) (x - z)
  rw [sub_add_sub_cancel, norm_sub_rev y x] at hnorm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans (add_le_add_left hxy _)) 2
  have hdist : ‖y - z‖ ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * R ^ 2 := by
    nlinarith only [hsq, sq_nonneg (‖x - z‖ - R)]
  have he : -‖x - z‖ ^ 2 / (2 * a) ≤ 2 * R ^ 2 + -‖y - z‖ ^ 2 / (2 * (2 * a)) := by
    have h := (div_le_div_iff_of_pos_right (show 0 < 4 * a by positivity)).mpr hdist
    rw [add_div] at h
    have hh : R ^ 2 / (2 * a) ≤ 2 * R ^ 2 := by
      apply (div_le_iff₀ (show 0 < 2 * a by positivity)).mpr
      nlinarith only [mul_nonneg (sq_nonneg R) (show 0 ≤ 4 * a - 1 by linarith)]
    linarith only [h, hh,
      show 2 * ‖x - z‖ ^ 2 / (4 * a) = ‖x - z‖ ^ 2 / (2 * a) by ring,
      show 2 * R ^ 2 / (4 * a) = R ^ 2 / (2 * a) by ring,
      show -‖y - z‖ ^ 2 / (2 * (2 * a)) = -(‖y - z‖ ^ 2 / (4 * a)) by ring,
      show -‖x - z‖ ^ 2 / (2 * a) = -(‖x - z‖ ^ 2 / (2 * a)) by ring]
  unfold heatKernel
  rw [show 2 * Real.exp (2 * R ^ 2) *
      ((2 * Real.pi * (2 * a))⁻¹ * Real.exp (-‖y - z‖ ^ 2 / (2 * (2 * a)))) =
      (2 * Real.pi * a)⁻¹ * Real.exp (2 * R ^ 2 + -‖y - z‖ ^ 2 / (2 * (2 * a))) by
    rw [Real.exp_add]
    field_simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

/-- A comparison constant for the shorter and longer Gaussian rows on periodic data. -/
@[expose] def heatRowConstant (l : ℝ≥0∞) : ℝ :=
  2 * Real.exp (2 * (2 * l.toReal) ^ 2)

theorem heatRowConstant_gt_one (l : ℝ≥0∞) : 1 < heatRowConstant l := by
  have h := Real.one_le_exp (show 0 ≤ 2 * (2 * l.toReal) ^ 2 by positivity)
  unfold heatRowConstant
  linarith

theorem heatAverage_compare_times {l : ℝ≥0∞} (hl : 0 < l.toReal)
    {g : Plane → ℝ} (hm : Measurable g) (hp : IsPeriodic l g)
    {B : ℝ} (hg : ∀ z, |g z| ≤ B) (hn : ∀ z, 0 ≤ g z)
    {a : ℝ} (ha : 1 / 4 ≤ a) (x y : Plane) :
    heatAverage a g x ≤ heatRowConstant l * heatAverage (2 * a) g y := by
  obtain ⟨w, hw, hnear⟩ := near_lattice l hl (x - y)
  have he := heatAverage_periodic a hp w hw (x - w)
  rw [sub_add_cancel] at he
  rw [he, heatAverage, heatAverage, ← integral_const_mul]
  have ha' : 0 < a := by linarith
  refine integral_mono (heatAverage_integrable hm hg ha' _) ((heatAverage_integrable hm hg
    (show 0 < 2 * a by positivity) y).const_mul _) fun z => ?_
  have hxy : ‖x - w - y‖ ≤ 2 * l.toReal := by
    convert hnear using 2
    abel
  have hz := gaussian_row_le ha hxy z
  change heatKernel a (x - w - z) * g z ≤ heatRowConstant l * (heatKernel (2 * a) (y - z) * g z)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (hn z)

private theorem bounded_osc_range {g : Plane → ℝ} {K D : ℝ} (hg : ∀ x, |g x| ≤ K)
    (hD : ∀ x y, |g x - g y| ≤ D) :
    ∃ a b : ℝ, (∀ x, a ≤ g x) ∧ (∀ x, g x ≤ b) ∧ b - a ≤ D := by
  have hlo : BddBelow (range g) := ⟨-K, by
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (hg x)).1⟩
  have hhi : BddAbove (range g) := ⟨K, by
    rintro _ ⟨x, rfl⟩
    exact (abs_le.mp (hg x)).2⟩
  have hne : (range g).Nonempty := range_nonempty _
  refine ⟨sInf (range g), sSup (range g), fun x => csInf_le hlo (mem_range_self x),
    fun x => le_csSup hhi (mem_range_self x), ?_⟩
  have h (x : Plane) : sSup (range g) ≤ g x + D :=
    csSup_le hne (by rintro _ ⟨y, rfl⟩; linarith only [(abs_le.mp (hD y x)).2])
  have h' : sSup (range g) - D ≤ sInf (range g) :=
    le_csInf hne (by rintro _ ⟨x, rfl⟩; linarith only [h x])
  linarith only [h']

private theorem contraction_interval {l : ℝ≥0∞} (hl : 0 < l.toReal)
    {g : Plane → ℝ} (hm : Measurable g) (hp : IsPeriodic l g) {K A B : ℝ}
    (hK : ∀ x, |g x| ≤ K) (hA : ∀ x, A ≤ g x) (hB : ∀ x, g x ≤ B) (x : Plane) :
    let α := (heatRowConstant l)⁻¹
    (1 - α) * A ≤ heatAverage 1 g x - α * heatAverage (1 / 2) g 0 ∧
      heatAverage 1 g x - α * heatAverage (1 / 2) g 0 ≤ (1 - α) * B := by
  let M := heatRowConstant l
  let α := M⁻¹
  have hM : 0 < M := lt_trans zero_lt_one (heatRowConstant_gt_one l)
  obtain ⟨w, hw, hnear⟩ := near_lattice l hl x
  have he := heatAverage_periodic 1 hp w hw (x - w)
  rw [sub_add_cancel] at he
  let k (z : Plane) := heatKernel 1 (x - w - z) - α * heatKernel (1 / 2) (0 - z)
  have hk (z : Plane) : 0 ≤ k z := by
    have hz := gaussian_row_le (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)
      (show ‖(0 : Plane) - (x - w)‖ ≤ 2 * l.toReal by rwa [zero_sub, norm_neg]) z
    have htime : 2 * (1 / 2 : ℝ) = 1 := by norm_num
    rw [htime] at hz
    dsimp only [k, α]
    apply sub_nonneg.mpr
    rw [← div_eq_inv_mul]
    rw [div_le_iff₀ hM, mul_comm]
    exact hz
  have hi : Integrable k := (kernel_integrable one_pos (x - w)).sub
    ((kernel_integrable (show (0 : ℝ) < 1 / 2 by norm_num) 0).const_mul α)
  have hki : Integrable (fun z => k z * g z) := by
    have h₁ := heatAverage_integrable hm hK one_pos (x - w)
    have h₂ := heatAverage_integrable hm hK (show (0 : ℝ) < 1 / 2 by norm_num) 0
    exact (h₁.sub (h₂.const_mul α)).congr (ae_of_all _ fun z => by simp only [k, Pi.sub_apply]; ring)
  have hmass : ∫ z, k z = 1 - α := by
    unfold k
    rw [integral_sub (kernel_integrable one_pos _) ((kernel_integrable
      (show (0 : ℝ) < 1 / 2 by norm_num) 0).const_mul α), integral_const_mul,
      kernel_mass one_pos, kernel_mass (show (0 : ℝ) < 1 / 2 by norm_num), mul_one]
  have hmean : ∫ z, k z * g z =
      heatAverage 1 g x - α * heatAverage (1 / 2) g 0 := by
    rw [he]
    simp_rw [k, sub_mul, mul_assoc]
    rw [integral_sub (heatAverage_integrable hm hK one_pos _)
      ((heatAverage_integrable hm hK (show (0 : ℝ) < 1 / 2 by norm_num) 0).const_mul α),
      integral_const_mul]
    rfl
  change (1 - α) * A ≤ _ ∧ _ ≤ (1 - α) * B
  rw [← hmean, ← hmass, ← integral_mul_const, ← integral_mul_const]
  exact ⟨integral_mono (hi.mul_const A) hki (fun z => mul_le_mul_of_nonneg_left (hA z) (hk z)),
    integral_mono hki (hi.mul_const B) (fun z => mul_le_mul_of_nonneg_left (hB z) (hk z))⟩

private theorem contraction_one {l : ℝ≥0∞} (hl : 0 < l.toReal)
    {g : Plane → ℝ} (hm : Measurable g) (hp : IsPeriodic l g) {K D : ℝ}
    (hK : ∀ x, |g x| ≤ K) (hD : ∀ x y, |g x - g y| ≤ D) (x y : Plane) :
    |heatAverage 1 g x - heatAverage 1 g y| ≤ (1 - (heatRowConstant l)⁻¹) * D := by
  obtain ⟨a, b, ha, hb, hab⟩ := bounded_osc_range hK hD
  have hq : 0 ≤ 1 - (heatRowConstant l)⁻¹ := by
    have h := inv_lt_one_of_one_lt₀ (heatRowConstant_gt_one l)
    linarith
  have hx := contraction_interval hl hm hp hK ha hb x
  have hy := contraction_interval hl hm hp hK ha hb y
  have hxy := mul_le_mul_of_nonneg_left hab hq
  dsimp only at hx hy
  rw [mul_sub] at hxy
  exact abs_le.mpr ⟨by linarith only [hx.1, hy.2, hxy], by linarith only [hx.2, hy.1, hxy]⟩

public theorem heatAverage_abs_bound {g : Plane → ℝ} (hm : Measurable g)
    {K : ℝ} (hK : ∀ x, |g x| ≤ K) {s : ℝ} (hs : 0 < s) (x : Plane) :
    |heatAverage s g x| ≤ K := by
  rw [abs_le]
  exact heatAverage_bounds hs hm (fun x => (abs_le.mp (hK x)).1) (fun x => (abs_le.mp (hK x)).2) x

private theorem contraction_nat {l : ℝ≥0∞} (hl : 0 < l.toReal)
    {g : Plane → ℝ} (hm : Measurable g) (hp : IsPeriodic l g) {K : ℝ}
    (hK : ∀ x, |g x| ≤ K) (n : ℕ) {s : ℝ} (hs : (n : ℝ) + 1 / 4 ≤ s) (x y : Plane) :
    |heatAverage s g x - heatAverage s g y| ≤ 2 * K * (1 - (heatRowConstant l)⁻¹) ^ n := by
  induction n generalizing s x y with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at hs
    have hp' : 0 < s := by linarith
    simp only [pow_zero, mul_one]
    have hx := heatAverage_abs_bound hm hK hp' x
    have hy := heatAverage_abs_bound hm hK hp' y
    exact (abs_sub _ _).trans (by linarith only [hx, hy])
  | succ n ih =>
    have hs' : (n : ℝ) + 1 / 4 ≤ s - 1 := by push_cast at hs; linarith
    have hr : 0 < s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have he (z : Plane) : heatAverage 1 (heatAverage (s - 1) g) z = heatAverage s g z := by
      rw [heatAverage_comp hm hK one_pos hr, show 1 + (s - 1) = s by ring]
    have hh := contraction_one hl (measurable_heatAverage _ hm) (heatAverage_periodic _ hp)
      (fun z => heatAverage_abs_bound hm hK hr z) (ih hs') x y
    rw [he, he] at hh
    refine hh.trans_eq ?_
    rw [pow_succ]
    ring

/-- Exponential loss of oscillation for bounded periodic data. -/
theorem heatAverage_decay {l : ℝ≥0∞} (hl : 0 < l.toReal) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {g : Plane → ℝ}, Measurable g → IsPeriodic l g →
      ∀ {K : ℝ}, (∀ x, |g x| ≤ K) → ∀ {s : ℝ}, 1 / 4 ≤ s → ∀ x y : Plane,
      |heatAverage s g x - heatAverage s g y| ≤ A * K * Real.exp (-c * s) := by
  let q := 1 - (heatRowConstant l)⁻¹
  have hqpos : 0 < q := sub_pos.mpr (inv_lt_one_of_one_lt₀ (heatRowConstant_gt_one l))
  have hqone : q < 1 := sub_lt_self _ (inv_pos.mpr (lt_trans zero_lt_one (heatRowConstant_gt_one l)))
  let c := -Real.log q
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hqpos hqone)
  refine ⟨c, 2 * Real.exp (c * (5 / 4)), hc, by positivity, ?_⟩
  intro g hm hp K hK s hs x y
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  let n : ℕ := ⌊s - 1 / 4⌋₊
  have hn := Nat.floor_le (show 0 ≤ s - 1 / 4 by linarith)
  have hn' := Nat.lt_floor_add_one (s - 1 / 4)
  have hsn : (n : ℝ) + 1 / 4 ≤ s := by dsimp only [n]; linarith
  have hsn' : s - 5 / 4 ≤ (n : ℝ) := by dsimp only [n]; linarith
  calc
    _ ≤ 2 * K * q ^ n := contraction_nat hl hm hp hK n hsn x y
    _ = 2 * K * Real.exp (-c * n) := by
      rw [show -c = Real.log q by simp only [c, neg_neg], mul_comm (Real.log q),
        Real.exp_nat_mul, Real.exp_log hqpos]
    _ ≤ 2 * K * Real.exp (-c * (s - 5 / 4)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsn' (neg_nonpos.mpr hc.le))) (by positivity)
    _ = _ := by
      rw [show -c * (s - 5 / 4) = c * (5 / 4) + -c * s by ring, Real.exp_add]
      ring

end KPZ.Foundations.HeightHeat
