module

public import Phi44.Defs.P1b.Noise
import Phi44.Proofs.S1314.DynSup.Noise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A dyadic maximal estimate from the fourth moments of the Gaussian increments. -/

namespace Phi44.Proofs.DynSup

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- The (k)-th node of the (n)-th grid of `[0,T]`. -/
@[expose] public noncomputable def gridTime (T : ℝ) (n k : ℕ) : ℝ :=
  T * ((k : ℝ) / 2 ^ n)

private theorem grid_eq (T : ℝ) (n k : ℕ) :
    gridTime T (n + 1) (2 * k) = gridTime T n k := by
  unfold gridTime
  push_cast
  rw [pow_succ]
  congr 1
  field_simp

private theorem grid_step (T : ℝ) (n k : ℕ) :
    gridTime T n (k + 1) - gridTime T n k = T / 2 ^ n := by
  unfold gridTime
  push_cast
  ring

/-- The index of the grid node immediately to the left of `s`. -/
@[expose] public noncomputable def gridIndex (T s : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ n * (s / T)⌋₊

public theorem gridIndex_le {T s : ℝ} (hT : 0 < T) (hs : s ≤ T) (n : ℕ) :
    gridIndex T s n ≤ 2 ^ n := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hT).2 hs)

/-- Each time is approached by nodes of its dyadic grids. -/
public theorem grid_approaches {T s : ℝ} (hT : 0 < T) (hs : s ∈ Set.Icc 0 T) :
    Tendsto (fun n => gridTime T n (gridIndex T s n)) atTop (𝓝 s) := by
  let k := gridIndex T s
  change Tendsto (fun n => gridTime T n (k n)) atTop (𝓝 s)
  have hs0 := hs.1
  have he (n : ℕ) : |gridTime T n (k n) - s| ≤ T * (1 / 2 : ℝ) ^ n := by
    have hlow : (k n : ℝ) ≤ 2 ^ n * (s / T) := Nat.floor_le (by positivity)
    have hhigh : (2 : ℝ) ^ n * (s / T) < k n + 1 := Nat.lt_floor_add_one _
    rw [abs_le, gridTime, div_pow, one_pow]
    constructor
    · have h : s / T < ((k n : ℝ) + 1) / 2 ^ n :=
        (lt_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hhigh)
      have hh := mul_lt_mul_of_pos_left h hT
      have e : T * (s / T) = s := by field_simp
      rw [e, add_div, mul_add] at hh
      linarith
    · have h : (k n : ℝ) / 2 ^ n ≤ s / T :=
        (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hlow)
      have hh := mul_le_mul_of_nonneg_left h hT.le
      have e : T * (s / T) = s := by field_simp
      rw [e] at hh
      linarith [show 0 ≤ T * (1 / 2 ^ n) by positivity]
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n => T * (1 / 2 : ℝ) ^ n) (fun _ => dist_nonneg) (fun n => ?_) ?_
  · simpa only [Real.dist_eq] using he n
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).const_mul T

private theorem grid_abs_bound (B : ℝ → ℝ) (T A : ℝ) (hA : 0 ≤ A) (hzero : B 0 = 0)
    (hstep : ∀ n k : ℕ, k < 2 ^ n →
      |B (gridTime T n (k + 1)) - B (gridTime T n k)| ≤ A * (9 / 10 : ℝ) ^ n) :
    ∀ n k : ℕ, k ≤ 2 ^ n → |B (gridTime T n k)| ≤ 10 * A := by
  suffices h : ∀ n k : ℕ, k ≤ 2 ^ n →
      |B (gridTime T n k)| ≤ 10 * A * (1 - (9 / 10 : ℝ) ^ (n + 1)) by
    intro n k hk
    exact (h n k hk).trans (by nlinarith [show 0 ≤ A * (9 / 10 : ℝ) ^ (n + 1) by positivity])
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [pow_zero] at hk
    interval_cases k
    · simp [gridTime, hzero]
      positivity
    · have h : |B T| ≤ A := by simpa [gridTime, hzero] using hstep 0 0 (by norm_num)
      simp only [gridTime, Nat.cast_one, pow_zero, div_one, mul_one, zero_add, pow_one]
      linarith
  | succ n ih =>
    intro k hk
    have hprev : k / 2 ≤ 2 ^ n := by rw [pow_succ] at hk; omega
    have hp := ih (k / 2) hprev
    have hδ : |B (gridTime T (n + 1) k) - B (gridTime T n (k / 2))| ≤
        A * (9 / 10 : ℝ) ^ (n + 1) := by
      obtain ⟨l, hl | hl⟩ := Nat.even_or_odd' k
      · have : k / 2 = l := by omega
        rw [this, hl, grid_eq, sub_self, abs_zero]
        positivity
      · have : k / 2 = l := by omega
        rw [this, hl, ← grid_eq T n l]
        exact hstep (n + 1) (2 * l) (by omega)
    have htriangle := abs_add_le (B (gridTime T (n + 1) k) -
      B (gridTime T n (k / 2))) (B (gridTime T n (k / 2)))
    rw [sub_add_cancel] at htriangle
    have hh := htriangle.trans (add_le_add hδ hp)
    convert hh using 1
    rw [pow_succ _ (n + 1)]
    ring

private theorem abs_le_of_weighted_fourth {r d : ℝ} (hr : 0 ≤ r) (n : ℕ)
    (h : (7 / 4 : ℝ) ^ n * d ^ 4 ≤ r) :
    |d| ≤ (1 + Real.sqrt r) * (9 / 10 : ℝ) ^ n := by
  have hh : (1 : ℝ) ≤ ((7 / 4) * (9 / 10) ^ 4) ^ n :=
    one_le_pow₀ (by norm_num)
  have he : (7 / 4 : ℝ) ^ n * ((9 / 10 : ℝ) ^ n) ^ 4 =
      ((7 / 4 : ℝ) * (9 / 10 : ℝ) ^ 4) ^ n := by rw [mul_pow, pow_right_comm _ 4 n]
  let a := Real.sqrt r
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = r := Real.sq_sqrt hr
  have hbase : r ≤ (1 + a) ^ 4 := by
    calc
      r = a ^ 2 := ha2.symm
      _ ≤ (1 + a) ^ 2 := by gcongr; linarith
      _ ≤ (1 + a) ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  have hnon : 0 < (7 / 4 : ℝ) ^ n := by positivity
  apply le_of_mul_le_mul_left _ hnon
  rw [Even.pow_abs (by decide : Even 4)]
  calc
    (7 / 4 : ℝ) ^ n * d ^ 4 ≤ r := h
    _ ≤ (1 + a) ^ 4 := hbase
    _ ≤ (1 + a) ^ 4 * ((7 / 4 : ℝ) ^ n * ((9 / 10 : ℝ) ^ n) ^ 4) := by
      rw [he]
      exact le_mul_of_one_le_right (by positivity) hh
    _ = (7 / 4 : ℝ) ^ n * (((1 + a) * (9 / 10 : ℝ) ^ n) ^ 4) := by rw [mul_pow]; ring

/-- The squares of the noise values on the grids have an integrable common majorant. -/
public theorem noise_grid_majorant {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : (ℝ × Site → ℝ) → Ω → ℝ}
    (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ x : Site, ∃ E : Ω → ℝ≥0∞, AEMeasurable E P ∧
      (∫⁻ ω, E ω ∂P) ≤ K ∧
      ∀ᵐ ω ∂P, ∀ n k : ℕ, k ≤ 2 ^ n →
        ENNReal.ofReal ((ξ (timeSiteIndicator (gridTime T n k) x) ω) ^ 2) ≤ E ω := by
  obtain ⟨C, hC, hFourth⟩ := noise_fourth_bound
  let G := ENNReal.ofReal (∑' n : ℕ, (C * T ^ 2) * (7 / 8 : ℝ) ^ n)
  refine ⟨200 + 200 * G, ENNReal.add_lt_top.2 ⟨by norm_num, ENNReal.mul_lt_top (by norm_num)
    ENNReal.ofReal_lt_top⟩, ?_⟩
  intro x
  let B (s : ℝ) (ω : Ω) := ξ (timeSiteIndicator s x) ω
  let Y (n k : ℕ) (ω : Ω) := B (gridTime T n (k + 1)) ω - B (gridTime T n k) ω
  let w (n : ℕ) : ℝ := (7 / 4) ^ n
  let R (ω : Ω) : ℝ≥0∞ :=
    ∑' n : ℕ, ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (w n * Y n k ω ^ 4)
  have hl (n k : ℕ) : HasLaw (Y n k) (gaussianReal 0 (T / 2 ^ n).toNNReal) P := by
    have h₀ : 0 ≤ gridTime T n k := by unfold gridTime; positivity
    have hle : gridTime T n k ≤ gridTime T n (k + 1) := by
      rw [← sub_nonneg, grid_step]; positivity
    simpa only [Y, B, grid_step] using lattice_site_increment_law hξ x h₀ hle
  have hf (n k : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (w n * Y n k ω ^ 4)) P := by
    exact (by fun_prop : Measurable (fun u : ℝ => ENNReal.ofReal (w n * u ^ 4))).comp_aemeasurable
      (hl n k).aemeasurable
  have hfin (n : ℕ) : AEMeasurable
      (fun ω => ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (w n * Y n k ω ^ 4)) P := by
    convert Finset.aemeasurable_sum (Finset.range (2 ^ n)) (fun k _ => hf n k) using 1
    funext ω
    rw [Finset.sum_apply]
  have hR : AEMeasurable R P := AEMeasurable.tsum hfin
  have hInt : (∫⁻ ω, R ω ∂P) ≤ G := by
    change (∫⁻ ω, ∑' n : ℕ, (fun ω => ∑ k ∈ Finset.range (2 ^ n),
      ENNReal.ofReal (w n * Y n k ω ^ 4)) ω ∂P) ≤ G
    rw [lintegral_tsum hfin]
    unfold G
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (7 / 8 : ℝ)) (by norm_num)).mul_left _)]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [lintegral_finsetSum' _ (fun k _ => hf n k)]
    have hterm (k : ℕ) : (∫⁻ ω, ENNReal.ofReal (w n * Y n k ω ^ 4) ∂P) ≤
        ENNReal.ofReal (w n * (C * (T / 2 ^ n) ^ 2)) := by
      have h₀ : 0 ≤ gridTime T n k := by unfold gridTime; positivity
      have hle : gridTime T n k ≤ gridTime T n (k + 1) := by
        rw [← sub_nonneg, grid_step]; positivity
      have hb := hFourth hξ x h₀ hle
      rw [grid_step] at hb
      simp_rw [ENNReal.ofReal_mul (by unfold w; positivity : 0 ≤ w n)]
      have hme : Measurable (fun u : ℝ => ENNReal.ofReal (u ^ 4)) := by fun_prop
      have hY : AEMeasurable (fun ω => ENNReal.ofReal (Y n k ω ^ 4)) P :=
        hme.comp_aemeasurable (hl n k).aemeasurable
      rw [lintegral_const_mul'' _ hY]
      gcongr
    refine (Finset.sum_le_sum fun k _ => hterm k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    unfold w
    push_cast
    simp only [div_pow, show ((2 : ℝ) ^ n) ^ 2 = 4 ^ n by rw [pow_right_comm]; norm_num]
    rw [show (8 : ℝ) ^ n = 2 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
    field_simp
    rw [pow_right_comm (2 : ℝ) n 2]
    norm_num
  refine ⟨fun ω => 200 + 200 * R ω, aemeasurable_const.add (aemeasurable_const.mul hR), ?_, ?_⟩
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul'' _ hR]
    gcongr
  · filter_upwards [ae_lt_top' hR (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hInt),
      lattice_site_zero_ae hξ x] with ω hRω hz
    let r := (R ω).toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have hone (n k : ℕ) (hk : k < 2 ^ n) : w n * Y n k ω ^ 4 ≤ r := by
      have hle : ENNReal.ofReal (w n * Y n k ω ^ 4) ≤ R ω :=
        (Finset.single_le_sum (f := fun j => ENNReal.ofReal (w n * Y n j ω ^ 4))
          (fun _ _ => zero_le) (Finset.mem_range.2 hk)).trans (ENNReal.le_tsum (f := fun j => ∑ i ∈ Finset.range (2 ^ j),
            ENNReal.ofReal (w j * Y j i ω ^ 4)) n)
      exact (ENNReal.ofReal_le_iff_le_toReal hRω.ne).mp hle
    have hmax := grid_abs_bound (fun s => B s ω) T (1 + Real.sqrt r) (by positivity) hz
      (fun n k hk => abs_le_of_weighted_fourth hr n (hone n k hk))
    intro n k hk
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hmax n k hk) 2
    rw [sq_abs] at hsq
    have hroot := Real.sq_sqrt hr
    have hs : B (gridTime T n k) ω ^ 2 ≤ 200 + 200 * r := by
      nlinarith only [hsq, hroot, sq_nonneg (Real.sqrt r - 1)]
    exact (ENNReal.ofReal_le_ofReal hs).trans_eq (by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_toReal hRω.ne]
      norm_num)

end Phi44.Proofs.DynSup
