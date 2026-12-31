module

public import KPZ.Statements.Sec11.Units
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Time grids within a closed window

A grid is anchored at the endpoints of the window. Consecutive inward
roundings differ by at most one cell in the finer grid.
-/

open Filter Set
open scoped Topology

namespace KPZ.WindowProof

/-- Mesh size on the (n)-th dyadic grid. -/
@[expose] public noncomputable def timeStep (d : ℝ) (n : ℕ) : ℝ := d / 2 ^ n

/-- A time on the (n)-th grid of the window with left endpoint (a) and length (d). -/
@[expose] public noncomputable def timeGrid (a d : ℝ) (n k : ℕ) : ℝ := a + (k : ℝ) * timeStep d n

/-- Mesh size is positive on a nondegenerate window. -/
public theorem timeStep_pos {d : ℝ} (hd : 0 < d) (n : ℕ) : 0 < timeStep d n := by
  unfold timeStep
  positivity

/-- Time grid differences are index differences times the mesh size. -/
public theorem timeGrid_sub (a d : ℝ) (n i j : ℕ) :
    timeGrid a d n j - timeGrid a d n i = ((j : ℝ) - i) * timeStep d n := by
  unfold timeGrid
  ring

/-- Strict monotonicity in the time index. -/
public theorem timeGrid_strictMono (a d : ℝ) (hd : 0 < d) (n : ℕ) :
    StrictMono (timeGrid a d n) := by
  intro i j hij
  unfold timeGrid
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (timeStep_pos hd n)) a

/-- Grid points with indices from zero to (2^n) lie in the window. -/
public theorem timeGrid_mem (a d : ℝ) (hd : 0 < d) {n k : ℕ} (hk : k ≤ 2 ^ n) :
    timeGrid a d n k ∈ Icc a (a + d) := by
  have h := (timeGrid_strictMono a d hd n).monotone hk
  have hlast : timeGrid a d n (2 ^ n) = a + d := by
    unfold timeGrid timeStep
    push_cast
    field_simp
  rw [hlast] at h
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (timeStep_pos hd n).le), h⟩

private theorem timeStep_succ (d : ℝ) (n : ℕ) : timeStep d (n + 1) = timeStep d n / 2 := by
  simp only [timeStep, pow_succ, div_div]

private theorem timeStep_tendsto (d : ℝ) : Tendsto (timeStep d) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul d
  change Tendsto (fun n => d / (2 : ℝ) ^ n) atTop (𝓝 0)
  simpa only [inv_pow, div_eq_mul_inv, mul_zero] using h

/-- Choose a grid size between one eighth and one quarter of a given duration. -/
public theorem exists_timeStep (d Δ : ℝ) (hd : 0 < d) (hΔ : 0 < Δ) (hΔd : Δ ≤ d) :
    ∃ n, timeStep d n ≤ Δ / 4 ∧ Δ ≤ 8 * timeStep d n := by
  have he : ∃ n, timeStep d n ≤ Δ / 4 :=
    ((timeStep_tendsto d).eventually_le_const (by linarith : 0 < Δ / 4)).exists
  let n := Nat.find he
  refine ⟨n, Nat.find_spec he, ?_⟩
  cases h : n with
  | zero =>
    simp only [timeStep, pow_zero, div_one]
    linarith
  | succ k =>
    have hk : ¬ timeStep d k ≤ Δ / 4 := Nat.find_min he (by omega)
    rw [timeStep_succ]
    linarith [lt_of_not_ge hk]

/-- Index of the inward left or outward right grid point. -/
@[expose] public noncomputable def timeCeil (a d s : ℝ) (n : ℕ) : ℕ :=
  ⌈(s - a) / timeStep d n⌉₊

/-- Index of the inward right or outward left grid point. -/
@[expose] public noncomputable def timeFloor (a d s : ℝ) (n : ℕ) : ℕ :=
  ⌊(s - a) / timeStep d n⌋₊

private theorem timeCoord_le {a d s : ℝ} (hd : 0 < d) (hs : s ∈ Icc a (a + d)) (n : ℕ) :
    (s - a) / timeStep d n ≤ (2 ^ n : ℕ) := by
  apply (div_le_iff₀ (timeStep_pos hd n)).2
  have he : ((2 ^ n : ℕ) : ℝ) * timeStep d n = d := by
    unfold timeStep
    push_cast
    field_simp
  rw [he]
  linarith [hs.2]

/-- Ceiling indices stay on the grid. -/
public theorem timeCeil_le {a d s : ℝ} (hd : 0 < d) (hs : s ∈ Icc a (a + d)) (n : ℕ) :
    timeCeil a d s n ≤ 2 ^ n := Nat.ceil_le.mpr (timeCoord_le hd hs n)

/-- Floor indices stay on the grid. -/
public theorem timeFloor_le {a d s : ℝ} (hd : 0 < d) (hs : s ∈ Icc a (a + d)) (n : ℕ) :
    timeFloor a d s n ≤ 2 ^ n :=
  (Nat.floor_le_ceil _).trans (timeCeil_le hd hs n)

/-- The upper grid rounding lies within one step. -/
public theorem timeCeil_bounds {a d s : ℝ} (hd : 0 < d) (ha : a ≤ s) (n : ℕ) :
    s ≤ timeGrid a d n (timeCeil a d s n) ∧
      timeGrid a d n (timeCeil a d s n) < s + timeStep d n := by
  have hr := timeStep_pos hd n
  have hl := (div_le_iff₀ hr).mp (Nat.le_ceil ((s - a) / timeStep d n))
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (div_nonneg (sub_nonneg.mpr ha) hr.le)) hr
  rw [add_mul, one_mul, div_mul_cancel₀ _ hr.ne'] at hu
  unfold timeGrid timeCeil
  exact ⟨by linarith, by linarith⟩

/-- The lower grid rounding lies within one step. -/
public theorem timeFloor_bounds {a d s : ℝ} (hd : 0 < d) (ha : a ≤ s) (n : ℕ) :
    timeGrid a d n (timeFloor a d s n) ≤ s ∧
      s - timeStep d n < timeGrid a d n (timeFloor a d s n) := by
  have hr := timeStep_pos hd n
  have hl := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hr.le))
  have hu := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one ((s - a) / timeStep d n))
  rw [add_mul, one_mul] at hu
  unfold timeGrid timeFloor
  exact ⟨by linarith, by linarith⟩

/-- Old grid points have twice their index in the next grid. -/
public theorem timeGrid_twice (a d : ℝ) (n i : ℕ) :
    timeGrid a d (n + 1) (2 * i) = timeGrid a d n i := by
  simp only [timeGrid, timeStep_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Going to the finer grid decreases the inward left endpoint by at most one fine cell. -/
public theorem timeCeil_next {a d s : ℝ} (hd : 0 < d) (ha : a ≤ s) (n : ℕ) :
    timeCeil a d s (n + 1) ≤ 2 * timeCeil a d s n ∧
      2 * timeCeil a d s n ≤ timeCeil a d s (n + 1) + 1 := by
  have hr := timeStep_pos hd n
  have hs : (s - a) / timeStep d (n + 1) = 2 * ((s - a) / timeStep d n) := by
    rw [timeStep_succ]
    ring
  have hl := Nat.le_ceil ((s - a) / timeStep d n)
  have hu := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ha) hr.le)
  unfold timeCeil
  rw [hs]
  constructor
  · exact Nat.ceil_le.mpr (by push_cast; linarith)
  · by_contra! h
    have hc := Nat.le_ceil (2 * ((s - a) / timeStep d n))
    have hb : (⌈2 * ((s - a) / timeStep d n)⌉₊ : ℝ) + 2 ≤ 2 * (⌈(s - a) / timeStep d n⌉₊ : ℝ) := by
      exact_mod_cast (show ⌈2 * ((s - a) / timeStep d n)⌉₊ + 2 ≤
        2 * ⌈(s - a) / timeStep d n⌉₊ by omega)
    linarith

/-- Going to the finer grid increases the inward right endpoint by at most one fine cell. -/
public theorem timeFloor_next {a d s : ℝ} (hd : 0 < d) (ha : a ≤ s) (n : ℕ) :
    2 * timeFloor a d s n ≤ timeFloor a d s (n + 1) ∧
      timeFloor a d s (n + 1) ≤ 2 * timeFloor a d s n + 1 := by
  have hr := timeStep_pos hd n
  have hs : (s - a) / timeStep d (n + 1) = 2 * ((s - a) / timeStep d n) := by
    rw [timeStep_succ]
    ring
  have hq := div_nonneg (sub_nonneg.mpr ha) hr.le
  have hl := Nat.floor_le hq
  have hu := Nat.lt_floor_add_one ((s - a) / timeStep d n)
  unfold timeFloor
  rw [hs]
  constructor
  · exact (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  · have hb := (Nat.floor_le (by positivity : 0 ≤ 2 * ((s - a) / timeStep d n))).trans_lt
      (show 2 * ((s - a) / timeStep d n) < 2 * ((⌊(s - a) / timeStep d n⌋₊ : ℕ) + 1 : ℝ) by
        linarith)
    have hcast : ⌊2 * ((s - a) / timeStep d n)⌋₊ < 2 * (⌊(s - a) / timeStep d n⌋₊ + 1) := by
      exact_mod_cast hb
    omega

/-- Upper grid roundings tend to their original time. -/
public theorem timeCeil_tendsto {a d s : ℝ} (hd : 0 < d) (ha : a ≤ s) :
    Tendsto (fun n => timeGrid a d n (timeCeil a d s n)) atTop (𝓝 s) := by
  have h := (timeStep_tendsto d).const_add s
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (timeCeil_bounds hd ha n).1) (fun n => (timeCeil_bounds hd ha n).2.le)

/-- Lower grid roundings tend to their original time. -/
public theorem timeFloor_tendsto {a d s : ℝ} (hd : 0 < d) (ha : a ≤ s) :
    Tendsto (fun n => timeGrid a d n (timeFloor a d s n)) atTop (𝓝 s) := by
  have h := (tendsto_const_nhds (x := s)).sub (timeStep_tendsto d)
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => (timeFloor_bounds hd ha n).2.le) (fun n => (timeFloor_bounds hd ha n).1)

/-- The factor relating consecutive powers of the mesh size. -/
public theorem timeStep_rpow_succ (d β : ℝ) (hd : 0 < d) (n : ℕ) :
    timeStep d (n + 1) ^ β = timeStep d n ^ β * (2 : ℝ) ^ (-β) := by
  rw [timeStep_succ, div_eq_mul_inv, Real.mul_rpow (timeStep_pos hd n).le (by norm_num),
    Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

end KPZ.WindowProof
