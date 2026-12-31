module

public import SigmaModel.Statements.Bg.Paths.PathLimit

/-!
# Dyadic estimates for `PathModification` and `PathModulus`

The grid estimates implement the adjacent-increment argument at L8266 and
L8274–L8278, also used at L8282–L8287.

-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SigmaModel.Bg.PathLimitDyadic

variable {T : ℝ} (hT : 0 ≤ T)

/-- Grid point `i` of generation `j`. -/
noncomputable def grid (j i : ℕ) : Set.Icc (0 : ℝ) T :=
  Set.projIcc 0 T hT (T * i / 2 ^ j)

/-- Index of the grid point below `t`. -/
noncomputable def floorIndex (j : ℕ) (t : Set.Icc (0 : ℝ) T) : ℕ :=
  ⌊2 ^ j * (t : ℝ) / T⌋₊

variable {H : Type*} [NormedAddCommGroup H]

/-- Largest adjacent increment of generation `j`. -/
noncomputable def maxIncrement (y : Set.Icc (0 : ℝ) T → H) (j : ℕ) : ℝ≥0∞ :=
  (Finset.range (2 ^ j)).sup
    fun i => ‖y (grid hT j (i + 1)) - y (grid hT j i)‖ₑ

private theorem increment_le (y : Set.Icc (0 : ℝ) T → H) {j i : ℕ} (hi : i < 2 ^ j) :
    ‖y (grid hT j (i + 1)) - y (grid hT j i)‖ₑ ≤ maxIncrement hT y j :=
  Finset.le_sup
    (f := fun i => ‖y (grid hT j (i + 1)) - y (grid hT j i)‖ₑ) (Finset.mem_range.mpr hi)

private theorem floorIndex_le (hT0 : 0 < T) (j : ℕ) (t : Set.Icc (0 : ℝ) T) :
    floorIndex j t ≤ 2 ^ j := by
  unfold floorIndex
  have : 2 ^ j * (t : ℝ) / T ≤ ((2 ^ j : ℕ) : ℝ) := by
    rw [div_le_iff₀ hT0]; push_cast; gcongr; exact t.2.2
  exact Nat.floor_le_of_le this

private theorem grid_double (j i : ℕ) : grid hT (j + 1) (2 * i) = grid hT j i := by
  unfold grid; congr 1; push_cast; rw [pow_succ]; field_simp

private theorem successive_floor_le (hT0 : 0 < T) (y : Set.Icc (0 : ℝ) T → H)
    (j : ℕ) (t : Set.Icc (0 : ℝ) T) :
    ‖y (grid hT (j + 1) (floorIndex (j + 1) t)) - y (grid hT j (floorIndex j t))‖ₑ ≤
      maxIncrement hT y (j + 1) := by
  have hx : (0 : ℝ) ≤ 2 ^ j * (t : ℝ) / T := by have := t.2.1; positivity
  have h2 : 2 ^ (j + 1) * (t : ℝ) / T = 2 * (2 ^ j * (t : ℝ) / T) := by
    rw [pow_succ]
    ring
  have h0 := Nat.floor_le hx
  have h1 := Nat.lt_floor_add_one (2 ^ j * (t : ℝ) / T)
  have ha : floorIndex (j + 1) t = 2 * floorIndex j t ∨
      floorIndex (j + 1) t = 2 * floorIndex j t + 1 := by
    unfold floorIndex
    rw [h2]
    have l1 : 2 * ⌊2 ^ j * (t : ℝ) / T⌋₊ ≤ ⌊2 * (2 ^ j * (t : ℝ) / T)⌋₊ :=
      Nat.le_floor (by push_cast; linarith)
    have l2 : ⌊2 * (2 ^ j * (t : ℝ) / T)⌋₊ < 2 * ⌊2 ^ j * (t : ℝ) / T⌋₊ + 2 :=
      (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
    omega
  rw [← grid_double hT j (floorIndex j t)]
  rcases ha with h | h
  · rw [h]; simp
  · have := floorIndex_le hT0 (j + 1) t
    rw [h]
    exact increment_le hT y (by omega)

theorem floorGrid_dist (hT0 : 0 < T) (j : ℕ) (t : Set.Icc (0 : ℝ) T) :
    dist (grid hT j (floorIndex j t)) t ≤ T / 2 ^ j := by
  have ht : t = Set.projIcc 0 T hT (t : ℝ) := (Set.projIcc_val hT t).symm
  have hx : (0 : ℝ) ≤ 2 ^ j * (t : ℝ) / T := by have := t.2.1; positivity
  have h0 := Nat.floor_le hx
  have h1 := Nat.lt_floor_add_one (2 ^ j * (t : ℝ) / T)
  calc
    dist (grid hT j (floorIndex j t)) t =
        dist (Set.projIcc 0 T hT (T * (floorIndex j t : ℕ) / 2 ^ j))
          (Set.projIcc 0 T hT (t : ℝ)) := by rw [← ht]; rfl
    _ ≤ dist (T * (floorIndex j t : ℕ) / 2 ^ j) (t : ℝ) := by
        simpa using (LipschitzWith.projIcc hT).dist_le_mul
          (T * (floorIndex j t : ℕ) / 2 ^ j) (t : ℝ)
    _ ≤ T / 2 ^ j := by
        have e : T * (floorIndex j t : ℕ) / 2 ^ j - (t : ℝ) =
            T * ((floorIndex j t : ℕ) - 2 ^ j * (t : ℝ) / T) / 2 ^ j := by
          field_simp
        rw [Real.dist_eq, e, abs_div, abs_mul, abs_of_pos hT0,
          abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
        gcongr
        refine mul_le_of_le_one_right hT0.le ?_
        unfold floorIndex
        rw [abs_le]; constructor <;> linarith

/-- Dyadic predecessors converge to the original time. -/
theorem tendsto_floorGrid (hT0 : 0 < T) (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun j => grid hT j (floorIndex j t)) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => floorGrid_dist hT hT0 j t) ?_
  exact tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
/-- The predecessors of two times within one mesh step are equal or adjacent. -/
private theorem near_floor_le (hT0 : 0 < T) (y : Set.Icc (0 : ℝ) T → H)
    (j : ℕ) (s t : Set.Icc (0 : ℝ) T) (hst : dist s t ≤ T / 2 ^ j) :
    ‖y (grid hT j (floorIndex j t)) - y (grid hT j (floorIndex j s))‖ₑ ≤
      maxIncrement hT y j := by
  wlog h : (s : ℝ) ≤ t generalizing s t
  · rw [← enorm_neg, neg_sub]
    exact this t s (by rwa [dist_comm]) (le_of_not_ge h)
  have hs0 : (0 : ℝ) ≤ 2 ^ j * (s : ℝ) / T := by have := s.2.1; positivity
  have hd : (t : ℝ) - s ≤ T / 2 ^ j := by
    have : dist (s : ℝ) t ≤ T / 2 ^ j := hst
    rw [dist_comm, Real.dist_eq] at this
    exact (le_abs_self _).trans this
  have h1 : 2 ^ j * (t : ℝ) / T ≤ 2 ^ j * (s : ℝ) / T + 1 := by
    rw [div_add_one hT0.ne', div_le_div_iff_of_pos_right hT0]
    have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 ^ j)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  have h2 : floorIndex j t = floorIndex j s ∨ floorIndex j t = floorIndex j s + 1 := by
    have l1 : floorIndex j s ≤ floorIndex j t := Nat.floor_mono (by gcongr)
    have l2 : floorIndex j t ≤ floorIndex j s + 1 := by
      unfold floorIndex; rw [← Nat.floor_add_one hs0]; exact Nat.floor_mono h1
    omega
  rcases h2 with h | h
  · rw [h]; simp
  · have := floorIndex_le hT0 j t
    rw [h]; exact increment_le hT y (by omega)

/-- Bound a sum raised to a positive power by geometrically weighted powers. -/
private theorem weighted_rpow_le (k : ℕ → ℝ≥0∞) (p w : ℝ) (hp : 0 < p) (hw : 0 < w) (hw1 : w < 1) :
    (∑' i, k i) ^ p ≤ ENNReal.ofReal ((1 - w)⁻¹ ^ p) *
      ∑' i, ENNReal.ofReal ((w ^ p)⁻¹ ^ i) * k i ^ p := by
  set S := ∑' i, ENNReal.ofReal ((w ^ p)⁻¹ ^ i) * k i ^ p with hS
  have h1 : ∀ i, k i ≤ ENNReal.ofReal (w ^ i) * S ^ (1 / p) := by
    intro i
    have h2 : ENNReal.ofReal ((w ^ p)⁻¹ ^ i) * k i ^ p ≤ S :=
      ENNReal.le_tsum (f := fun i => ENNReal.ofReal ((w ^ p)⁻¹ ^ i) * k i ^ p) i
    have h3 := ENNReal.rpow_le_rpow h2 (by positivity : (0 : ℝ) ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne',
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h3
    have h4 : ((w ^ p)⁻¹ ^ i) ^ (1 / p) = (w ^ i)⁻¹ := by
      rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hw.le,
        ← Real.rpow_mul hw.le, ← Real.rpow_natCast]
      congr 2; field_simp
    rw [h4] at h3
    calc k i = ENNReal.ofReal (w ^ i) * (ENNReal.ofReal ((w ^ i)⁻¹) * k i) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  have h5 : ∑' i, k i ≤ ENNReal.ofReal ((1 - w)⁻¹) * S ^ (1 / p) := by
    refine (ENNReal.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
      (summable_geometric_of_lt_one hw.le hw1), tsum_geometric_of_lt_one hw.le hw1]
  have h6 := ENNReal.rpow_le_rpow h5 hp.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (by linarith)) hp.le] at h6

theorem maxIncrement_aemeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Y : Ω → Set.Icc (0 : ℝ) T → H) (hY : ∀ t, AEMeasurable (fun o => Y o t) P) (j : ℕ) :
    AEMeasurable (fun o => maxIncrement hT (Y o) j) P := by
  classical
  have key : ∀ s : Finset ℕ, AEMeasurable
      (fun o => s.sup fun i => ‖Y o (grid hT j (i + 1)) - Y o (grid hT j i)‖ₑ) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      simp only [Finset.sup_insert]
      exact (((hY _).sub (hY _)).enorm).sup ih
  exact key _

theorem maxIncrement_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Y : Ω → Set.Icc (0 : ℝ) T → H) (hY : ∀ t, AEMeasurable (fun o => Y o t) P)
    (p q : ℝ) (C : ℝ≥0) (hq : 1 < q) (hT0 : 0 < T)
    (h : ∀ s t, (∫⁻ o, ‖Y o t - Y o s‖ₑ ^ p ∂P) ≤ C * edist s t ^ q) (j : ℕ) :
    (∫⁻ o, maxIncrement hT (Y o) j ^ p ∂P) ≤ C * ENNReal.ofReal (T ^ q * (2 ^ (1 - q)) ^ j) := by
  have h1 : ∀ o, maxIncrement hT (Y o) j ^ p ≤
      ∑ i ∈ Finset.range (2 ^ j), ‖Y o (grid hT j (i + 1)) - Y o (grid hT j i)‖ₑ ^ p := by
    intro o
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (Finset.range (2 ^ j)) (by simp)
      fun i => ‖Y o (grid hT j (i + 1)) - Y o (grid hT j i)‖ₑ
    unfold maxIncrement
    rw [he]
    exact Finset.single_le_sum
      (f := fun i => ‖Y o (grid hT j (i + 1)) - Y o (grid hT j i)‖ₑ ^ p)
      (fun _ _ => zero_le) hi
  have h2 : ∀ i, edist (grid hT j i) (grid hT j (i + 1)) ≤ ENNReal.ofReal (T / 2 ^ j) := by
    intro i
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (LipschitzWith.projIcc hT).dist_le_mul
      (T * (i : ℕ) / 2 ^ j) (T * ((i + 1 : ℕ) : ℝ) / 2 ^ j)
    refine (this.trans_eq ?_)
    rw [NNReal.coe_one, one_mul, dist_comm, Real.dist_eq]
    have e : T * ((i + 1 : ℕ) : ℝ) / 2 ^ j - T * (i : ℕ) / 2 ^ j = T / 2 ^ j := by
      push_cast
      ring
    rw [e, abs_of_pos (by positivity)]
  calc (∫⁻ o, maxIncrement hT (Y o) j ^ p ∂P)
      ≤ ∫⁻ o, ∑ i ∈ Finset.range (2 ^ j), ‖Y o (grid hT j (i + 1)) - Y o (grid hT j i)‖ₑ ^ p ∂P :=
        lintegral_mono h1
    _ = ∑ i ∈ Finset.range (2 ^ j), ∫⁻ o, ‖Y o (grid hT j (i + 1)) - Y o (grid hT j i)‖ₑ ^ p ∂P :=
        lintegral_finsetSum' _ fun i _ => (((hY _).sub (hY _)).enorm).pow_const p
    _ ≤ ∑ i ∈ Finset.range (2 ^ j), (C : ℝ≥0∞) * ENNReal.ofReal (T / 2 ^ j) ^ q := by
        refine Finset.sum_le_sum fun i _ => (h _ _).trans ?_
        gcongr
        exact h2 i
    _ = C * ENNReal.ofReal (T ^ q * (2 ^ (1 - q)) ^ j) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
        have e : ((2 ^ j : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 ^ j) := by
          rw [← ENNReal.ofReal_natCast]; push_cast; rfl
        rw [e, mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [Real.div_rpow hT (by positivity), ← Real.rpow_natCast (2 ^ (1 - q)) j,
          ← Real.rpow_natCast 2 j,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_div_assoc',
          mul_comm _ (T ^ q), mul_div_assoc, ← Real.rpow_sub (by norm_num)]
        congr 2; ring

/-- The geometric factors used to sum the moments of dyadic increments. -/
theorem geometric_factors (p q : ℝ) (hp : 0 < p) (hq : 1 < q) :
    ∃ v w : ℝ, 0 < v ∧ v < 1 ∧ 0 < w ∧ w < 1 ∧
      w ^ p = v ∧ v * v = 2 ^ (1 - q) := by
  let v : ℝ := 2 ^ ((1 - q) / 2)
  let w : ℝ := 2 ^ ((1 - q) / (2 * p))
  have hv : 0 < v := by positivity
  have hw : 0 < w := by positivity
  have hv1 : v < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hw1 : w < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by linarith) (by positivity))
  have hwp : w ^ p = v := by
    simp only [w, v]; rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp
  have hvv : v * v = 2 ^ (1 - q) := by
    simp only [v]; rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  exact ⟨v, w, hv, hv1, hw, hw1, hwp, hvv⟩
/-- Integrated bound for the weighted tail of dyadic increments. -/
private theorem weighted_tail_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Y : Ω → Set.Icc (0 : ℝ) T → H) (hY : ∀ t, AEMeasurable (fun o => Y o t) P)
    (p q : ℝ) (C : ℝ≥0) (hq : 1 < q) (hT0 : 0 < T)
    (h : ∀ s t, (∫⁻ o, ‖Y o t - Y o s‖ₑ ^ p ∂P) ≤ C * edist s t ^ q)
    (v w : ℝ) (hv : 0 < v) (hv1 : v < 1) (hwp : w ^ p = v)
    (hvv : v * v = 2 ^ (1 - q)) (j : ℕ) :
    (∫⁻ o, ∑' i, ENNReal.ofReal ((w ^ p)⁻¹ ^ i) * maxIncrement hT (Y o) (j + i) ^ p ∂P) ≤
      ENNReal.ofReal ((1 - v)⁻¹) * (C * ENNReal.ofReal (T ^ q * (2 ^ (1 - q)) ^ j)) := by
  have hm (i : ℕ) : AEMeasurable
      (fun o => ENNReal.ofReal ((w ^ p)⁻¹ ^ i) * maxIncrement hT (Y o) (j + i) ^ p) P :=
    ((maxIncrement_aemeasurable hT Y hY _).pow_const p).const_mul _
  have h2 : ∀ i, (∫⁻ o, ENNReal.ofReal ((w ^ p)⁻¹ ^ i) * maxIncrement hT (Y o) (j + i) ^ p ∂P) ≤
      ENNReal.ofReal (v ^ i) * (C * ENNReal.ofReal (T ^ q * (2 ^ (1 - q)) ^ j)) := by
    intro i
    rw [lintegral_const_mul'' _ ((maxIncrement_aemeasurable hT Y hY _).pow_const p)]
    calc _ ≤ ENNReal.ofReal ((w ^ p)⁻¹ ^ i) *
          (C * ENNReal.ofReal (T ^ q * (2 ^ (1 - q)) ^ (j + i))) := by
          gcongr
          exact maxIncrement_moment hT Y hY p q C hq hT0 h (j + i)
      _ = _ := by
          rw [mul_left_comm, mul_left_comm (ENNReal.ofReal (v ^ i)),
            ← ENNReal.ofReal_mul (by rw [hwp]; positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hwp, pow_add, ← hvv, mul_pow v v i, inv_pow]
          field_simp
  rw [lintegral_tsum hm]
  refine (ENNReal.tsum_le_tsum h2).trans_eq ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
    (summable_geometric_of_lt_one hv.le hv1), tsum_geometric_of_lt_one hv.le hv1]

/-- The two successive floor evaluations differ by at most one finer-grid increment. -/
theorem floor_edist_succ_le (hT0 : 0 < T) (y : Set.Icc (0 : ℝ) T → H)
    (t : Set.Icc (0 : ℝ) T) (j : ℕ) :
    edist (y (grid hT j (floorIndex j t))) (y (grid hT (j + 1) (floorIndex (j + 1) t))) ≤
      maxIncrement hT y (j + 1) := by
  rw [edist_comm, edist_eq_enorm_sub]
  exact successive_floor_le hT hT0 y j t
/-- Limits of floor evaluations at nearby times are controlled by the dyadic tail. -/
theorem near_limit_le (hT0 : 0 < T) {y : Set.Icc (0 : ℝ) T → H}
    {s t : Set.Icc (0 : ℝ) T} {x z : H}
    (hs : Tendsto (fun j => y (grid hT j (floorIndex j s))) atTop (𝓝 x))
    (ht : Tendsto (fun j => y (grid hT j (floorIndex j t))) atTop (𝓝 z))
    (j : ℕ) (hst : dist s t ≤ T / 2 ^ j) :
    edist z x ≤ 2 * ∑' i, maxIncrement hT y (j + i) := by
  let u := y (grid hT j (floorIndex j t))
  let v := y (grid hT j (floorIndex j s))
  let tail := ∑' i, maxIncrement hT y (j + (i + 1))
  have hu : edist z u ≤ tail := by
    rw [edist_comm]
    exact edist_le_tsum_of_edist_le_of_tendsto _ (floor_edist_succ_le hT hT0 y t) ht j
  have hv : edist v x ≤ tail :=
    edist_le_tsum_of_edist_le_of_tendsto _ (floor_edist_succ_le hT hT0 y s) hs j
  have huv : edist u v ≤ maxIncrement hT y j := by
    rw [edist_eq_enorm_sub]
    exact near_floor_le hT hT0 y j s t hst
  have hsum : ∑' i, maxIncrement hT y (j + i) = maxIncrement hT y j + tail := by
    rw [tsum_eq_zero_add' ENNReal.summable, add_zero]
  calc
    edist z x ≤ edist z u + edist u v + edist v x := edist_triangle4 _ _ _ _
    _ ≤ tail + maxIncrement hT y j + tail := add_le_add (add_le_add hu huv) hv
    _ ≤ _ := by
      rw [hsum, two_mul, add_comm tail (maxIncrement hT y j)]
      gcongr
      exact le_add_self

/-- Moment bound for the unweighted tail, including moment orders below one. -/
theorem tail_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (Y : Ω → Set.Icc (0 : ℝ) T → H) (hY : ∀ t, AEMeasurable (fun o => Y o t) P)
    (p q : ℝ) (C : ℝ≥0) (hp : 0 < p) (hq : 1 < q) (hT0 : 0 < T)
    (h : ∀ s t, (∫⁻ o, ‖Y o t - Y o s‖ₑ ^ p ∂P) ≤ C * edist s t ^ q)
    (v w : ℝ) (hv : 0 < v) (hv1 : v < 1) (hw : 0 < w) (hw1 : w < 1) (hwp : w ^ p = v)
    (hvv : v * v = 2 ^ (1 - q)) (j : ℕ) :
    (∫⁻ o, (∑' i, maxIncrement hT (Y o) (j + i)) ^ p ∂P) ≤
      ENNReal.ofReal ((1 - w)⁻¹ ^ p) *
        (ENNReal.ofReal ((1 - v)⁻¹) * (C * ENNReal.ofReal (T ^ q * (2 ^ (1 - q)) ^ j))) := by
  refine (lintegral_mono fun o => weighted_rpow_le _ p w hp hw hw1).trans ?_
  have hm (i : ℕ) : AEMeasurable
      (fun o => ENNReal.ofReal ((w ^ p)⁻¹ ^ i) * maxIncrement hT (Y o) (j + i) ^ p) P :=
    ((maxIncrement_aemeasurable hT Y hY _).pow_const p).const_mul _
  rw [lintegral_const_mul'' _ (AEMeasurable.tsum hm)]
  gcongr
  exact weighted_tail_moment hT Y hY p q C hq hT0 h v w hv hv1 hwp hvv j

end SigmaModel.Bg.PathLimitDyadic
