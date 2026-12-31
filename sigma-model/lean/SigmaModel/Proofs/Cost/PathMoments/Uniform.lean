module

public import SigmaModel.Proofs.Cost.PathMoments.Spatial
public import SigmaModel.Proofs.Cost.PathMoments.Step

/-!
# Uniform retained and discarded path moments (L5062–L5072)
-/

public section

open MeasureTheory
open scoped ENNReal Matrix
open Classical

namespace SigmaModel.CostPathMoments

open CostPathLength CostPathLength.HistoryPath FormCalc

variable {n J : ℕ} {X : TorusChain} (D : HistoryPath X n J)

theorem initial_size_bound (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (hN : soNormSq A ≤ 1) (x : X.Grp 0) (ω : X.LocHistory J n) :
    D.size A 0 x ω ≤ 1 := by
  unfold HistoryPath.size
  rw [show D.k 0 = D.m from level_zero _ _]
  by_cases hx : x ∈ D.S
  · simp only [hx, ite_true]
    have hm := D.stiffness_pos _ le_rfl
    rw [div_self hm.ne', Real.sqrt_one, one_mul]
    have h : soNormSq (D.R A 0 x ω) ≤ 1 := (retain_norm_le _ _ hA _).trans hN
    simpa using Real.sqrt_le_sqrt h
  · simp [hx]

/-- The moment recurrence is bounded uniformly over every selected index. -/
theorem retained_power_bound [IsProbabilityMeasure D.μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (hN : soNormSq A ≤ 1) {p C T : ℝ} (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hB : ∀ k ≤ D.m, 1 ≤ D.B k)
    (hs : ((D.levels.map fun k => D.B k ^ (-(1 / 2 : ℝ))).sum) ≤ T)
    (hstep : ∀ i, i + 1 < D.levels.length →
      spatialPower D.μ p D.Q (D.size A (i + 1)) ≤
        (1 + D.B (D.k i) ^ (-(1 / 2 : ℝ))) * spatialPower D.μ p D.Q (D.size A i) +
          C ^ (3 * p + 3) * (D.B (D.k i))⁻¹) :
    ∀ i < D.levels.length, spatialPower D.μ p D.Q (D.size A i) ≤
      (1 + C ^ (3 * p + 3)) * Real.exp T := by
  let N := D.last
  let M := fun i => spatialPower D.μ p D.Q (D.size A i)
  let e := fun i => D.B (D.k i) ^ (-(1 / 2 : ℝ))
  have he (i : ℕ) (hi : i < N) : 0 ≤ e i := by
    exact Real.rpow_nonneg (D.stiffness_pos _ (D.k_le (by
      have := D.last_lt
      omega : i < D.levels.length))).le _
  have hM : M 0 ≤ 1 := spatialPower_le_one (by linarith) D.Q_ne _
    (fun x _ => D.size_continuous A 0 x) (fun x _ => size_nonneg D A 0 x)
    (fun x _ => initial_size_bound D A hA hN x)
  have hsum : ∑ i ∈ Finset.range N, e i ≤ T :=
    (sum_level_errors D.B D.m (fun k => D.B k ^ (-(1 / 2 : ℝ)))
      (fun k hk => Real.rpow_nonneg (D.stiffness_pos _
        (CostAngleSpeed.mem_levels_le hk)).le _)).trans hs
  have hr := recurrence_bound N M e (C ^ (3 * p + 3)) T (by positivity) he hM ?_ hsum
  · intro i hi
    exact hr i (by dsimp [N, HistoryPath.last]; omega)
  · intro i hi
    have hil : i + 1 < D.levels.length := by dsimp [N, HistoryPath.last] at hi; omega
    refine (hstep i hil).trans (add_le_add_right ?_ _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (hB _ (D.k_le (by omega))) (by norm_num)

/-- The discarded projection at a selected index, with the scaling in the target. -/
@[expose] noncomputable def discardedSize (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (x : X.Grp 0) (ω : X.LocHistory J n) : ℝ :=
  if x ∈ D.S then
    let v := ((costPath (fun k => D.spin ω x k) A D.levels)[i]?).getD (0, 0, 0)
    Real.sqrt (D.B v.1 / D.B D.m) * Real.sqrt (soNormSq v.2.2)
  else 0

theorem discarded_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (i : ℕ)
    (x : X.Grp 0) (ω : X.LocHistory J n) : 0 ≤ discardedSize D A i x ω := by
  unfold discardedSize
  split <;> positivity

theorem discarded_initial (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (hN : soNormSq A ≤ 1) (x : X.Grp 0) (ω : X.LocHistory J n) :
    discardedSize D A 0 x ω ≤ 1 := by
  unfold discardedSize
  by_cases hx : x ∈ D.S
  · simp only [hx, ite_true]
    have hi : 0 < D.levels.length := by have := D.last_lt; omega
    rw [path_entry _ _ _ _ hi]
    have h0 : getElem D.levels 0 hi = D.m := by rw [← level_eq hi, level_zero]
    simp only [h0, List.take_zero, retain, List.foldl_nil]
    rw [div_self (D.stiffness_pos _ le_rfl).ne', Real.sqrt_one, one_mul]
    have h := ((projection_contract (D.spin ω x D.m) A hA).2).trans hN
    simpa using Real.sqrt_le_sqrt h
  · simp [hx]

theorem discarded_succ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    {i : ℕ} (hi : i + 1 < D.levels.length)
    (hratio : D.B (D.k (i + 1)) ≤ 2 * D.B (D.k i))
    (x : X.Grp 0) (ω : X.LocHistory J n) :
    discardedSize D A (i + 1) x ω ≤ 2 * D.size A i x ω := by
  unfold discardedSize HistoryPath.size
  by_cases hx : x ∈ D.S
  · simp only [hx, ite_true]
    rw [path_entry _ _ _ _ hi, ← level_eq hi]
    change Real.sqrt (D.B (D.k (i + 1)) / D.B D.m) *
      Real.sqrt (soNormSq (verticalPart (D.spin ω x (D.k (i + 1))) (D.R A i x ω))) ≤ _
    have hb := D.stiffness_pos _ (D.k_le (by omega : i < D.levels.length))
    have hm := D.stiffness_pos _ le_rfl
    have hsc : Real.sqrt (D.B (D.k (i + 1)) / D.B D.m) ≤
        2 * Real.sqrt (D.B (D.k i) / D.B D.m) := by
      have he : D.B (D.k (i + 1)) / D.B D.m ≤ 4 * (D.B (D.k i) / D.B D.m) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hm.le
        linarith
      have h := Real.sqrt_le_sqrt he
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
      exact h
    have hproj := (projection_contract (D.spin ω x (D.k (i + 1))) _
      (D.R_skew A hA i x ω)).2
    exact (mul_le_mul hsc (Real.sqrt_le_sqrt hproj)
      (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  · simp [hx]

/-- Pointwise nonnegative domination implies the same spatial moment bound. -/
theorem spatial_mono {p : ℝ} (hp : 0 < p) {f g : X.Grp 0 → X.LocHistory J n → ℝ}
    (hf : ∀ x ∈ D.Q, ∀ ω, 0 ≤ f x ω) (hfg : ∀ x ∈ D.Q, ∀ ω, f x ω ≤ g x ω) :
    costSpatialMoment D.μ p D.Q f ≤ costSpatialMoment D.μ p D.Q g := by
  unfold costSpatialMoment
  apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp.le)
  gcongr with x hx ω
  · exact hf x hx ω
  · exact hfg x hx ω

theorem spatial_scale [IsProbabilityMeasure D.μ] {p : ℝ} (hp : 0 < p)
    (f : X.Grp 0 → X.LocHistory J n → ℝ)
    (hf : ∀ x ∈ D.Q, Continuous (f x)) (hf₀ : ∀ x ∈ D.Q, ∀ ω, 0 ≤ f x ω) :
    costSpatialMoment D.μ p D.Q (fun x ω => 2 * f x ω) =
      2 * costSpatialMoment D.μ p D.Q f := by
  have hcont (x : X.Grp 0) (hx : x ∈ D.Q) : Continuous (fun ω => 2 * f x ω) :=
    continuous_const.mul (hf x hx)
  have hnon (x : X.Grp 0) (hx : x ∈ D.Q) (ω : X.LocHistory J n) :
      0 ≤ 2 * f x ω := by positivity [hf₀ x hx ω]
  rw [spatialPower_eq_moment (μ := D.μ) hp D.Q_ne (fun x ω => 2 * f x ω) hcont hnon,
    spatialPower_eq_moment hp D.Q_ne _ hf hf₀]
  have he : spatialPower D.μ p D.Q (fun x ω => 2 * f x ω) =
      (2 : ℝ) ^ p * spatialPower D.μ p D.Q f := by
    unfold spatialPower
    have hh (x : X.Grp 0) (hx : x ∈ D.Q) :
        (∫ ω, (2 * f x ω) ^ p ∂D.μ) = (2 : ℝ) ^ p * ∫ ω, f x ω ^ p ∂D.μ := by
      simp_rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (hf₀ x hx _)]
      exact integral_const_mul _ _
    rw [Finset.sum_congr rfl hh, ← Finset.mul_sum]
    ring
  rw [he, ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _
    (inv_nonneg.mpr hp.le), ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le,
    ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
  norm_num

/-- The two coordinate projections have bounded spatial moments. -/
theorem pair_moment_bound [IsProbabilityMeasure D.μ]
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A)
    (hN : soNormSq A ≤ 1) {p K : ℝ} (hp : 0 < p) (hK : 1 ≤ K)
    (hM : ∀ i < D.levels.length, spatialPower D.μ p D.Q (D.size A i) ≤ K)
    (hratio : ∀ i, i + 1 < D.levels.length → D.B (D.k (i + 1)) ≤ 2 * D.B (D.k i))
    (i : ℕ) (hi : i < D.levels.length) :
    costSpatialMoment D.μ p D.Q (D.size A i) +
      costSpatialMoment D.μ p D.Q (discardedSize D A i) ≤ ENNReal.ofReal (3 * K ^ p⁻¹) := by
  have hr (j : ℕ) (hj : j < D.levels.length) :
      costSpatialMoment D.μ p D.Q (D.size A j) ≤ ENNReal.ofReal (K ^ p⁻¹) := by
    rw [spatialPower_eq_moment hp D.Q_ne _ (fun x _ => D.size_continuous A j x)
      (fun x _ => size_nonneg D A j x),
      ← ENNReal.ofReal_rpow_of_nonneg (by linarith : 0 ≤ K) (inv_nonneg.mpr hp.le)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hM j hj)) (inv_nonneg.mpr hp.le)
  have hv : costSpatialMoment D.μ p D.Q (discardedSize D A i) ≤
      2 * ENNReal.ofReal (K ^ p⁻¹) := by
    cases i with
    | zero =>
      have h := spatial_mono D hp (f := discardedSize D A 0) (g := fun _ _ => 1)
        (fun x _ => discarded_nonneg D A 0 x) (fun x _ => discarded_initial D A hA hN x)
      have hone : costSpatialMoment D.μ p D.Q (fun _ _ => 1) ≤ 1 := by
        rw [spatialPower_eq_moment hp D.Q_ne _ (fun _ _ => continuous_const)
          (fun _ _ _ => zero_le_one)]
        have hh := spatialPower_le_one (μ := D.μ) hp.le D.Q_ne (fun _ _ => 1)
          (fun _ _ => continuous_const) (fun _ _ _ => zero_le_one) (fun _ _ _ => le_rfl)
        exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hh)
          (inv_nonneg.mpr hp.le)).trans_eq (by simp)
      refine (h.trans hone).trans ?_
      have hroot : 1 ≤ K ^ p⁻¹ := Real.one_le_rpow hK (inv_nonneg.mpr hp.le)
      calc
        1 ≤ ENNReal.ofReal (K ^ p⁻¹) := by exact ENNReal.one_le_ofReal.mpr hroot
        _ ≤ _ := by exact le_mul_of_one_le_left' (by norm_num)
    | succ j =>
      have h := spatial_mono D hp (f := discardedSize D A (j + 1))
        (g := fun x ω => 2 * D.size A j x ω) (fun x _ => discarded_nonneg D A (j + 1) x)
        (fun x _ => discarded_succ D A hA hi (hratio j hi) x)
      rw [spatial_scale D hp _ (fun x _ => D.size_continuous A j x)
        (fun x _ => size_nonneg D A j x)] at h
      exact h.trans (by gcongr; exact hr j (by omega))
  refine (add_le_add (hr i hi) hv).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num
  rw [← one_add_mul, show (1 + 2 : ℝ≥0∞) = 3 by norm_num]

end SigmaModel.CostPathMoments

