module

public import SigmaModel.Proofs.Cost.PathLength.LossApplication

/-!
# Total loss of the successive projection path (L5081–L5089)

The initial projection is bounded separately, and each later projection
contributes the product of the incoming size and the chord error.
-/

public section

open MeasureTheory
open scoped ENNReal
open Classical

namespace SigmaModel.CostPathLength

open FormCalc CostTraceLow HistoryPath

section

variable {n J : ℕ} (t : ℕ → ℕ) [∀ i, NeZero (t i)]
variable (D : HistoryPath (rectChain t t) n J)
variable (E : Matrix (Fin n) (Fin n) ℝ) (g : ℕ → StepGrid) (b : ℕ → ℝ)
variable (β r m : ℝ)

@[expose] noncomputable def lossNormAt (i : ℕ) : ℝ≥0∞ :=
  slowNorm β r D.Q m (hatArray (rectChain t t) g b (D.lossField E i))
    (torusLaw β (t 0) (t 0) n)

/-- Bounds from the fixed rotation theorem on the discarded rotations. -/
structure FixedBounds (q A C : ℝ) : Prop where
  estimate : ∀ i, i < D.levels.length →
    lossNormAt t D E g b β r m i ≤ ENNReal.ofReal (C * A * Real.sqrt (D.B (D.k i) / β)) *
      (ENNReal.ofReal (D.B (D.k i) ^ (-(1 / 2 : ℝ))) *
        costSpatialMoment D.μ (2 * q) D.Q (D.lossSize E i) +
        ENNReal.ofReal (D.B (D.k i) ^ (-5 : ℝ)))

theorem first_loss_bound [IsProbabilityMeasure D.μ]
    (hE : E.transpose = -E) (hN : soNormSq E ≤ 1)
    (q A C : ℝ) (hq : 0 < q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hB : 1 ≤ D.B D.m) (hβ : 0 < β)
    (hfix : FixedBounds t D E g b β r m q A C) :
    lossNormAt t D E g b β r m 0 ≤
      ENNReal.ofReal (C * A * Real.sqrt (D.B D.m / β) * (2 * D.B D.m ^ (-(1 / 3 : ℝ)))) := by
  have h0 : 0 < D.levels.length := List.length_pos_iff.mpr (levels_ne_nil _ _)
  have h := hfix.estimate 0 h0
  have hk : D.k 0 = D.m := level_zero _ _
  rw [hk] at h
  have hM : costSpatialMoment D.μ (2 * q) D.Q (D.lossSize E 0) ≤ ENNReal.ofReal 1 :=
    spatial_const_le (by positivity) D.Q D.Q_ne _ 1 zero_le_one
      (fun x _ ω => D.lossSize_le_one E hE hN 0 x ω)
  have hp : 0 < D.B D.m := zero_lt_one.trans_le hB
  refine h.trans ?_
  calc
    _ ≤ ENNReal.ofReal (C * A * Real.sqrt (D.B D.m / β)) *
        (ENNReal.ofReal (D.B D.m ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal 1 +
          ENNReal.ofReal (D.B D.m ^ (-5 : ℝ))) := by
      gcongr
    _ = ENNReal.ofReal (C * A * Real.sqrt (D.B D.m / β) *
        (D.B D.m ^ (-(1 / 2 : ℝ)) + D.B D.m ^ (-5 : ℝ))) := by
      rw [ENNReal.ofReal_one, mul_one,
        ← ENNReal.ofReal_add (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _),
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (first_loss_scale hB) (by positivity)

theorem next_loss_bound (hE : E.transpose = -E)
    (q A C Cm Cc : ℝ) (hq : 0 < q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hCm : 0 ≤ Cm) (hCc : 0 ≤ Cc) (hβ : 0 < β)
    (hB : 1 ≤ D.B D.m) (hfix : FixedBounds t D E g b β r m q A C)
    (i : ℕ) (hi : i + 1 < D.levels.length)
    (hb : D.B D.m ≤ D.B (D.k i)) (hb' : D.B (D.k i) ≤ D.B (D.k (i + 1)))
    (hdouble : D.B (D.k (i + 1)) ≤ 2 * D.B (D.k i))
    (hmom : costSpatialMoment D.μ (4 * q) D.Q (D.size E i) ≤ ENNReal.ofReal Cm)
    (hc : ∀ x, eLpNorm (fun ω => (D.spin ω x (D.k (i + 1)) : Amb n) -
      (D.spin ω x (D.k i) : Amb n)) (ENNReal.ofReal (4 * q)) D.μ ≤
        ENNReal.ofReal (Cc * Real.sqrt ((D.k i - D.k (i + 1) : ℕ) / D.B (D.k i)))) :
    lossNormAt t D E g b β r m (i + 1) ≤
      ENNReal.ofReal (C * A * Real.sqrt (D.B D.m / β) * (4 * (Cm * Cc) + 1) *
        D.B (D.k i) ^ (-(2 / 3 : ℝ))) := by
  let a := D.B (D.k i)
  let a' := D.B (D.k (i + 1))
  let h : ℝ := (D.k i - D.k (i + 1) : ℕ)
  have ha : 0 < a := by linarith
  have ha' : 0 < a' := by linarith
  have hh : 0 ≤ h := by positivity
  have hdep : h ≤ 2 * a ^ (2 / 3 : ℝ) := by
    have he : D.k (i + 1) = costNextLevel D.B (D.k i) := (level_succ hi).1
    dsimp [h, a]
    rw [he]
    exact next_depth (hB.trans hb)
  have hM := D.lossSize_moment E hE i hi (2 * q) Cm (Cc * Real.sqrt (h / a))
    (by positivity) hCm (by positivity)
    (by simpa only [show 2 * (2 * q) = 4 * q by ring] using hmom)
    (by simpa only [h, a, show 2 * (2 * q) = 4 * q by ring] using hc)
  refine (hfix.estimate (i + 1) hi).trans ?_
  calc
    _ ≤ ENNReal.ofReal (C * A * Real.sqrt (a' / β)) *
        (ENNReal.ofReal (a' ^ (-(1 / 2 : ℝ))) *
          ENNReal.ofReal (Real.sqrt (D.B D.m / a) * (Cm * Cc) * Real.sqrt (h / a)) +
          ENNReal.ofReal (a' ^ (-5 : ℝ))) := by
      gcongr
      simpa only [a, mul_assoc] using hM
    _ = ENNReal.ofReal (C * A * (Real.sqrt (a' / β) *
        (a' ^ (-(1 / 2 : ℝ)) * (Real.sqrt (D.B D.m / a) * (Cm * Cc) * Real.sqrt (h / a)) +
          a' ^ (-5 : ℝ)))) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha'.le _),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have he := mul_le_mul_of_nonneg_left (next_loss_scale hB hb hb' hdouble hβ hh hdep
        (mul_nonneg hCm hCc)) (mul_nonneg hC hA)
      convert he using 1; ring

/-- The fixed-rotation costs along the path sum to the required relative loss. -/
theorem total_loss_bound (Ag : ℕ → ℝ) (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hr : ∀ k < J, (g k).IsRegular Ag ∧ 0 < b k)
    (_q A C Cm Cc Csum : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C) (hCm : 0 ≤ Cm) (hCc : 0 ≤ Cc)
    (_hCsum : 0 ≤ Csum)
    (hfirst : lossNormAt t D E g b β r m 0 ≤
      ENNReal.ofReal (C * A * Real.sqrt (D.B D.m / β) * (2 * D.B D.m ^ (-(1 / 3 : ℝ)))))
    (hnext : ∀ i, i + 1 < D.levels.length → lossNormAt t D E g b β r m (i + 1) ≤
      ENNReal.ofReal (C * A * Real.sqrt (D.B D.m / β) * (4 * (Cm * Cc) + 1) *
        D.B (D.k i) ^ (-(2 / 3 : ℝ))))
    (hsum : (D.levels.map (fun l => D.B l ^ (-(2 / 3 : ℝ)))).sum ≤
      Csum * D.B D.m ^ (-(1 / 3 : ℝ))) :
    slowNorm β r D.Q m (hatArray (rectChain t t) g b (fun ω =>
      rotArr (𝕜 := ℝ) (fun x => if x ∈ D.S then 1 else 0)
        (fun x => E - costPathFinal (D.spin ω x) D.B D.m E) (ω 0)))
        (torusLaw β (t 0) (t 0) n) ≤
      ENNReal.ofReal (C * (2 + (4 * (Cm * Cc) + 1) * Csum) *
        A * Real.sqrt (D.B D.m / β) * D.B D.m ^ (-(1 / 3 : ℝ))) := by
  have he : (fun ω => rotArr (𝕜 := ℝ) (fun x => if x ∈ D.S then 1 else 0)
      (fun x => E - costPathFinal (D.spin ω x) D.B D.m E) (ω 0)) =
      fun ω => ∑ i ∈ Finset.range D.levels.length, D.lossField E i ω := by
    funext ω
    convert (D.lossField_sum E ω).symm using 1
    congr 1
    funext x
    by_cases hx : x ∈ D.S <;> simp [hx]
  rw [he]
  refine (slowNorm_hat_sum t g b Ag hn hr β r m hm D.Q _ _
    (fun i _ => D.lossField_continuous E i)).trans ?_
  change (∑ i ∈ Finset.range D.levels.length, lossNormAt t D E g b β r m i) ≤ _
  have hlen : D.levels.length = D.last + 1 := by
    change (costLevels D.B D.m).length = (costLevels D.B D.m).length - 1 + 1
    have := List.length_pos_iff.mpr (levels_ne_nil D.B D.m)
    omega
  rw [hlen, Finset.sum_range_succ']
  let w := C * A * Real.sqrt (D.B D.m / β)
  let k := 4 * (Cm * Cc) + 1
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hsum' : ∑ i ∈ Finset.range D.last, D.B (D.k i) ^ (-(2 / 3 : ℝ)) ≤
      Csum * D.B D.m ^ (-(1 / 3 : ℝ)) :=
    (sum_level_errors D.B D.m _ (fun l hl => Real.rpow_nonneg
      (D.stiffness_pos l (CostAngleSpeed.mem_levels_le hl)).le _)).trans hsum
  calc
    _ ≤ (∑ i ∈ Finset.range D.last, ENNReal.ofReal (w * k * D.B (D.k i) ^
        (-(2 / 3 : ℝ)))) + ENNReal.ofReal (w * (2 * D.B D.m ^ (-(1 / 3 : ℝ)))) := by
      apply add_le_add _ hfirst
      exact Finset.sum_le_sum fun i hi => hnext i (by
        have := Finset.mem_range.mp hi
        omega)
    _ = ENNReal.ofReal (w * k * (∑ i ∈ Finset.range D.last, D.B (D.k i) ^
        (-(2 / 3 : ℝ))) + w * (2 * D.B D.m ^ (-(1 / 3 : ℝ)))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => by
          apply mul_nonneg (mul_nonneg hw hk)
          exact Real.rpow_nonneg (D.stiffness_pos _ (D.k_le (by
            have := Finset.mem_range.mp hi
            have := D.last_lt
            omega))).le _),
        ← Finset.mul_sum, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hw hk)
          (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (D.stiffness_pos _ (D.k_le (by
            have := Finset.mem_range.mp hi
            have := D.last_lt
            omega))).le _))
          (mul_nonneg hw (mul_nonneg (by norm_num) (Real.rpow_nonneg
            (D.stiffness_pos _ le_rfl).le _)))]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_left hsum' (mul_nonneg hw hk)
      dsimp [w, k] at h ⊢
      nlinarith only [h]

end

end SigmaModel.CostPathLength
