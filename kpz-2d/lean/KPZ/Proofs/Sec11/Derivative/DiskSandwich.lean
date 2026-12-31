module

public import KPZ.Proofs.Sec11.Derivative.DiskGeometry
public import KPZ.Proofs.Sec11.Derivative.StartMass
import KPZ.Proofs.Sec11.Derivative.MassAlgebra

/-! # The disk mass compared with probes at the end of the free segment -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

/-- The path makes a jump larger than the prescribed physical distance. -/
@[expose] public noncomputable def jumpFactor (s D : ℝ) : Path → ℝ≥0∞ :=
  {X | D < ‖X (s + 1) - X s‖}.indicator 1

/-- The path is in a periodic disk at the prescribed time. -/
@[expose] public noncomputable def diskFactor (l : ℝ≥0∞) (R : ℝ) (x : Plane) (r s : ℝ) :
    Path → ℝ≥0∞ := fun X => (periodicDisk l R x r).indicator 1 (X s)

/-- The Gaussian factor at the end of the free segment. -/
@[expose] public noncomputable def gaussian (q : Plane) (z : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(‖z - q‖ ^ 2) / 2))

public theorem measurable_jumpFactor (s D : ℝ) : Measurable (jumpFactor s D) := by
  apply measurable_one.indicator
  exact (isOpen_lt continuous_const
    ((continuous_eval_const _).sub (continuous_eval_const _)).norm).measurableSet

public theorem measurable_diskFactor (l : ℝ≥0∞) (R : ℝ) (x : Plane) (r s : ℝ) :
    Measurable (diskFactor l R x r s) :=
  (measurable_one.indicator (periodicDisk_open l R x r).measurableSet).comp
    (ContinuousMap.measurable_eval s)

public theorem measurable_gaussian (q : Plane) : Measurable (gaussian q) := by
  unfold gaussian
  fun_prop

/-- Membership of the original disk is dominated by the enlarged disk at the
later time and the large-displacement event. -/
public theorem diskFactor_le_next_add_jump {l : ℝ≥0∞} {R κ r s : ℝ} {x : Plane} :
    diskFactor l R x r s ≤ diskFactor l R x (r + κ) (s + 1) + jumpFactor s (R * κ) := by
  intro X
  by_cases h : X s ∈ periodicDisk l R x r
  · by_cases hj : R * κ < ‖X (s + 1) - X s‖
    · simp [diskFactor, jumpFactor, h, hj]
    · have h' := mem_periodicDisk_expand h (by
        rw [dist_eq_norm]
        exact le_of_not_gt hj)
      simp [diskFactor, jumpFactor, h, hj, h']
  · simp [diskFactor, h]

/-- At the later time the Gaussian probe is bounded by the initial disk, the
large-displacement event and an explicit uniform Gaussian error. -/
public theorem gaussian_le_diskFactor_add_jump {l : ℝ≥0∞} {R κ r s : ℝ} {x q : Plane}
    (hR : 0 < R) (hκ : 0 ≤ κ) (hq : dist q x < r - 2 * κ) :
    (fun X : Path => gaussian (R • q) (X (s + 1))) ≤
      (diskFactor l R x r s + jumpFactor s (R * κ)) +
        fun _ => ENNReal.ofReal (Real.exp (-((R * κ) ^ 2) / 2)) := by
  intro X
  have hb : gaussian (R • q) (X (s + 1)) ≤ 1 := by
    rw [gaussian, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  by_cases hd : X s ∈ periodicDisk l R x r
  · exact hb.trans (by
      simp only [Pi.add_apply, diskFactor, indicator_of_mem hd, Pi.one_apply]
      exact (le_self_add (α := ℝ≥0∞)).trans le_self_add)
  by_cases hj : R * κ < ‖X (s + 1) - X s‖
  · exact hb.trans (by simp [diskFactor, jumpFactor, hd, hj])
  have he : X (s + 1) ∉ periodicDisk l R x (r - κ) := by
    intro ht
    have hh := mem_periodicDisk_expand ht (z' := X s) (κ := κ) (by
      rw [dist_comm, dist_eq_norm]
      exact le_of_not_gt hj)
    exact hd (by simpa only [sub_add_cancel] using hh)
  have hq' : dist q x < (r - κ) - κ := by linarith
  have hga := gaussian_le_of_not_mem_periodicDisk hR hκ hq' he
  simpa only [Pi.add_apply, diskFactor, jumpFactor, indicator_of_notMem hd,
    indicator_of_notMem (show X ∉ {X | R * κ < ‖X (s + 1) - X s‖} from hj),
    zero_add, gaussian] using ENNReal.ofReal_le_ofReal hga

/-- Integrating the two pathwise bounds and normalizing gives the disk sandwich
before applying any noise removals. -/
public theorem initialMass_disk_sandwich {η : Mollifier} {Cw : ℝ} (S : StationaryScale η Cw)
    {s t R κ r : ℝ} {x q y : Plane} (ω : S.Ω)
    (hR : 0 < R) (hκ : 0 ≤ κ) (hq : dist q x < r - 2 * κ) :
    let M (G : Path → ℝ≥0∞) := initialMass η S.d S.v S.ξ (Icc s t) s (t + 1) y
      (fun ω' => center S.side (S.H s ω')) G ω
    let B := M 1
    let J := M (jumpFactor s (R * κ)) / B
    let D := M (diskFactor S.side R x r s) / B
    let E := M (diskFactor S.side R x (r + κ) (s + 1)) / B
    let Q := M (fun X => gaussian (R • q) (X (s + 1))) / B
    B ≠ 0 → B ≠ ⊤ → D ≤ E + J ∧ Q ≤ D + J + ENNReal.ofReal (Real.exp (-((R * κ) ^ 2) / 2)) := by
  dsimp only
  intro hB hBt
  let M (G : Path → ℝ≥0∞) := initialMass η S.d S.v S.ξ (Icc s t) s (t + 1) y
    (fun ω' => center S.side (S.H s ω')) G ω
  let G := diskFactor S.side R x r s
  let E := diskFactor S.side R x (r + κ) (s + 1)
  let J := jumpFactor s (R * κ)
  let Q : Path → ℝ≥0∞ := fun X => gaussian (R • q) (X (s + 1))
  let a := ENNReal.ofReal (Real.exp (-((R * κ) ^ 2) / 2))
  change M G / M 1 ≤ M E / M 1 + M J / M 1 ∧
    M Q / M 1 ≤ M G / M 1 + M J / M 1 + a
  have hl : 0 < S.side := (by norm_num : (0 : ℝ≥0∞) < 8).trans_le S.side_ge
  have hmeG : Measurable G := measurable_diskFactor ..
  have hmeE : Measurable E := measurable_diskFactor ..
  have hmeJ : Measurable J := measurable_jumpFactor ..
  have hAdd {U V : Path → ℝ≥0∞} (hU : Measurable U) : M (U + V) = M U + M V :=
    initialMass_add S.window.d_pos S.window.v_pos.le hl S.white.measurable_uncurry
      measurableSet_Icc hU
  have hE : M G ≤ M E + M J :=
    (initialMass_mono diskFactor_le_next_add_jump).trans_eq (hAdd hmeE)
  have ha : M (fun _ => a) = a * M 1 := by
    simpa only [Pi.one_apply, mul_one] using
      (show M (fun X => a * (1 : Path → ℝ≥0∞) X) = a * M 1 from
        initialMass_const_mul ENNReal.ofReal_ne_top 1)
  have hQ : M Q ≤ M G + M J + a * M 1 := by
    apply (initialMass_mono (gaussian_le_diskFactor_add_jump (l := S.side) (s := s) hR hκ hq)).trans_eq
    change M ((G + J) + fun _ => a) = _
    rw [hAdd (hmeG.add hmeJ), hAdd hmeG, ha]
  constructor
  · rw [← ENNReal.add_div]
    exact ENNReal.div_le_div_right hE _
  · have hh : (a * M 1) / M 1 = a := by
      rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, ENNReal.div_self hB hBt, mul_one]
    rw [← ENNReal.add_div, ← hh, ← ENNReal.add_div]
    exact ENNReal.div_le_div_right hQ _

end KPZ.DerivativeProof
