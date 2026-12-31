module

public import SigmaModel.Proofs.Cal.FillContinuous.Grid
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Hausdorff dimensions for the pole choice in CalFillContinuous, P2:L4598. -/

public section

namespace SigmaModel.CalFillContinuous
open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section

theorem isCompact_boxBoundary (m : ℕ) : IsCompact (boxBoundary m) := by
  have he : boxBoundary m =
      Icc 0 1 ∩ ⋃ i : Fin m, ({x | x i = (0 : ℝ)} ∪ {x | x i = (1 : ℝ)}) := by
    ext x
    simp [boxBoundary]
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const))

theorem nonempty_boxBoundary {m : ℕ} (hm : 0 < m) : Nonempty (boxBoundary m) :=
  ⟨⟨0, ⟨⟨le_rfl, zero_le_one⟩, ⟨⟨0, hm⟩, Or.inl rfl⟩⟩⟩⟩

private theorem dimH_face {m : ℕ} (i : Fin (m + 1)) (c : ℝ) :
    dimH {x : Fin (m + 1) → ℝ | x i = c} ≤ m := by
  let f : (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun x => i.insertNth c x
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.mk_one
    intro x y
    simp only [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp [f]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [f] using norm_le_pi_norm (x - y) k
  have he : range f = {x | x i = c} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp [f]
    · intro hx
      refine ⟨fun j => x (i.succAbove j), funext fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        simpa [f] using hx.symm
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [f]
  rw [← he, ← Real.dimH_univ_pi_fin m]
  exact hf.dimH_range_le

theorem dimH_boxBoundary {m : ℕ} (hm : 0 < m) :
    dimH (univ : Set (boxBoundary m)) ≤ (m - 1 : ℕ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hi := (isometry_subtype_coe (s := boxBoundary (m + 1))).dimH_image univ
  rw [image_univ, Subtype.range_coe] at hi
  rw [← hi]
  change dimH (boxBoundary (m + 1)) ≤ (m : ℝ≥0∞)
  calc
    _ ≤ dimH (⋃ i : Fin (m + 1), ({x | x i = (0 : ℝ)} ∪ {x | x i = (1 : ℝ)})) :=
      dimH_mono (fun x hx => by
        obtain ⟨i, hi⟩ := hx.2
        exact mem_iUnion.mpr ⟨i, hi⟩)
    _ ≤ _ := by
      rw [dimH_iUnion]
      exact iSup_le fun i => by
        rw [dimH_union]
        exact max_le (dimH_face i 0) (dimH_face i 1)

theorem dimH_sphere_lower {n : ℕ} (hn : 0 < n) :
    ((n - 1 : ℕ) : ℝ≥0∞) ≤ dimH (univ : Set (Sph n)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (n : ℝ≥0∞) ≤ dimH (univ : Set (Sph (n + 1)))
  let proj : Sph (n + 1) → (Fin n → ℝ) := fun x i => (x.val : Amb (n + 1)) i.succ
  have hl : LipschitzWith 1 proj := by
    apply LipschitzWith.mk_one
    intro x y
    change dist (proj x) (proj y) ≤ dist x.val y.val
    simp only [dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun i => PiLp.norm_apply_le (x.val - y.val) i.succ
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : ball (0 : Fin n → ℝ) r ⊆ range proj := by
    intro y hy
    have hcoord (i : Fin n) : |y i| ≤ r :=
      ((pi_norm_lt_iff hr).mp (mem_ball_zero_iff.mp hy) i).le
    let s : ℝ := ∑ i, (y i) ^ 2
    have hs : s ≤ 1 := by
      calc
        s ≤ ∑ _ : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs (y i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ ≤ 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r]
          have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_pow, one_pow, mul_one_div]
          apply (div_le_one (pow_pos hp 2)).mpr
          nlinarith [sq_nonneg (n : ℝ)]
    let v : Amb (n + 1) := WithLp.toLp 2 (Fin.cons (Real.sqrt (1 - s)) y)
    have hv : ‖v‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ]
      change Real.sqrt (‖Real.sqrt (1 - s)‖ ^ 2 + ∑ i, ‖y i‖ ^ 2) = 1
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sub_nonneg.mpr hs)]
      simp only [Real.norm_eq_abs, sq_abs]
      change Real.sqrt (1 - s + s) = 1
      rw [sub_add_cancel, Real.sqrt_one]
    refine ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv⟩, funext fun i => ?_⟩
    change Fin.cons (α := fun _ => ℝ) (Real.sqrt (1 - s)) y i.succ = y i
    rw [Fin.cons_succ]
  calc
    _ = dimH (ball (0 : Fin n → ℝ) r) := (Real.dimH_ball_pi_fin 0 hr).symm
    _ ≤ dimH (range proj) := dimH_mono hb
    _ ≤ _ := hl.dimH_range_le

end
end SigmaModel.CalFillContinuous
