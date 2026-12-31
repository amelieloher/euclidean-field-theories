module

public import SigmaModel.Proofs.Moves.TerminalSelectors.FlowEnergy

/-!
# The two spins of a bond along the projected flow (CompactRegularFlowTests)

P2:L1625. The difference of the two spins and its first three time derivatives are at most a
constant times the chord plus the difference of the two cutoff values.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace Set
open scoped InnerProductSpace

namespace SigmaModel.CompactRegularFlowTests

variable {n : ℕ}

/-! ### The derivative fields of the projected flow -/

/-- The velocity field of the projected flow at unit rate. -/
@[expose] noncomputable def field1 (z u : Amb n) : Amb n := z - ⟪z, u⟫_ℝ • u

/-- The second derivative field. -/
@[expose] noncomputable def field2 (z u : Amb n) : Amb n :=
  -(⟪z, u⟫_ℝ • field1 z u + ⟪z, field1 z u⟫_ℝ • u)

/-- The third derivative field. -/
@[expose] noncomputable def field3 (z u : Amb n) : Amb n :=
  -((⟪z, u⟫_ℝ • field2 z u + ⟪z, field1 z u⟫_ℝ • field1 z u) +
    (⟪z, field1 z u⟫_ℝ • field1 z u + ⟪z, field2 z u⟫_ℝ • u))

private theorem inner_le {z v : Amb n} (hz : ‖z‖ = 1) : |⟪z, v⟫_ℝ| ≤ ‖v‖ := by
  simpa [hz] using abs_real_inner_le_norm z v

private theorem smul_le {c a b : ℝ} {v : Amb n} (hc : |c| ≤ a) (hv : ‖v‖ ≤ b) :
    ‖c • v‖ ≤ a * b := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hc hv (norm_nonneg _) ((abs_nonneg _).trans hc)

private theorem smul_sub_le {c c' a b d e : ℝ} {v v' : Amb n} (hc : |c| ≤ a)
    (hv : ‖v - v'‖ ≤ b) (hcc : |c - c'| ≤ d) (hv' : ‖v'‖ ≤ e) :
    ‖c • v - c' • v'‖ ≤ a * b + d * e := by
  have he : c • v - c' • v' = c • (v - v') + (c - c') • v' := by module
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (smul_le hc hv) (smul_le hcc hv'))

private theorem inner_sub_le {z v v' : Amb n} {d : ℝ} (hz : ‖z‖ = 1) (h : ‖v - v'‖ ≤ d) :
    |⟪z, v⟫_ℝ - ⟪z, v'⟫_ℝ| ≤ d := by
  rw [← inner_sub_right]
  exact (inner_le hz).trans h

theorem field1_le {z u : Amb n} (hz : ‖z‖ = 1) (hu : ‖u‖ ≤ 1) : ‖field1 z u‖ ≤ 2 := by
  have h := smul_le ((inner_le hz).trans hu) hu
  exact (norm_sub_le _ _).trans (by linarith)

theorem field2_le {z u : Amb n} (hz : ‖z‖ = 1) (hu : ‖u‖ ≤ 1) : ‖field2 z u‖ ≤ 4 := by
  have h1 := field1_le hz hu
  have a := smul_le ((inner_le hz).trans hu) h1
  have b := smul_le ((inner_le hz).trans h1) hu
  rw [field2, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

theorem field3_le {z u : Amb n} (hz : ‖z‖ = 1) (hu : ‖u‖ ≤ 1) : ‖field3 z u‖ ≤ 16 := by
  have h1 := field1_le hz hu
  have h2 := field2_le hz hu
  have a := smul_le ((inner_le hz).trans hu) h2
  have b := smul_le ((inner_le hz).trans h1) h1
  have c := smul_le ((inner_le hz).trans h2) hu
  rw [field3, norm_neg]
  refine (norm_add_le _ _).trans ?_
  linarith [norm_add_le (⟪z, u⟫_ℝ • field2 z u) (⟪z, field1 z u⟫_ℝ • field1 z u),
    norm_add_le (⟪z, field1 z u⟫_ℝ • field1 z u) (⟪z, field2 z u⟫_ℝ • u)]

theorem field1_lip {z u v : Amb n} (hz : ‖z‖ = 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖field1 z u - field1 z v‖ ≤ 2 * ‖u - v‖ := by
  have h := smul_sub_le ((inner_le hz).trans hu) (le_refl ‖u - v‖)
    (inner_sub_le hz (le_refl ‖u - v‖)) hv
  have he : field1 z u - field1 z v = -(⟪z, u⟫_ℝ • u - ⟪z, v⟫_ℝ • v) := by
    unfold field1
    abel
  rw [he, norm_neg]
  exact h.trans (by linarith)

theorem field2_lip {z u v : Amb n} (hz : ‖z‖ = 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖field2 z u - field2 z v‖ ≤ 8 * ‖u - v‖ := by
  have l1 := field1_lip hz hu hv
  have a := smul_sub_le ((inner_le hz).trans hu) l1 (inner_sub_le hz (le_refl ‖u - v‖))
    (field1_le hz hv)
  have b := smul_sub_le ((inner_le hz).trans (field1_le hz hu)) (le_refl ‖u - v‖)
    (inner_sub_le hz l1) hv
  have he : field2 z u - field2 z v =
      -((⟪z, u⟫_ℝ • field1 z u - ⟪z, v⟫_ℝ • field1 z v) +
        (⟪z, field1 z u⟫_ℝ • u - ⟪z, field1 z v⟫_ℝ • v)) := by
    unfold field2
    abel
  rw [he, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

theorem field3_lip {z u v : Amb n} (hz : ‖z‖ = 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖field3 z u - field3 z v‖ ≤ 40 * ‖u - v‖ := by
  have l1 := field1_lip hz hu hv
  have l2 := field2_lip hz hu hv
  have a := smul_sub_le ((inner_le hz).trans hu) l2 (inner_sub_le hz (le_refl ‖u - v‖))
    (field2_le hz hv)
  have b := smul_sub_le ((inner_le hz).trans (field1_le hz hu)) l1 (inner_sub_le hz l1)
    (field1_le hz hv)
  have c := smul_sub_le ((inner_le hz).trans (field2_le hz hu)) (le_refl ‖u - v‖)
    (inner_sub_le hz l2) hv
  have he : field3 z u - field3 z v =
      -(((⟪z, u⟫_ℝ • field2 z u - ⟪z, v⟫_ℝ • field2 z v) +
        (⟪z, field1 z u⟫_ℝ • field1 z u - ⟪z, field1 z v⟫_ℝ • field1 z v)) +
        ((⟪z, field1 z u⟫_ℝ • field1 z u - ⟪z, field1 z v⟫_ℝ • field1 z v) +
        (⟪z, field2 z u⟫_ℝ • u - ⟪z, field2 z v⟫_ℝ • v))) := by
    unfold field3
    abel
  rw [he, norm_neg]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_
  linarith

/-! ### The time derivatives along the flow of one spin -/

private theorem inner_deriv {w : ℝ → Amb n} {w' : Amb n} {t : ℝ} (z : Amb n)
    (h : HasDerivAt w w' t) : HasDerivAt (fun t => ⟪z, w t⟫_ℝ) ⟪z, w'⟫_ℝ t := by
  simpa using (hasDerivAt_const t z).inner ℝ h

variable (a : ℝ) (z u : Sph n) (t : ℝ)

theorem spin_deriv0 : HasDerivAt (fun t => projectedFlow a t z u)
    (a • field1 (z : Amb n) (projectedFlow a t z u)) t :=
  projectedFlow_deriv a t z u

theorem spin_deriv1 : HasDerivAt (fun t => a • field1 (z : Amb n) (projectedFlow a t z u))
    (a ^ 2 • field2 (z : Amb n) (projectedFlow a t z u)) t := by
  have h0 := spin_deriv0 a z u t
  have h := (((inner_deriv (z : Amb n) h0).smul h0).const_sub (z : Amb n)).const_smul a
  refine h.congr_deriv ?_
  simp only [field2, field1, inner_smul_right]
  module

theorem spin_deriv2 : HasDerivAt (fun t => a ^ 2 • field2 (z : Amb n) (projectedFlow a t z u))
    (a ^ 3 • field3 (z : Amb n) (projectedFlow a t z u)) t := by
  have h0 := spin_deriv0 a z u t
  have h1 : HasDerivAt (fun t => field1 (z : Amb n) (projectedFlow a t z u))
      (a • field2 (z : Amb n) (projectedFlow a t z u)) t := by
    have h := ((inner_deriv (z : Amb n) h0).smul h0).const_sub (z : Amb n)
    refine h.congr_deriv ?_
    simp only [field2, field1, inner_smul_right]
    module
  have h := ((((inner_deriv (z : Amb n) h0).smul h1).add
    ((inner_deriv (z : Amb n) h1).smul h0)).neg).const_smul (a ^ 2)
  refine h.congr_deriv ?_
  simp only [field3, inner_smul_right]
  module

/-! ### The difference of the two spins of a bond -/

variable (b : ℝ) (v : Sph n)

/-- The difference of the two spins along the flow with rates `a`, `b`. -/
@[expose] noncomputable def bondDiff (t : ℝ) : Amb n :=
  projectedFlow a t z u - projectedFlow b t z v

/-- Its first derivative. -/
@[expose] noncomputable def bondDiff1 (t : ℝ) : Amb n :=
  a • field1 (z : Amb n) (projectedFlow a t z u) - b • field1 (z : Amb n) (projectedFlow b t z v)

/-- Its second derivative. -/
@[expose] noncomputable def bondDiff2 (t : ℝ) : Amb n :=
  a ^ 2 • field2 (z : Amb n) (projectedFlow a t z u) -
    b ^ 2 • field2 (z : Amb n) (projectedFlow b t z v)

/-- Its third derivative. -/
@[expose] noncomputable def bondDiff3 (t : ℝ) : Amb n :=
  a ^ 3 • field3 (z : Amb n) (projectedFlow a t z u) -
    b ^ 3 • field3 (z : Amb n) (projectedFlow b t z v)

theorem bondDiff_deriv : HasDerivAt (bondDiff a z u b v) (bondDiff1 a z u b v t) t :=
  (spin_deriv0 a z u t).sub (spin_deriv0 b z v t)

theorem bondDiff1_deriv : HasDerivAt (bondDiff1 a z u b v) (bondDiff2 a z u b v t) t :=
  (spin_deriv1 a z u t).sub (spin_deriv1 b z v t)

theorem bondDiff2_deriv : HasDerivAt (bondDiff2 a z u b v) (bondDiff3 a z u b v t) t :=
  (spin_deriv2 a z u t).sub (spin_deriv2 b z v t)

theorem bondDiff_zero : bondDiff a z u b v 0 = (u : Amb n) - v := by
  rw [bondDiff, projectedFlow_zero, projectedFlow_zero]

private theorem unit_le (c : ℝ) (w : Sph n) : ‖projectedFlow c t z w‖ ≤ 1 :=
  (projectedFlow_norm c t z w).le

private theorem rate_le {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (k : ℕ) : |c ^ k| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg hc.1 _)]
  exact pow_le_one₀ hc.1 hc.2

/-- Bounds of the derivatives which do not see the chord. -/
theorem bondDiff_abs (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    ‖bondDiff a z u b v t‖ ≤ 2 ∧ ‖bondDiff1 a z u b v t‖ ≤ 4 ∧
      ‖bondDiff2 a z u b v t‖ ≤ 8 := by
  have hz : ‖(z : Amb n)‖ = 1 := norm_eq_of_mem_sphere z
  have ha1 : |a| ≤ 1 := by simpa using rate_le ha 1
  have hb1 : |b| ≤ 1 := by simpa using rate_le hb 1
  refine ⟨?_, ?_, ?_⟩
  · exact (norm_sub_le _ _).trans
      (by linarith [unit_le z t a u, unit_le z t b v])
  · have x := smul_le ha1 (field1_le hz (unit_le z t a u))
    have y := smul_le hb1 (field1_le hz (unit_le z t b v))
    exact (norm_sub_le _ _).trans (by linarith)
  · have x := smul_le (rate_le ha 2) (field2_le hz (unit_le z t a u))
    have y := smul_le (rate_le hb 2) (field2_le hz (unit_le z t b v))
    exact (norm_sub_le _ _).trans (by linarith)

private theorem rate_sub (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |a ^ 2 - b ^ 2| ≤ 2 * |a - b| ∧ |a ^ 3 - b ^ 3| ≤ 3 * |a - b| := by
  have h2 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  have h3 : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hab : 0 ≤ a * b := mul_nonneg ha.1 hb.1
  have hab1 : a * b ≤ 1 :=
    (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha.1 ha.2
  have hb2 : b ^ 2 ≤ 1 := pow_le_one₀ hb.1 hb.2
  constructor
  · rw [h2, abs_mul, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by linarith [ha.1, hb.1])]
    linarith [ha.2, hb.2]
  · rw [h3, abs_mul, mul_comm (3 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    linarith

private theorem rate_dep (s s' : ℝ) (w : Sph n) :
    ‖projectedFlow 1 s z w - projectedFlow 1 s' z w‖ ≤ 2 * |s - s'| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * |(1 : ℝ)|)
    (f := fun t => projectedFlow 1 t z w) (s := Set.univ)
    (fun x _ => (projectedFlow_deriv 1 x z w).hasDerivWithinAt)
    (fun x _ => CompactTerminalSelectors.flow_vel_le 1 z w x) convex_univ
    (mem_univ s') (mem_univ s)
  simpa [Real.norm_eq_abs] using h

private theorem as_time (c : ℝ) (w : Sph n) :
    projectedFlow c t z w = projectedFlow 1 (c * t) z w := by
  simp only [projectedFlow, one_mul]

private theorem spin_dist (ha : a ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) (1 / 8)) :
    ‖projectedFlow a t z u - projectedFlow b t z v‖ ≤
      2 * (‖(u : Amb n) - v‖ + |a - b|) := by
  have hat : |a * t| ≤ 1 / 8 := by
    rw [abs_of_nonneg (mul_nonneg ha.1 ht.1)]
    exact (mul_le_of_le_one_left ht.1 ha.2).trans ht.2
  have h1 := CompactTerminalSelectors.flow_lip a t hat z u v
  have h2 := rate_dep z (a * t) (b * t) v
  rw [← as_time, ← as_time, ← sub_mul, abs_mul, abs_of_nonneg ht.1] at h2
  have h3 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg (a - b))
  have h4 := norm_sub_le_norm_sub_add_norm_sub (projectedFlow a t z u)
    (projectedFlow a t z v) (projectedFlow b t z v)
  linarith [abs_nonneg (a - b)]

/-- All derivatives through order three are small with the chord and the slope of the cutoff. -/
theorem bondDiff_rel (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) (1 / 8)) :
    let m := ‖(u : Amb n) - v‖ + |a - b|
    ‖bondDiff a z u b v t‖ ≤ 128 * m ∧ ‖bondDiff1 a z u b v t‖ ≤ 128 * m ∧
      ‖bondDiff2 a z u b v t‖ ≤ 128 * m ∧ ‖bondDiff3 a z u b v t‖ ≤ 128 * m := by
  intro m
  have hz : ‖(z : Amb n)‖ = 1 := norm_eq_of_mem_sphere z
  have hm : 0 ≤ m := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hab : |a - b| ≤ m := le_add_of_nonneg_left (norm_nonneg _)
  have hUV := spin_dist a z u t b v ha ht
  change _ ≤ 2 * m at hUV
  have hU := unit_le z t a u
  have hV := unit_le z t b v
  obtain ⟨h2, h3⟩ := rate_sub a b ha hb
  refine ⟨hUV.trans (by linarith), ?_, ?_, ?_⟩
  · rw [bondDiff1, ← neg_sub, norm_neg]
    have h := smul_sub_le (rate_le hb 1) ((field1_lip hz hV hU).trans
      (mul_le_mul_of_nonneg_left (norm_sub_rev _ _).le zero_le_two))
      (show |b ^ 1 - a ^ 1| ≤ m by rwa [pow_one, pow_one, abs_sub_comm]) (field1_le hz hU)
    rw [pow_one, pow_one] at h
    exact h.trans (by linarith)
  · rw [bondDiff2, ← neg_sub, norm_neg]
    have h := smul_sub_le (rate_le hb 2) ((field2_lip hz hV hU).trans
      (mul_le_mul_of_nonneg_left (norm_sub_rev _ _).le (by norm_num : (0 : ℝ) ≤ 8)))
      (show |b ^ 2 - a ^ 2| ≤ 2 * m by rw [abs_sub_comm]; linarith) (field2_le hz hU)
    exact h.trans (by linarith)
  · rw [bondDiff3, ← neg_sub, norm_neg]
    have h := smul_sub_le (rate_le hb 3) ((field3_lip hz hV hU).trans
      (mul_le_mul_of_nonneg_left (norm_sub_rev _ _).le (by norm_num : (0 : ℝ) ≤ 40)))
      (show |b ^ 3 - a ^ 3| ≤ 3 * m by rw [abs_sub_comm]; linarith) (field3_le hz hU)
    exact h.trans (by linarith)

end SigmaModel.CompactRegularFlowTests
