module

public import SigmaModel.Proofs.Moves.FlowTests.Bond
public import SigmaModel.Proofs.Moves.FlowTests.NormPow

/-!
# The chord power of a bond along the flow (CompactRegularFlowTests)

P2:L1625. Derivatives of the chord power of one bond, their variation and the change of the power,
all of the size of the chord plus the slope of the cutoff to the power `5/2`.
-/

public section

open SigmaModel.Compact SigmaModel.PairTrace Set
open scoped InnerProductSpace

namespace SigmaModel.CompactRegularFlowTests

variable {n : ℕ} (a b : ℝ) (z u v : Sph n)

/-- The first derivative of the chord power of a bond. -/
@[expose] noncomputable def bondP1 (t : ℝ) : ℝ :=
  normPow1 (bondDiff a z u b v t) (bondDiff1 a z u b v t)

/-- The second derivative of the chord power of a bond. -/
@[expose] noncomputable def bondP2 (t : ℝ) : ℝ :=
  normPow2 (bondDiff a z u b v t) (bondDiff1 a z u b v t) (bondDiff2 a z u b v t)

/-- The chord power of a bond. -/
@[expose] noncomputable def bondP (t : ℝ) : ℝ := ‖bondDiff a z u b v t‖ ^ (5 / 2 : ℝ)

theorem bondP_deriv (t : ℝ) : HasDerivAt (bondP a b z u v) (bondP1 a b z u v t) t :=
  normPow_deriv (bondDiff_deriv a z u t b v)

theorem bondP1_deriv (t : ℝ) : HasDerivAt (bondP1 a b z u v) (bondP2 a b z u v t) t :=
  normPow1_deriv (bondDiff_deriv a z u t b v) (bondDiff1_deriv a z u t b v)

/-- The size of a bond: the chord and the slope of the cutoff, zero off the support. -/
@[expose] noncomputable def bondSize : ℝ :=
  if a = 0 ∧ b = 0 then 0 else ‖(u : Amb n) - v‖ + |a - b|

theorem bondSize_nonneg : 0 ≤ bondSize a b u v := by
  unfold bondSize
  split
  · exact le_rfl
  · exact add_nonneg (norm_nonneg _) (abs_nonneg _)

/-- The universal constant of the bond estimates. -/
@[expose] def bondConst : ℝ := 25 * 128 ^ 3

theorem bondConst_pos : 0 < bondConst := by
  unfold bondConst
  positivity

private theorem sub_le_of_deriv {F F' : ℝ → Amb n} (h : ∀ t, HasDerivAt F (F' t) t) {M t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 8)) (hM : ∀ s ∈ Icc (0 : ℝ) (1 / 8), ‖F' s‖ ≤ M) :
    ‖F t - F 0‖ ≤ M * t := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := M) (f := F) (f' := F')
    (s := Icc (0 : ℝ) (1 / 8)) (fun x _ => (h x).hasDerivWithinAt) hM (convex_Icc _ _)
    (left_mem_Icc.mpr (by norm_num)) ht
  rwa [sub_zero, Real.norm_of_nonneg ht.1] at hh

private theorem power_le {m : ℝ} (hm : 0 ≤ m) :
    (128 * m) ^ 2 * √(128 * m) ≤ 128 ^ 3 * m ^ (5 / 2 : ℝ) := by
  rw [rpow_five_halves hm, Real.sqrt_mul (by norm_num)]
  have h : √(128 : ℝ) ≤ 128 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  calc (128 * m) ^ 2 * (√128 * √m) = (128 ^ 2 * √128) * (m ^ 2 * √m) := by ring
    _ ≤ (128 ^ 2 * 128) * (m ^ 2 * √m) := by gcongr
    _ = _ := by ring

/-- Bounds of the chord power of a bond, P2:L1625. -/
theorem bond_estimates (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 8)) :
    let K := bondConst * bondSize a b u v ^ (5 / 2 : ℝ)
    |bondP1 a b z u v t| ≤ K ∧ |bondP2 a b z u v t| ≤ K ∧
      |bondP2 a b z u v t - bondP2 a b z u v 0| ≤ K * √t ∧
      |bondP a b z u v t - bondP a b z u v 0| ≤ K * t := by
  intro K
  have hK : 0 ≤ K := mul_nonneg bondConst_pos.le
    (Real.rpow_nonneg (bondSize_nonneg a b u v) _)
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have h1 (s : ℝ) : bondDiff1 0 z u 0 v s = 0 := by simp [bondDiff1]
    have h2 (s : ℝ) : bondDiff2 0 z u 0 v s = 0 := by simp [bondDiff2]
    have hP1 (s : ℝ) : bondP1 0 0 z u v s = 0 := by simp [bondP1, normPow1, h1]
    have hP2 (s : ℝ) : bondP2 0 0 z u v s = 0 := by simp [bondP2, normPow2, h1, h2]
    have hd (s : ℝ) : bondDiff 0 z u 0 v s = bondDiff 0 z u 0 v 0 := by
      simp only [bondDiff, projectedFlow, zero_mul]
    have hP : bondP 0 0 z u v t = bondP 0 0 z u v 0 := by rw [bondP, bondP, hd t]
    simp only [hP1, hP2, hP, sub_self, abs_zero]
    exact ⟨hK, hK, mul_nonneg hK (Real.sqrt_nonneg _), mul_nonneg hK ht.1⟩
  set m := bondSize a b u v with hm
  have hme : m = ‖(u : Amb n) - v‖ + |a - b| := by rw [hm, bondSize, ite_eq_right h0]
  have hm0 : 0 ≤ m := bondSize_nonneg a b u v
  have hR (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 8)) :
      ‖bondDiff a z u b v s‖ ≤ 128 * m ∧ ‖bondDiff1 a z u b v s‖ ≤ 128 * m ∧
        ‖bondDiff2 a z u b v s‖ ≤ 128 * m ∧ ‖bondDiff3 a z u b v s‖ ≤ 128 * m := by
    rw [hme]
    exact bondDiff_rel a z u s b v ha hb hs
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 8) := by constructor <;> norm_num
  have hp := power_le hm0
  have hM0 : 0 ≤ (128 * m) ^ 2 * √(128 * m) := by positivity
  have hbig : 25 * ((128 * m) ^ 2 * √(128 * m)) ≤ K := by
    change _ ≤ 25 * 128 ^ 3 * m ^ (5 / 2 : ℝ)
    linarith
  have hsq (x : ℝ) (hx : 0 ≤ x) (hxm : x ≤ 128 * m) : √x ≤ √(128 * m) := Real.sqrt_le_sqrt hxm
  have hP1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 8)) : |bondP1 a b z u v s| ≤ K := by
    obtain ⟨d0, d1, d2, -⟩ := hR s hs
    refine (abs_normPow1_le _ _).trans ?_
    have h : √‖bondDiff a z u b v s‖ *
        (‖bondDiff a z u b v s‖ * ‖bondDiff1 a z u b v s‖) ≤
        √(128 * m) * ((128 * m) * (128 * m)) := by
      exact mul_le_mul (hsq _ (norm_nonneg _) d0) (mul_le_mul d0 d1 (norm_nonneg _)
        (by positivity)) (by positivity) (Real.sqrt_nonneg _)
    have e : √(128 * m) * ((128 * m) * (128 * m)) = (128 * m) ^ 2 * √(128 * m) := by ring
    linarith
  refine ⟨hP1 t ht, ?_, ?_, ?_⟩
  · obtain ⟨d0, d1, d2, -⟩ := hR t ht
    refine (abs_normPow2_le _ _ _).trans ?_
    have h : √‖bondDiff a z u b v t‖ * (3 / 2 * ‖bondDiff1 a z u b v t‖ ^ 2 +
          ‖bondDiff a z u b v t‖ * ‖bondDiff2 a z u b v t‖) ≤
        √(128 * m) * (3 / 2 * (128 * m) ^ 2 + (128 * m) * (128 * m)) := by
      refine mul_le_mul (hsq _ (norm_nonneg _) d0) (add_le_add ?_ ?_) (by positivity)
        (Real.sqrt_nonneg _)
      · gcongr
      · exact mul_le_mul d0 d2 (norm_nonneg _) (by positivity)
    have e : √(128 * m) * (3 / 2 * (128 * m) ^ 2 + (128 * m) * (128 * m)) =
        5 / 2 * ((128 * m) ^ 2 * √(128 * m)) := by ring
    linarith
  · obtain ⟨d0, d1, d2, -⟩ := hR t ht
    obtain ⟨e0, e1, -, -⟩ := hR 0 hzero
    have l0 := sub_le_of_deriv (bondDiff_deriv a z u · b v) (M := 128 * m) ht
      (fun s hs => (hR s hs).2.1)
    have l1 := sub_le_of_deriv (bondDiff1_deriv a z u · b v) (M := 128 * m) ht
      (fun s hs => (hR s hs).2.2.1)
    have l2 := sub_le_of_deriv (bondDiff2_deriv a z u · b v) (M := 128 * m) ht
      (fun s hs => (hR s hs).2.2.2)
    have h := normPow2_holder (M := 128 * m) ht.1 (ht.2.trans (by norm_num)) d0 d1 d2 e0 e1
      l0 l1 l2
    exact h.trans (mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg _))
  · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := K) (f := bondP a b z u v)
      (f' := bondP1 a b z u v) (s := Icc (0 : ℝ) (1 / 8))
      (fun x _ => (bondP_deriv a b z u v x).hasDerivWithinAt)
      (fun x hx => hP1 x hx) (convex_Icc _ _) hzero ht
    rwa [sub_zero, Real.norm_of_nonneg ht.1, Real.norm_eq_abs] at h

end SigmaModel.CompactRegularFlowTests
