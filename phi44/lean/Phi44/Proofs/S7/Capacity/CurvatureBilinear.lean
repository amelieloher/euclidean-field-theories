module

public import Phi44.Proofs.S7.Capacity.Conjugation
public import Phi44.Proofs.S7.Capacity.EnergyData
import Phi44.Proofs.S7.Capacity.Matrix
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear bound for the fine curvature

The uncompensated weighted Laplacian is controlled by the weighted
square sum. The remaining conjugation error has an inverse block
side, so the coefficient can be chosen before the envelope size.
-/

open Filter Matrix Finset

namespace Phi44.Proofs

/-- Comparison of the two rate-parameterized weighted square sums. -/
public theorem capacity_R_antitone {N : ℕ} [NeZero N] {r s : ℝ} (hrs : r ≤ s)
    (w u : TorusField N) (hw : ∀ x, 0 ≤ w x) :
    capacityR s w u ≤ capacityR r w u := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hrs) (coercive_dist_nonneg x y))) (hw x)) (sq_nonneg _)

/-- The weighted mass is one of the terms in the weighted square sum. -/
public theorem capacity_mass_le_R {N : ℕ} [NeZero N] (r : ℝ) (w u : TorusField N)
    (hw : ∀ x, 0 ≤ w x) : ∑ x, w x * u x ^ 2 ≤ capacityR r w u := by
  refine sum_le_sum fun x _ => ?_
  have hh := single_le_sum (f := fun y => w x * Real.exp (-r * torusDist x y) * u y ^ 2)
    (fun y _ => mul_nonneg (mul_nonneg (hw x) (Real.exp_pos _).le) (sq_nonneg _)) (mem_univ x)
  simpa only [coercive_dist_self, mul_zero, Real.exp_zero, mul_one] using hh

/-- The nonlocal weighted differences are controlled by the weighted square sum. -/
public theorem capacity_P_le_R {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (w u : TorusField N),
      (∀ x, 0 ≤ w x) → capacityP r w u ≤ B * capacityR (r / 4) w u := by
  obtain ⟨K, hK, hmass⟩ := capacity_exp_mass hr
  refine ⟨2 * K + 2, by positivity, ?_⟩
  intro N _ w u hw
  have hh : capacityP r w u ≤ (2 * K) * (∑ x, w x * u x ^ 2) + 2 * capacityR r w u := by
    calc
      _ ≤ ∑ x, ∑ y, (2 * (w x * u x ^ 2) * Real.exp (-r * torusDist x y) +
          2 * (w x * Real.exp (-r * torusDist x y) * u y ^ 2)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        change w x * Real.exp (-r * torusDist x y) * (u x - u y) ^ 2 ≤ _
        have h := mul_le_mul_of_nonneg_left (show (u x - u y) ^ 2 ≤ 2 * u x ^ 2 + 2 * u y ^ 2 by
          nlinarith only [sq_nonneg (u x + u y)]) (mul_nonneg (hw x) (Real.exp_pos (-r * torusDist x y)).le)
        exact h.trans_eq (by ring)
      _ ≤ _ := by
        simp only [sum_add_distrib, ← mul_sum, capacityR]
        refine add_le_add ?_ le_rfl
        rw [mul_sum]
        exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (hmass N x)
          (mul_nonneg (by norm_num) (mul_nonneg (hw x) (sq_nonneg _)))).trans_eq (by ring)
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left (capacity_mass_le_R (r / 4) w u hw) (by positivity))
    (mul_le_mul_of_nonneg_left (capacity_R_antitone (show r / 4 ≤ r by linarith only [hr]) w u hw)
      (by norm_num))).trans_eq (by ring))

/-- The compensated form and the weighted square sums control the
conjugated curvature once the envelope error has been absorbed. -/
public theorem capacity_curvature_bilinear {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) :
    ∃ B > (0 : ℝ), ∀ Λ ≥ (0 : ℝ), ∀ᶠ (b : ℕ) in atTop,
      ∀ (N : ℕ) [NeZero b] [NeZero N] (η γ : ℝ),
      0 ≤ η → η ≤ 1 → η / (b : ℝ) ≤ r / 4 → 0 ≤ γ →
      ∀ (w ψ u v : TorusField N) (D : Matrix (TorusSite N) (TorusSite N) ℝ),
      IsWeight w → D.IsSymm →
      (∀ x y, |ψ x - ψ y| ≤ (η / (b : ℝ)) * torusDist x y) →
      CurvatureBounds γ δ Λ r D w →
      let P := D - δ • weightedLaplacian r w
      |capacityConjugated ψ D u v| ≤
        Real.sqrt (u ⬝ᵥ (P *ᵥ u)) * Real.sqrt (v ⬝ᵥ (P *ᵥ v)) +
          B * (Real.sqrt (capacityR (r / 4) w u) * Real.sqrt (capacityR (r / 4) w v)) := by
  obtain ⟨L, hL, hP⟩ := capacity_P_le_R hr
  obtain ⟨K, hK, hconj⟩ := capacity_conjugation_error hr
  refine ⟨δ * L + 1, by positivity, ?_⟩
  intro Λ hΛ
  filter_upwards [capacity_eventually_le_scaled (s := 1) (A := K * Λ) one_pos (by decide : 1 ≠ 0)] with b hb
  intro N _ _ η γ hη hη₁ hηr hγ w ψ u v D hw hD hψ hCurv P
  let Q := -weightedLaplacian r w
  have hz : ∀ x, 0 ≤ w x := fun x => (hw x).1
  have hQ : FormLE 0 Q := by
    intro f
    rw [zero_mulVec, dotProduct_zero]
    simp only [Q, neg_mulVec, dotProduct_neg]
    rw [← capacity_P_eq]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hz x) (Real.exp_pos _).le) (sq_nonneg _)
  have hP' : FormLE 0 P := by
    intro f
    rw [zero_mulVec, dotProduct_zero]
    exact (mul_nonneg hγ (sum_nonneg fun x _ => mul_nonneg (hz x) (sq_nonneg _))).trans
      (capacity_compensated_form_lower hCurv f)
  have hC (f : TorusField N) : f ⬝ᵥ (Q *ᵥ f) ≤ L * capacityR (r / 4) w f := by
    simp only [Q, neg_mulVec, dotProduct_neg, ← capacity_P_eq]
    exact hP N w f hz
  have hQs : Q.IsSymm := (capacity_weighted_symm r w).neg
  have hPs : P.IsSymm := hD.sub ((capacity_weighted_symm r w).smul _)
  let H := Real.sqrt (capacityR (r / 4) w u) * Real.sqrt (capacityR (r / 4) w v)
  have hH : 0 ≤ H := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hLap : |u ⬝ᵥ (Q *ᵥ v)| ≤ L * H := by
    refine (capacity_form_cauchy hQs hQ u v).trans ((mul_le_mul
      (Real.sqrt_le_sqrt (hC u)) (Real.sqrt_le_sqrt (hC v)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [Real.sqrt_mul hL.le, Real.sqrt_mul hL.le, mul_mul_mul_comm, ← pow_two, Real.sq_sqrt hL.le]
  have hNo : |u ⬝ᵥ (D *ᵥ v)| ≤ Real.sqrt (u ⬝ᵥ (P *ᵥ u)) * Real.sqrt (v ⬝ᵥ (P *ᵥ v)) + δ * L * H := by
    have hh : u ⬝ᵥ (D *ᵥ v) = u ⬝ᵥ (P *ᵥ v) - δ * (u ⬝ᵥ (Q *ᵥ v)) := by
      simp only [P, Q, sub_mulVec, neg_mulVec, dotProduct_neg, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [hh]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hδ]
    exact (add_le_add (capacity_form_cauchy hPs hP' u v) (mul_le_mul_of_nonneg_left hLap hδ)).trans_eq (by ring)
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hsmall : K * Λ * η / (b : ℝ) ≤ 1 := by
    apply (div_le_one hb₀).mpr
    exact (mul_le_of_le_one_right (by positivity) hη₁).trans (by simpa only [pow_one, one_mul] using hb)
  have hDiff := (hconj N b η Λ hη hΛ hηr w ψ u v D hz hψ hCurv.2).trans (mul_le_of_le_one_left hH hsmall)
  have he : capacityConjugated ψ D u v =
      (capacityConjugated ψ D u v - u ⬝ᵥ (D *ᵥ v)) + u ⬝ᵥ (D *ᵥ v) := by ring
  calc
    _ ≤ _ := le_of_eq (congrArg (fun x : ℝ => |x|) he)
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := (add_le_add hDiff hNo).trans_eq (by dsimp only [H]; ring)

end Phi44.Proofs
