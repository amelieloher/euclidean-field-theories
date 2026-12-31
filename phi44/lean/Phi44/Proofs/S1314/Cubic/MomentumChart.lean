module

public import Phi44.Proofs.S1314.Cubic.CenteredGrid
public import Phi44.Proofs.S1314.Cubic.PrecisionExpansion
public import Phi44.Proofs.S1314.Cubic.ContinuumScaling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Signed momentum chart for the torus

The signed grid representatives agree with the unwrapped continuum
momenta near the origin. On that chart the alias expansion applies
to the actual inverse covariance symbol.
-/

open Matrix Real Finset Complex
open scoped Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

@[expose] public noncomputable def cubicCenteredPair (p q : TorusSite N) : CubicMomentumSpace :=
  (WithLp.toLp 2 (cubicCenteredMomentum p), WithLp.toLp 2 (cubicCenteredMomentum q))

omit [NeZero N] in
private theorem centered_axis_bound (p : TorusSite N) (i : Fin 4) :
    |cubicCenteredMomentum p i| ≤ 2 * Real.pi * (cubicGridRadius p : ℝ) / N := by
  have hh : |((p i).valMinAbs : ℝ)| ≤ cubicGridRadius p := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Finset.le_sup (f := fun i : Fin 4 => (p i).valMinAbs.natAbs) (mem_univ i)
  unfold cubicCenteredMomentum
  rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (Nat.cast_nonneg _)

omit [NeZero N] in
/-- The Euclidean length is between the largest coordinate and twice
that coordinate, with the grid spacing displayed. -/
public theorem cubic_centered_norm_bounds (p : TorusSite N) :
    2 * Real.pi * (cubicGridRadius p : ℝ) / N ≤ ‖(WithLp.toLp 2 (cubicCenteredMomentum p) : EuclideanSpace ℝ (Fin 4))‖ ∧
    ‖(WithLp.toLp 2 (cubicCenteredMomentum p) : EuclideanSpace ℝ (Fin 4))‖ ≤
      4 * Real.pi * (cubicGridRadius p : ℝ) / N := by
  let f : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (cubicCenteredMomentum p)
  let d := 2 * Real.pi * (cubicGridRadius p : ℝ) / N
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hsq : ‖f‖ ^ 2 = ∑ i, (cubicCenteredMomentum p i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    change ‖cubicCenteredMomentum p i‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
      (Finset.univ_nonempty (α := Fin 4)) (fun k => (p k).valMinAbs.natAbs)
    have hrad : cubicGridRadius p = (p i).valMinAbs.natAbs := hi
    have hh : |cubicCenteredMomentum p i| = d := by
      unfold d cubicCenteredMomentum
      rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hrad]
    change d ≤ ‖f‖
    have hs : d ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← hh, sq_abs, hsq]
      exact single_le_sum (fun j _ => sq_nonneg (cubicCenteredMomentum p j)) (mem_univ i)
    exact le_of_sq_le_sq hs (norm_nonneg _)
  · have hh : ‖f‖ ^ 2 ≤ (2 * d) ^ 2 := by
      rw [hsq]
      calc
        _ ≤ ∑ _ : Fin 4, d ^ 2 := sum_le_sum fun i _ => by
          have h := pow_le_pow_left₀ (abs_nonneg _) (centered_axis_bound p i) 2
          rwa [sq_abs] at h
        _ = _ := by simp; ring
    exact (le_of_sq_le_sq hh (mul_nonneg (by norm_num) hd)).trans_eq (by dsimp [d]; ring)

/-- There is no wrap in the third momentum if both first legs have
Euclidean length at most one. -/
public theorem cubic_centered_neg_add (p q : TorusSite N)
    (hp : ‖(cubicCenteredPair p q).1‖ ≤ 1) (hq : ‖(cubicCenteredPair p q).2‖ ≤ 1) :
    (WithLp.toLp 2 (cubicCenteredMomentum (-p - q)) : EuclideanSpace ℝ (Fin 4)) =
      -((cubicCenteredPair p q).1 + (cubicCenteredPair p q).2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  ext i
  have hP : |cubicCenteredMomentum p i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (cubicCenteredPair p q).1 i).trans hp
  have hQ : |cubicCenteredMomentum q i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (cubicCenteredPair p q).2 i).trans hq
  let z : ℤ := -((p i).valMinAbs + (q i).valMinAbs)
  have hz : ((-p - q) i).valMinAbs = z := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨by simp [z, sub_eq_add_neg, ZMod.coe_valMinAbs, add_comm], ?_⟩
    have hz' : |(z : ℝ)| < (N : ℝ) / 2 := by
      have hh : 2 * Real.pi * |(z : ℝ)| / (N : ℝ) ≤ 2 := by
        have h : 2 * Real.pi * (z : ℝ) / (N : ℝ) =
            -(cubicCenteredMomentum p i + cubicCenteredMomentum q i) := by
          dsimp [z, cubicCenteredMomentum]
          push_cast
          ring
        rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← abs_mul,
          ← abs_of_pos hN, ← abs_div, h, abs_neg]
        exact (abs_add_le ..).trans (by linarith only [hP, hQ])
      have h := (div_le_iff₀ hN).mp hh
      nlinarith only [h, Real.pi_gt_three, hN, abs_nonneg (z : ℝ),
        mul_nonneg (sub_nonneg.mpr (show (2 : ℝ) ≤ Real.pi by linarith only [Real.pi_gt_three]))
          (abs_nonneg (z : ℝ))]
    have hlo : -(N : ℝ) < 2 * (z : ℝ) := by linarith only [(abs_lt.mp hz').1]
    have hhi : 2 * (z : ℝ) ≤ (N : ℝ) := by linarith only [(abs_lt.mp hz').2]
    exact ⟨by exact_mod_cast (show -(N : ℝ) < (z : ℝ) * 2 by linarith only [hlo]),
      by exact_mod_cast (show (z : ℝ) * 2 ≤ (N : ℝ) by linarith only [hhi])⟩
  change cubicCenteredMomentum (-p - q) i = -(cubicCenteredMomentum p i + cubicCenteredMomentum q i)
  unfold cubicCenteredMomentum
  rw [hz]
  dsimp [z]
  push_cast
  ring

private theorem centered_shift (p : TorusSite N) :
    ∃ k : Site, ∀ i, cubicCenteredMomentum p i = torusMomentum p i + (k i : ℝ) * (2 * Real.pi) := by
  let k (i : Fin 4) : ℤ := if 0 ≤ (p i).valMinAbs then 0 else -1
  refine ⟨k, fun i => ?_⟩
  have h := ZMod.val_eq_ite_valMinAbs (p i)
  by_cases hp : 0 ≤ (p i).valMinAbs
  · have he : ((p i).val : ℝ) = ((p i).valMinAbs : ℝ) := by
      exact_mod_cast (show ((p i).val : ℤ) = (p i).valMinAbs by simpa [← ZMod.valMinAbs_nonneg_iff, hp] using h)
    simp only [cubicCenteredMomentum, torusMomentum, he, k, ite_eq_left hp, Int.cast_zero, zero_mul, add_zero]
  · have he : ((p i).val : ℝ) = ((p i).valMinAbs : ℝ) + N := by
      exact_mod_cast (show ((p i).val : ℤ) = (p i).valMinAbs + N by simpa [← ZMod.valMinAbs_nonneg_iff, hp] using h)
    simp only [cubicCenteredMomentum, torusMomentum, he, k, ite_eq_right hp, Int.cast_neg, Int.cast_one]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
    ring

/-- On low grid momenta the actual reference precision admits the
centered chart estimate with the same uniform constant. -/
public theorem cubic_reference_precision_expansion :
    ∃ B > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], ∀ m : ℕ, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ p : TorusSite N, (∀ j, |cubicCenteredMomentum p j| ≤ 1) →
      let W := ∑ j, (cubicCenteredMomentum p j) ^ 2
      |(cubicReferenceSymbol (b := b) m ν t p)⁻¹ - ν * W| ≤ B * (W ^ 2 + t) := by
  obtain ⟨B, hB, h⟩ := cubic_periodic_precision_expansion
  refine ⟨B, hB, ?_⟩
  intro b _ hb ho N _ m ν hν t ht p hp W
  let s := b ^ m
  have : NeZero s := ⟨pow_ne_zero _ (NeZero.ne b)⟩
  have hν₀ : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  obtain ⟨k, hk⟩ := centered_shift p
  have he (j : Fin 4) : (cubicCenteredMomentum p j : ℂ) =
      (torusMomentum p j : ℂ) + (k j : ℂ) * (2 * Real.pi) := by
    rw [hk]
    push_cast
    rfl
  have hh := h s ho.pow _ (tau_mem_Icc hb m) ν hν t ⟨ht.1.le, ht.2⟩ (cubicCenteredMomentum p) hp
  dsimp only at hh
  simp_rw [he] at hh
  rw [periodicRefPrecision_translate, periodicRefPrecision_ofReal ho.pow _ ν t hν₀ ht.1] at hh
  change ‖(((cubicReferenceSymbol (b := b) m ν t p)⁻¹ : ℝ) : ℂ) -
    ((ν * W : ℝ) : ℂ)‖ ≤ _ at hh
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

end Phi44.Proofs
