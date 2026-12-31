module

public import Phi44.Proofs.S1314.Cubic.MomentumBands
public import Phi44.Proofs.S7.Ref.RealSymbol
public import Phi44.Defs.S9.TunedFlow
import Phi44.Proofs.Foundations.Fnd.Fourier.Discrete
import Phi44.Proofs.Foundations.Fnd.Fourier.Block
import Phi44.Proofs.S7.Ref.BlockGeometry
import Phi44.Proofs.S7.RefPlaneWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quadratic lower bound for the reference dispersion on the torus

The positive finite-volume mass regulates the zero mode on the same
scale as the first nonzero momentum. This is the lower bound used in
lines 4855–4859.
-/

open Finset Filter Set

namespace Phi44.Proofs

private theorem cubic_dispersion_axis {N : ℕ} [NeZero N] (x : ZMod N) :
    16 * (cdist x 0 : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ 2 * (1 - Real.cos (2 * Real.pi * x.val / N)) := by
  let z : ℤ := x.valMinAbs
  let a : ℝ := 2 * Real.pi * (z : ℝ) / N
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hlo : -(N : ℝ) ≤ (z : ℝ) * 2 := by exact_mod_cast x.valMinAbs_mem_Ioc.1.le
  have hhi : (z : ℝ) * 2 ≤ N := by exact_mod_cast x.valMinAbs_mem_Ioc.2
  have ha : |a| ≤ Real.pi := by
    refine abs_le.mpr ⟨(le_div_iff₀ hn).2 ?_, (div_le_iff₀ hn).2 ?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_left hlo Real.pi_pos.le]
    · nlinarith only [mul_le_mul_of_nonneg_left hhi Real.pi_pos.le]
  have hcos : Real.cos (2 * Real.pi * x.val / N) = Real.cos a := by
    have hh := ZMod.val_eq_ite_valMinAbs x
    split_ifs at hh
    · have h : (x.val : ℝ) = (z : ℝ) := by
        exact_mod_cast (show (x.val : ℤ) = z by simpa only [Nat.cast_zero, add_zero] using hh)
      rw [h]
    · have h : (x.val : ℝ) = (z : ℝ) + N := by exact_mod_cast hh
      rw [h, show 2 * Real.pi * ((z : ℝ) + N) / N = a + 2 * Real.pi by
        dsimp only [a]; field_simp, Real.cos_add_two_pi]
  have hd : (cdist x 0 : ℝ) = |(z : ℝ)| := by
    rw [cdist_eq_valMinAbs, sub_zero, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  rw [hcos, hd, sq_abs]
  calc
    _ = 2 * (2 / Real.pi ^ 2 * a ^ 2) := by dsimp only [a]; field_simp [Real.pi_ne_zero]; ring
    _ ≤ _ := by linarith only [Real.cos_le_one_sub_mul_cos_sq ha]

private theorem cubic_dispersion_lower {N : ℕ} [NeZero N] (p : TorusSite N) :
    16 * (cubicGridRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ omegaSymbol (torusMomentum p) := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
    (Finset.univ_nonempty (α := Fin 4)) (fun k : Fin 4 => (p k).valMinAbs.natAbs)
  have hrad : cubicGridRadius p = cdist (p i) 0 := by
    rw [cubicGridRadius, cdist_eq_valMinAbs, sub_zero, hi]
  rw [hrad]
  exact (cubic_dispersion_axis (p i)).trans
    (single_le_sum (f := fun k => 2 * (1 - Real.cos (torusMomentum p k)))
      (fun _ _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))) (mem_univ i))

@[expose] public noncomputable def cubicReferenceSymbol {b : ℕ} (m : ℕ) {N : ℕ} [NeZero N]
    (ν t : ℝ) (p : TorusSite N) : ℝ :=
  tau b m + ∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) (torusMomentum p) k ^ 2 /
    aliasA (b ^ m) ν t (torusMomentum p) k

/-- On the regularized torus, the inverse reference covariance bounds
the squared positive grid radius uniformly in the level. -/
public theorem cubic_reference_precision_lower {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (hodd : Odd b) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Ioc (0 : ℝ) 1) (hmass : 1 ≤ t * (N : ℝ) ^ 2)
    (p : TorusSite N) :
    ((1 : ℝ) / 72) * (cubicLegRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2 ≤ (cubicReferenceSymbol (b := b) m ν t p)⁻¹ := by
  let Ω := omegaSymbol (torusMomentum p)
  let C := cubicReferenceSymbol (b := b) m ν t p
  have hπ := cubic_dispersion_lower p
  have hΩ : 0 ≤ Ω := by exact (by positivity : 0 ≤ 16 * (cubicGridRadius p : ℝ) ^ 2 / (N : ℝ) ^ 2).trans hπ
  have htΩ : 0 < Ω + t := add_pos_of_nonneg_of_pos hΩ ht.1
  have hbds : (1 / 3072 : ℝ) / (Ω + t) ≤ C ∧ C ≤ 36 / (Ω + t) :=
    refCov_symbol_bounds (gaussianReferencePlaneWave_of torusFourier blockAverageAdjointPlaneWave) torusFourier hb hodd m hν ht p
  have hC : 0 < C := (div_pos (by norm_num) htΩ).trans_le hbds.1
  have hCl : (Ω + t) / 36 ≤ C⁻¹ := by
    rw [← inv_div]
    exact inv_anti₀ hC hbds.2
  refine le_trans ?_ hCl
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have h₀ : (1 : ℝ) / (N : ℝ) ^ 2 ≤ t := (div_le_iff₀ (by positivity)).mpr hmass
  let r : ℝ := cubicGridRadius p
  have hsq : (r + 1) ^ 2 ≤ 2 * (16 * r ^ 2 + 1) := by nlinarith only [sq_nonneg (r - 1), sq_nonneg r]
  simp only [cubicLegRadius, Nat.cast_add, Nat.cast_one]
  change ((1 : ℝ) / 72) * (r + 1) ^ 2 / (N : ℝ) ^ 2 ≤ _
  calc
    _ ≤ ((1 : ℝ) / 36) * (16 * r ^ 2 + 1) / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith only [hsq]) (by positivity)
    _ = (16 * r ^ 2 / (N : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2) / 36 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add hπ h₀) (by norm_num)

end Phi44.Proofs
