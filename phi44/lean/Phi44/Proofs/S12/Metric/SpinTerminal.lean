module

public import Phi44.Proofs.S12.Metric.Markov
import Phi44.Proofs.S12.Metric.FinalForm

/-!
# Reduction from the spins to the first real level

Paper line 3928 uses the one-site link bound together with the
equivalence of the initial length factors and the comparison of the
couplings. The zero-length transfer at level zero is the identity.
-/

open Matrix Real Finset
open scoped ENNReal Matrix

namespace Phi44.Proofs

/-- Absorb the one-site link bound when the bare mass is bounded below
by a fixed multiple of the bare coupling. -/
public theorem metric_spin_amplitude {g mass L : ℝ} (hg : 0 ≤ g) (hL : 0 ≤ L)
    (hm : -(L * g) ≤ mass) (hsmall : L * g ≤ 32) :
    0 < 64 + mass ∧ 0 ≤ 64 / (64 + mass) ∧ 64 / (64 + mass) ≤ 1 + (L / 32) * g := by
  have hh : 32 ≤ 64 + mass := by linarith only [hm, hsmall]
  have hp : 0 < 64 + mass := (by norm_num : (0 : ℝ) < 32).trans_le hh
  refine ⟨hp, div_nonneg (by norm_num) hp.le, ?_⟩
  apply (div_le_iff₀ hp).mpr
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ L / 32 * g by positivity)
  nlinarith only [hm, h₁]

/-- At the identical scale with no links, the normalized conditional
square is the squared Euclidean norm. -/
public theorem metric_transferSq_identity (C : ObservationChain) (J : C.LinkFamily)
    (e : ℕ) (he : e + 0 ≤ C.M + 1) (v φ : TorusField (C.extSide (e + 0))) :
    C.transferSq J e 0 he v φ = ENNReal.ofReal (∑ x, v x ^ 2) := by
  unfold ObservationChain.transferSq
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact sum_congr rfl fun x _ => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The extension from an estimate for the scale starting at level zero,
after the curvature has been increased to use the bare coupling. -/
public theorem metric_spin_transfer_bound (C : ObservationChain) (J : C.LinkFamily)
    (hJ : C.IsLinkFamily J) (hg : 0 < C.g) (hg' : C.g ≤ 1)
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hReg : SpinPotential.Regular.Stmt)
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hm : -(L * C.g) ≤ C.mass) (hsmall : L * C.g ≤ 32)
    (d k : ℕ) (hk : k ≤ C.M + 1) (hidx : d + 1 = k) (hidx' : 1 + d = k)
    (v φ : TorusField (C.extSide k)) (q : ℝ)
    (hq : C.g * ∑ x, v x ^ 2 ≤ q)
    (hzero : ENNReal.ofReal ((C.extEll 1 / C.extEll k) ^ 2) *
      C.transferSq J 1 d (by omega) (castField (congrArg C.extSide hidx'.symm) v)
        (castField (congrArg C.extSide hidx'.symm) φ) ≤
          ENNReal.ofReal ((∑ x, v x ^ 2) + A * √(∑ x, v x ^ 2) * √q)) :
    let B := L / 32
    let C' := 2 * B + B ^ 2 + (1 + B) ^ 2 * A
    ENNReal.ofReal ((C.extEll 0 / C.extEll k) ^ 2) *
      C.transferSq J 0 (d + 1) (by omega)
        (castField (congrArg C.extSide (show 0 + (d + 1) = k by omega).symm) v)
        (castField (congrArg C.extSide (show 0 + (d + 1) = k by omega).symm) φ) ≤
          ENNReal.ofReal ((∑ x, v x ^ 2) + C' * √(∑ x, v x ^ 2) * √q) := by
  intro B C'
  obtain ⟨hp, hnon, hamp⟩ := metric_spin_amplitude hg.le hL hm hsmall
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnorm : C.extEll 0 = C.extEll 1 := by simp only [ObservationChain.extEll, pow_zero]
  let n := ∑ x, v x ^ 2
  have hn : 0 ≤ n := sum_nonneg fun _ _ => sq_nonneg _
  let f := ENNReal.ofReal ((C.extEll 1 / C.extEll k) ^ 2)
  let a := 64 / (64 + C.mass)
  have he : a ^ 2 ≤ (1 + B * C.g) ^ 2 := pow_le_pow_left₀ hnon hamp 2
  rw [hnorm]
  refine (mul_le_mul_right (transferSq_spin_bound C J hJ hg hp hSite hReg d k hk hidx hidx' v φ) f).trans ?_
  rw [mul_left_comm f]
  change ENNReal.ofReal (a ^ 2) * (f * _) ≤ _
  refine (mul_le_mul_right hzero _).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hP : 0 ≤ n + A * √n * √q := by positivity
  exact metric_finish_spin_level hn hg.le hg' hq hA hB le_rfl (mul_le_mul_of_nonneg_right he hP)

end Phi44.Proofs
