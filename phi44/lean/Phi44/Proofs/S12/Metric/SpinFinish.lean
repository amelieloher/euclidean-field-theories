module

public import Phi44.Proofs.S12.Metric.SpinTerminal
public import Phi44.Proofs.S12.Metric.TerminalTransfer

/-!
# The bare-coupling bound at the spin level

In Step 1, the estimate from level zero can be read with the
bare coupling because the tuned initial coupling is at most twice
the bare coupling. When the observed field is at level zero itself,
the remaining transfer is the identity.
-/

open Matrix Real Finset
open scoped ENNReal Matrix

namespace Phi44.Proofs

/-- Enlarging the coefficient and the nonnegative Hessian shift
preserves the final curvature estimate. -/
public theorem metric_estimate_mono {A B g n h : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hg : 0 ≤ g) (hn : 0 ≤ n) :
    n + A * √n * √(h + A * g * n) ≤ n + B * √n * √(h + B * g * n) := by
  have hB := hA.trans hAB
  apply add_le_add_right
  exact mul_le_mul (mul_le_mul_of_nonneg_right hAB (sqrt_nonneg _))
    (sqrt_le_sqrt (by gcongr)) (sqrt_nonneg _) (by positivity)

/-- Use the estimate for transfers started at level zero in the
one-site spin comparison. The curvature bracket explicitly dominates
the bare coupling times the squared Euclidean norm. -/
public theorem metric_finish_spin (C : ObservationChain) (J : C.LinkFamily)
    (hJ : C.IsLinkFamily J) (hg : 0 < C.g) (hg' : C.g ≤ 1)
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hReg : SpinPotential.Regular.Stmt)
    {A L B gj : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hgj : gj ≤ 2 * C.g)
    (hm : -(L * C.g) ≤ C.mass) (hsmall : L * C.g ≤ 32)
    (hB : 2 * A ≤ B) (hB' : 2 * (L / 32) + (L / 32) ^ 2 + (1 + L / 32) ^ 2 * A ≤ B)
    (d : ℕ) (hd : d ≤ C.M) (v φ : TorusField (C.side d))
    (hq : C.g * ∑ x, v x ^ 2 ≤ v ⬝ᵥ (hessian (C.H d) φ *ᵥ v) + B * C.g * ∑ x, v x ^ 2)
    (hzero : 0 < d →
      ENNReal.ofReal ((C.extEll 1 / C.extEll (d + 1)) ^ 2) *
        C.transferSq J 1 d (by omega) (castField (congrArg C.extSide (Nat.add_comm 1 d).symm) v)
          (castField (congrArg C.extSide (Nat.add_comm 1 d).symm) φ) ≤
        ENNReal.ofReal ((∑ x, v x ^ 2) + A * √(∑ x, v x ^ 2) *
          √(v ⬝ᵥ (hessian (C.H d) φ *ᵥ v) + A * gj * ∑ x, v x ^ 2))) :
    let n := ∑ x, v x ^ 2
    let q := v ⬝ᵥ (hessian (C.H d) φ *ᵥ v) + B * C.g * n
    0 ≤ q ∧
      ENNReal.ofReal ((C.extEll 0 / C.extEll (d + 1)) ^ 2) *
        C.transferSq J 0 (d + 1) (by omega)
          (castField (congrArg C.extSide (Nat.zero_add (d + 1)).symm) v)
          (castField (congrArg C.extSide (Nat.zero_add (d + 1)).symm) φ) ≤
      ENNReal.ofReal (n + B * √n * √q) := by
  intro n q
  have hn : 0 ≤ n := sum_nonneg fun _ _ => sq_nonneg _
  have hq₀ : 0 ≤ q := (mul_nonneg hg.le hn).trans hq
  have hf :
      ENNReal.ofReal ((C.extEll 1 / C.extEll (d + 1)) ^ 2) *
        C.transferSq J 1 d (by omega) (castField (congrArg C.extSide (Nat.add_comm 1 d).symm) v)
          (castField (congrArg C.extSide (Nat.add_comm 1 d).symm) φ) ≤
      ENNReal.ofReal (n + A * √n * √q) := by
    by_cases h : d = 0
    · subst d
      change ENNReal.ofReal ((C.extEll 1 / C.extEll 1) ^ 2) * C.transferSq J 1 0 _ v φ ≤ _
      simp only [ObservationChain.extEll, pow_zero, div_one, one_pow, ENNReal.ofReal_one,
        one_mul]
      refine (metric_transferSq_identity C J 1 (by omega) v φ).le.trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact le_add_of_nonneg_right (by positivity)
    · apply (hzero (Nat.pos_of_ne_zero h)).trans
      apply ENNReal.ofReal_le_ofReal
      apply add_le_add_right
      change A * √n * √(_ + A * gj * n) ≤ A * √n * √q
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sqrt_le_sqrt
      apply add_le_add_right
      refine mul_le_mul_of_nonneg_right ?_ hn
      calc
        _ ≤ A * (2 * C.g) := mul_le_mul_of_nonneg_left hgj hA
        _ = (2 * A) * C.g := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB hg.le
  refine ⟨hq₀, (metric_spin_transfer_bound C J hJ hg hg' hSite hReg hA hL hm hsmall d (d + 1)
    (by omega) rfl (Nat.add_comm 1 d) v φ q hq hf).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' (sqrt_nonneg _)) (sqrt_nonneg _)

end Phi44.Proofs
