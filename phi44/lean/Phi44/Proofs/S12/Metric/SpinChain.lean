module

public import Phi44.Proofs.S12.Metric.SpinFinish
public import Phi44.Proofs.S12.Metric.CastQuantities
import Phi44.Proofs.S7.Convex.Laplacian

/-!
# Curvature and indexing of the spin comparison

The lower bound of (S1) makes the curvature bracket absorb the
spin-link prefactor. At a positive observation level, removing the
first link leaves a chain starting at level zero.
-/

open Matrix Real Finset
open scoped ENNReal Matrix

namespace Phi44.Proofs

/-- The lower Hessian bound of (S1), after shifting by the bare
coupling, dominates the bare coupling times the norm squared. -/
public theorem metric_spin_curvature {N : ℕ} [NeZero N] {c t L gm g R B : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hL : 0 ≤ L) (hg : 0 ≤ g)
    (hgm : gm ≤ R * g) (hB : L * R + 1 ≤ B)
    (H : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hFloor : FormLE (c • (-laplacian N + t • (1 : Matrix (TorusSite N) (TorusSite N) ℝ)) -
      (L * gm) • 1) H) (v : TorusField N) :
    g * (∑ x, v x ^ 2) ≤ v ⬝ᵥ (H *ᵥ v) + B * g * ∑ x, v x ^ 2 := by
  have hh := hFloor v
  have hn : 0 ≤ ∑ x, v x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul,
    show v ⬝ᵥ v = ∑ x, v x ^ 2 by simp only [dotProduct, sq]] at hh
  have hLap : 0 ≤ v ⬝ᵥ (-laplacian N *ᵥ v) := by
    rw [convex_laplacian_energy]
    positivity
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgm hL) hn
  have hh'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hg) hn
  nlinarith only [hh, hh', hh'', mul_nonneg hc hLap, mul_nonneg (mul_nonneg hc ht) hn]

/-- Cast the spin comparison to the indexing of (e.metric). -/
public theorem metric_spin_from_zero (C : ObservationChain) (J : C.LinkFamily)
    (hJ : C.IsLinkFamily J) (hg : 0 < C.g) (hg' : C.g ≤ 1)
    (hSite : TransferMatrix.OneSitePotential.Stmt) (hReg : SpinPotential.Regular.Stmt)
    {A L B gj : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hgj : gj ≤ 2 * C.g)
    (hm : -(L * C.g) ≤ C.mass) (hsmall : L * C.g ≤ 32)
    (hB : 2 * A ≤ B) (hB' : 2 * (L / 32) + (L / 32) ^ 2 + (1 + L / 32) ^ 2 * A ≤ B)
    (d : ℕ) (hd : 0 + (d + 1) ≤ C.M + 1) (φ v : TorusField (C.side (0 + d)))
    (hq : ∀ ψ w : TorusField (C.side d), C.g * (∑ x, w x ^ 2) ≤
      w ⬝ᵥ (hessian (C.H d) ψ *ᵥ w) + B * C.g * ∑ x, w x ^ 2)
    (hLevel : ∀ k (hk : 1 + (k + 1) ≤ C.M + 1) (ψ w : TorusField (C.side (1 + k))),
      ENNReal.ofReal ((C.extEll 1 / C.extEll (1 + (k + 1))) ^ 2) *
        C.transferSq J 1 (k + 1) hk w ψ ≤
        ENNReal.ofReal ((∑ x, w x ^ 2) + A * √(∑ x, w x ^ 2) *
          √(w ⬝ᵥ (hessian (C.H (1 + k)) ψ *ᵥ w) + A * gj * ∑ x, w x ^ 2))) :
    let n := ∑ x, v x ^ 2
    let q := v ⬝ᵥ (hessian (C.H (0 + d)) φ *ᵥ v) + B * C.g * n
    0 ≤ q ∧
      ENNReal.ofReal ((C.extEll 0 / C.extEll (0 + (d + 1))) ^ 2) *
        C.transferSq J 0 (d + 1) hd v φ ≤ ENNReal.ofReal (n + B * √n * √q) := by
  let eq := congrArg C.side (Nat.zero_add d)
  let w := castField eq v
  let ψ := castField eq φ
  have hd' : d ≤ C.M := by omega
  have hSpin := metric_finish_spin C J hJ hg hg' hSite hReg hA hL hgj hm hsmall hB hB'
    d hd' w ψ (hq ψ w) (fun hp => by
      cases d with
      | zero => omega
      | succ k =>
        have he : 1 + k = k + 1 := Nat.add_comm _ _
        have hj : 1 + (k + 1) = k + 1 + 1 := congrArg (· + 1) he
        have hh := hLevel k (by omega) (castField (congrArg C.side he.symm) ψ)
          (castField (congrArg C.side he.symm) w)
        rw [metric_cast_square_norm (congrArg C.side he.symm) w,
          metric_cast_level_hessian C he.symm ψ w, congrArg C.extEll hj] at hh
        exact hh)
  dsimp only at hSpin
  have hnorm := metric_cast_square_norm eq v
  have hcurv := metric_cast_level_hessian C (Nat.zero_add d) φ v
  have hvEq := metric_cast_cancel (congrArg C.extSide (Nat.zero_add (d + 1))) v
  have hφEq := metric_cast_cancel (congrArg C.extSide (Nat.zero_add (d + 1))) φ
  change (∑ x, w x ^ 2) = ∑ x, v x ^ 2 at hnorm
  change w ⬝ᵥ (hessian (C.H d) ψ *ᵥ w) = v ⬝ᵥ (hessian (C.H (0 + d)) φ *ᵥ v) at hcurv
  change castField (congrArg C.extSide (Nat.zero_add (d + 1)).symm) w = v at hvEq
  change castField (congrArg C.extSide (Nat.zero_add (d + 1)).symm) ψ = φ at hφEq
  rw [hnorm, hcurv, hvEq, hφEq, ← congrArg C.extEll (Nat.zero_add (d + 1))] at hSpin
  exact hSpin

end Phi44.Proofs
