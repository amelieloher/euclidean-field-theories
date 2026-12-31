module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8b.Coef.ReverseStep
import Phi44.Proofs.S8b.Coef.QuarticExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quartic contraction through the profiles of the current level

Written at level `m`, each quartic contraction uses two copies of `P_m`,
the short line `Γ_m`, the combined long line `2 C_m - Γ_m`, and four
external copies of `J_m` (paper lines 2130–2136).
-/

open Matrix Finset

namespace Phi44.Proofs

/-- A profile with its two external legs contracted by the next link. -/
@[expose] public noncomputable def coef_two_external
    {κ η : Type*} [Fintype κ] (P : (Fin 4 → κ) → ℝ) (J : κ → η → ℝ)
    (a r : κ) (u v : η) : ℝ :=
  ∑ e, ∑ f, P ![a, r, e, f] * J e u * J f v

/-- One arrangement of the four external legs of the quartic contraction. -/
@[expose] public noncomputable def coef_quartic_contraction
    {κ η : Type*} [Fintype κ] (P : (Fin 4 → κ) → ℝ) (J : κ → η → ℝ)
    (G C : κ → κ → ℝ) (u₁ u₂ v₁ v₂ : η) : ℝ :=
  ∑ a, ∑ r, ∑ d, ∑ s, G a d * C r s *
    coef_two_external P J a r u₁ u₂ * coef_two_external P J d s v₁ v₂

private theorem coef_two_external_sum {ι κ η : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (J : Matrix κ η ℝ) (a r : κ) (u v : η) :
    coef_two_external (fun zs => ∑ x, ∏ i, H x (zs i)) J a r u v =
      ∑ x, H x a * H x r * (H * J) x u * (H * J) x v := by
  unfold coef_two_external
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mul_apply]
  simp_rw [sum_mul]
  conv_lhs =>
    enter [2, e]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro f _
  ring

private theorem coef_quartic_contraction_sum {ι κ η : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (J : Matrix κ η ℝ) (G C : Matrix κ κ ℝ) (u₁ u₂ v₁ v₂ : η) :
    coef_quartic_contraction (fun zs => ∑ x, ∏ i, H x (zs i)) J G C u₁ u₂ v₁ v₂ =
      ∑ x, ∑ y, (H * G * Hᵀ) x y * (H * C * Hᵀ) x y *
        ((H * J) x u₁ * (H * J) x u₂ * (H * J) y v₁ * (H * J) y v₂) := by
  let L (x : ι) (a r : κ) := H x a * H x r * (H * J) x u₁ * (H * J) x u₂
  let R (y : ι) (d s : κ) := H y d * H y s * (H * J) y v₁ * (H * J) y v₂
  simp only [coef_quartic_contraction, coef_two_external_sum]
  change (∑ a, ∑ r, ∑ d, ∑ s, G a d * C r s * (∑ x, L x a r) * (∑ y, R y d s)) = _
  have hexp (a r d s : κ) :
      G a d * C r s * (∑ x, L x a r) * (∑ y, R y d s) =
        ∑ x, ∑ y, G a d * C r s * L x a r * R y d s := by
    calc
      _ = (∑ x, G a d * C r s * L x a r) * (∑ y, R y d s) := by rw [mul_sum (a := G a d * C r s)]
      _ = _ := by rw [sum_mul]; simp only [mul_sum]
  simp only [hexp]
  conv_lhs =>
    enter [2, a, 2, r, 2, d]
    rw [sum_comm]
  conv_lhs =>
    enter [2, a, 2, r]
    rw [sum_comm]
  conv_lhs =>
    enter [2, a]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  conv_lhs =>
    enter [2, a, 2, r, 2, d]
    rw [sum_comm]
  conv_lhs =>
    enter [2, a, 2, r]
    rw [sum_comm]
  conv_lhs =>
    enter [2, a]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have he (K : Matrix κ κ ℝ) :
      (H * K * Hᵀ) x y = ∑ a, ∑ d, H x a * K a d * H y d := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_sum, mul_assoc]
  rw [he G, he C]
  let Z := (H * J) x u₁ * (H * J) x u₂ * (H * J) y v₁ * (H * J) y v₂
  let G' (a d : κ) := H x a * G a d * H y d
  let C' (r s : κ) := H x r * C r s * H y s
  change _ = (∑ a, ∑ d, G' a d) * (∑ r, ∑ s, C' r s) * Z
  calc
    _ = ∑ a, ∑ r, ∑ d, ∑ s, G' a d * C' r s * Z := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro s _
      dsimp only [L, R, G', C', Z]
      ring
    _ = ∑ a, ∑ d, ∑ r, ∑ s, G' a d * C' r s * Z := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by
      calc
        _ = ∑ a, ∑ d, G' a d * (∑ r, ∑ s, C' r s) * Z := by simp only [mul_sum, sum_mul]
        _ = _ := by simp only [sum_mul]

private theorem coef_profile_condMean_side_cast {D E : ℕ} [NeZero D] [NeZero E] (h : D = E)
    (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (x : TorusSite (b ^ (m - 0) * D)) (y : TorusSite D) :
    condMean b 0 m D ν t x y = condMean b 0 m E ν t
      (siteCast (congrArg (fun N => b ^ (m - 0) * N) h) x) (siteCast h y) := by
  subst E
  rfl

private theorem coef_profile_siteCast_trans {D E F : ℕ} (h : D = E) (h' : D = F)
    (x : TorusSite D) :
    siteCast (h.symm.trans h') (siteCast h x) = siteCast h' x := by
  subst E F
  rfl

/-- The conditional mean to the next level factors through the single-step mean. -/
public theorem coef_condMean_next (hc : ReferenceChain.compose.Stmt)
    (b : ℕ) [NeZero b] (hb : Odd b) (N m : ℕ) [NeZero N] (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    let e := (siteCast (levelZero_side_eq b m N)).symm
    let H := (condMean b 0 m (b * N) ν t).submatrix e id
    condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t) = H * refJ b m N ν t := by
  intro e H
  let t' := (b : ℝ) ^ 2 * t
  change condMean b 0 (m + 1) N ν t' = _
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  have ht' : 0 < t' := mul_pos (sq_pos_of_ne_zero hb') ht
  ext x y
  have hh := (hc b hb N ν t' hν ht').1 0 m (m + 1) (Nat.zero_le m) m.le_succ x y
  simp only [show m + 1 - m = 1 by omega, pow_one,
    show t' / (b : ℝ) ^ 2 = t by dsimp [t']; field_simp] at hh
  rw [hh, Matrix.mul_apply]
  have hside : b ^ (m + 1 - m) * N = b * N := by
    rw [show m + 1 - m = 1 by omega, pow_one]
  refine Fintype.sum_equiv (siteCast hside) _ _ fun z => ?_
  have hlink := (hc b hb N ν t hν ht).2.2 m (siteCast hside z) y
  rw [hlink]
  have hz : (siteCast (by simp : b * N = b ^ (m + 1 - m) * N)) (siteCast hside z) = z := by
    exact (siteCast hside).symm_apply_apply z
  rw [hz, coef_profile_condMean_side_cast hside]
  congr 2
  exact coef_profile_siteCast_trans
    ((levelZero_side_eq b m N).symm.trans (congrArg (fun S => b ^ (m - 0) * S) hside.symm))
    (levelZero_side_eq b m N).symm x

/-- The quartic step tensor is a sum over permutations of the external legs
of the contraction at the scale of the two profiles. -/
public theorem coef_stepN_profiles
    (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt)
    (b : ℕ) [NeZero b] (hb : Odd b) (N m : ℕ) [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (xs : Fin 4 → TorusSite N) :
    let P := quarticProfile b m (b * N) ν t
    let J := refJ b m N ν t
    let G := refGamma b m N ν t
    let C := (2 : ℝ) • refCov b m (b * N) ν t - G
    stepN b m N ν t xs = -(9 / 4) * ∑ σ : Equiv.Perm (Fin 4),
      coef_quartic_contraction P J G C (xs (σ 0)) (xs (σ 1)) (xs (σ 2)) (xs (σ 3)) := by
  intro P J G C
  let e := (siteCast (levelZero_side_eq b m N)).symm
  let H := (condMean b 0 m (b * N) ν t).submatrix e id
  have hJ := coef_condMean_next hc b hb N m ν t hν ht
  change _ = H * J at hJ
  have hP : P = fun zs => ∑ x, ∏ i, H x (zs i) := by
    funext zs
    change quarticProfile b m (b * N) ν t zs = _
    unfold quarticProfile
    exact Fintype.sum_equiv e.symm _ _ fun x => by
      dsimp [H]
      rw [e.apply_symm_apply]
  obtain ⟨hnext, hprev⟩ := coef_covariance_reverse hr hc b hb N m ν t hν ht
  change _ = H * (refCov b m (b * N) ν t - G) * Hᵀ at hnext
  change (levelZeroCov b m (b * N) ν t).submatrix e e = H * refCov b m (b * N) ν t * Hᵀ at hprev
  have hdrop := coef_stepDecrease_one hr hc b hb N m ν t hν ht
  change _ = H * G * Hᵀ at hdrop
  have hsum : (levelZeroCov b m (b * N) ν t).submatrix e e +
      levelZeroCov b (m + 1) N ν ((b : ℝ) ^ 2 * t) = H * C * Hᵀ := by
    rw [hnext, hprev, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext x y
    simp [C, two_mul]
    ring
  have hpower (x y) : stepDecrease b m N ν t 2 x y = (H * G * Hᵀ) x y * (H * C * Hᵀ) x y := by
    rw [← hdrop, ← hsum]
    simp only [stepDecrease, Matrix.of_apply, Matrix.add_apply, Matrix.submatrix_apply, e, pow_one]
    ring
  rw [coef_stepN_entry, hJ, hP]
  congr 1
  simp_rw [hpower, mul_sum, coef_quartic_contraction_sum]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]

end Phi44.Proofs
