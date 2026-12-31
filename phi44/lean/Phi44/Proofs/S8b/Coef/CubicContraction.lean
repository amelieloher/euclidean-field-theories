module

public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8b.Coef.ProfileContraction
import Phi44.Proofs.S8b.Coef.ReverseStep
import Mathlib.Tactic.Ring

/-!
# The cubic contraction through two profiles

The power difference has three terms, each with a conditioned covariance
and two long lines. The two incident profiles each carry an external link
(paper lines 2130–2136).
-/

open Matrix Finset

namespace Phi44.Proofs

/-- A profile with three fixed indices and an external link on its last
index. -/
@[expose] public noncomputable def coef_one_external {κ η : Type*} [Fintype κ]
    (P : (Fin 4 → κ) → ℝ) (J : κ → η → ℝ) (a r s : κ) (u : η) : ℝ :=
  ∑ e, P ![a, r, s, e] * J e u

/-- The cubic contraction with separately specified factors on its two
profiles and two external links. -/
@[expose] public noncomputable def coef_cubic_contraction
    {κ η : Type*} [Fintype κ] (P P' : (Fin 4 → κ) → ℝ) (J J' : κ → η → ℝ)
    (G C C' : κ → κ → ℝ) (u v : η) : ℝ :=
  ∑ z : (κ × κ) × (κ × κ) × (κ × κ),
    G z.1.1 z.1.2 * C z.2.1.1 z.2.1.2 * C' z.2.2.1 z.2.2.2 *
      coef_one_external P J z.1.1 z.2.1.1 z.2.2.1 u *
      coef_one_external P' J' z.1.2 z.2.1.2 z.2.2.2 v

private theorem coef_one_external_sum {ι κ η : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (J : Matrix κ η ℝ) (a r s : κ) (u : η) :
    coef_one_external (fun zs => ∑ x, ∏ i, H x (zs i)) J a r s u =
      ∑ x, H x a * H x r * H x s * (H * J) x u := by
  unfold coef_one_external
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.mul_apply]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [mul_sum]
  exact sum_congr rfl fun e _ => by ring

private theorem coef_cubic_contraction_sum {ι κ η : Type*} [Fintype ι] [Fintype κ]
    (H : Matrix ι κ ℝ) (J : Matrix κ η ℝ) (G C C' : Matrix κ κ ℝ) (u v : η) :
    coef_cubic_contraction (fun zs => ∑ x, ∏ i, H x (zs i)) (fun zs => ∑ x, ∏ i, H x (zs i))
      J J G C C' u v =
      ∑ x, ∑ y, (H * G * Hᵀ) x y * (H * C * Hᵀ) x y * (H * C' * Hᵀ) x y *
        (H * J) x u * (H * J) y v := by
  let L (x : ι) (a r s : κ) := H x a * H x r * H x s * (H * J) x u
  let R (y : ι) (d t w : κ) := H y d * H y t * H y w * (H * J) y v
  let D (z : (κ × κ) × (κ × κ) × (κ × κ)) :=
    G z.1.1 z.1.2 * C z.2.1.1 z.2.1.2 * C' z.2.2.1 z.2.2.2
  simp only [coef_cubic_contraction, coef_one_external_sum]
  change (∑ z, D z * (∑ x, L x z.1.1 z.2.1.1 z.2.2.1) * (∑ y, R y z.1.2 z.2.1.2 z.2.2.2)) = _
  have he (K : Matrix κ κ ℝ) (x y : ι) :
      (H * K * Hᵀ) x y = ∑ z : κ × κ, H x z.1 * K z.1 z.2 * H y z.2 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_sum, mul_assoc, Fintype.sum_prod_type]
  let F (z : (κ × κ) × (κ × κ) × (κ × κ)) (x y : ι) :=
    D z * L x z.1.1 z.2.1.1 z.2.2.1 * R y z.1.2 z.2.1.2 z.2.2.2
  calc
    _ = ∑ z, ∑ x, ∑ y, F z x y := by
      simp only [F, mul_sum, sum_mul]
      exact sum_congr rfl fun z _ => sum_comm
    _ = ∑ x, ∑ y, ∑ z, F z x y := by
      conv_lhs =>
        enter [2, z]
        rw [← Fintype.sum_prod_type (f := fun xy : ι × ι => F z xy.1 xy.2)]
      rw [sum_comm]
      simp only [Fintype.sum_prod_type]
    _ = _ := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [he G, he C, he C']
      let A (z : κ × κ) := H x z.1 * G z.1 z.2 * H y z.2
      let B (z : κ × κ) := H x z.1 * C z.1 z.2 * H y z.2
      let B' (z : κ × κ) := H x z.1 * C' z.1 z.2 * H y z.2
      let U := (H * J) x u
      let V := (H * J) y v
      change _ = (∑ z, A z) * (∑ z, B z) * (∑ z, B' z) * U * V
      have hh : (∑ z, A z) * (∑ z, B z) * (∑ z, B' z) * U * V =
          ∑ i, ∑ j, ∑ k, A i * B j * B' k * U * V := by
        simp only [sum_mul]
        apply sum_congr rfl
        intro i _
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
      rw [hh]
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro w _
      dsimp only [F, D, L, R, A, B, B', U, V]
      ring

private theorem coef_cubic_sandwich_entries {ι κ : Type*} [Fintype ι]
    (H : Matrix ι κ ℝ) (D : Matrix ι ι ℝ) (u v : κ) :
    (Hᵀ * D * H) u v = ∑ x, ∑ y, H x u * D x y * H y v := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  exact sum_comm

/-- The cubic step sandwich expands as three contractions of two
profiles, two single-step means, one short line and two long lines. -/
public theorem coef_stepS_profiles
    (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt)
    (b : ℕ) [NeZero b] (hb : Odd b) (N m : ℕ) [NeZero N]
    (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) (u v : TorusSite N) :
    let P := quarticProfile b m (b * N) ν t
    let J := refJ b m N ν t
    let G := refGamma b m N ν t
    let C := refCov b m (b * N) ν t
    let C' := C - G
    stepS b m N ν t u v =
      coef_cubic_contraction P P J J G C C u v +
      coef_cubic_contraction P P J J G C C' u v +
      coef_cubic_contraction P P J J G C' C' u v := by
  intro P J G C C'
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
  change _ = H * C' * Hᵀ at hnext
  change (levelZeroCov b m (b * N) ν t).submatrix e e = H * C * Hᵀ at hprev
  have hdrop := coef_stepDecrease_one hr hc b hb N m ν t hν ht
  change _ = H * G * Hᵀ at hdrop
  have hp (x y : TorusSite (b ^ (m + 1 - 0) * N)) :
      stepDecrease b m N ν t 3 x y = (H * G * Hᵀ) x y *
      (((H * C * Hᵀ) x y) ^ 2 + (H * C * Hᵀ) x y * (H * C' * Hᵀ) x y + ((H * C' * Hᵀ) x y) ^ 2) := by
    rw [← hdrop, ← hprev, ← hnext]
    simp only [stepDecrease, Matrix.of_apply, Matrix.submatrix_apply, e, pow_one]
    ring
  rw [stepS, hJ, coef_cubic_sandwich_entries, hP]
  simp only [coef_cubic_contraction_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [hp]
  ring

end Phi44.Proofs
