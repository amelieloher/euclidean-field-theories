module

public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Obs.Jets.Chart
public import SigmaModel.Proofs.Loc.ActionDerivative.Jets

/-!
# Rotation derivatives of a kinetic tail (L1640)

With the output masks equal to one, each individual chord pairing has a
uniform bound through eight derivatives.
-/

public section

namespace SigmaModel.ExpTail

open ObsJets ContinuousLinearMap LocDerivative

private noncomputable def rotationLinear {I : Type} {m n : ℕ}
    (A : Fin m → I → Skew n) (x : I) : (Fin m → ℝ) →L[ℝ] SpinEnd n :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (matrixEnd n (A i x))

private theorem rotationLinear_bound {I : Type} {m n : ℕ}
    (A : Fin m → I → Skew n) (x : I) {u : ℝ}
    (hu : 0 ≤ u) (hm : m ≤ 8)
    (hA : ∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    ‖rotationLinear A x‖ ≤ 8*u := by
  apply opNorm_le_bound _ (by positivity)
  intro z
  have he (i : Fin m) : ‖matrixEnd n (A i x)‖ ≤ u :=
    opNorm_le_bound _ hu (fun v => by simpa only [matrixEnd_apply] using hA i v)
  calc
    _ ≤ ∑ i : Fin m, ‖z i • matrixEnd n (A i x)‖ := by
      simp only [rotationLinear, sum_apply, smulRight_apply, proj_apply]
      exact norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, u * ‖z‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, mul_comm u]
      exact mul_le_mul (norm_le_pi_norm z i) (he i) (norm_nonneg _) (norm_nonneg _)
    _ ≤ (8*u) * ‖z‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
      nlinarith [mul_nonneg (sub_nonneg.mpr hm') (mul_nonneg hu (norm_nonneg z))]

private theorem rotation_eq {I : Type} {m n : ℕ}
    (A : Fin m → I → Skew n) (V : Config I n) (x : I) :
    (fun z => (rotateSpins A z V x : Amb n)) = rotated 1 (V x) (rotationLinear A x) := by
  funext z
  simp [rotateSpins_ambient, rotated, rotationLinear, sum_apply]

theorem tail_spin_smooth {I : Type} {m n : ℕ}
    (A : Fin m → I → Skew n) (V : Config I n) (x : I) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => (rotateSpins A z V x : Amb n)) := by
  rw [rotation_eq]
  exact rotated_smooth _ _ _

private theorem spin_jet {I : Type} {m n : ℕ}
    (A : Fin m → I → Skew n) (V : Config I n) (x : I)
    {u : ℝ} (hu : 0 ≤ u) (hu' : 8*u ≤ 1) (hm : m ≤ 8)
    (hA : ∀ i v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    JetBound 8 (fun z => (rotateSpins A z V x : Amb n)) 0 2 1 := by
  let L := rotationLinear A x
  have hL : ‖L‖ ≤ 1 := (rotationLinear_bound A x hu hm hA).trans hu'
  have hd := norm_displacement_derivative (w := 1) zero_lt_one le_rfl (V x) L hL
  have he : (fun z => (rotateSpins A z V x : Amb n)) =
      fun z => displacement 1 (V x) L z + V x := by
    rw [rotation_eq]
    funext z
    simp [displacement, L]
  rw [he]
  intro j hj
  simp only [one_pow, mul_one]
  cases j with
  | zero =>
    simp [norm_iteratedFDeriv_zero]
  | succ j =>
    have hs := displacement_smooth 1 (V x) L (r := j+1)
    change ‖iteratedFDeriv ℝ (j+1) (displacement 1 (V x) L + fun _ => (V x : Amb n)) 0‖ ≤ 2
    rw [iteratedFDeriv_add_apply (f := displacement 1 (V x) L) (g := fun _ => (V x : Amb n))
      hs.contDiffAt contDiffAt_const]
    simp only [iteratedFDeriv_succ_const, Pi.zero_apply, add_zero]
    exact (hd (j+1)).trans (by norm_num)

theorem tail_chord_jet {G : Type} [AddCommGroup G] {m n : ℕ}
    (T : Periods G) (A : Fin m → G → Skew n) (V : Config G n) (e : EdgeOf G)
    {u : ℝ} (hu : 0 ≤ u) (hu' : 8*u ≤ 1) (hm : m ≤ 8)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    JetBound 8 (fun z => T.diff (rotateSpins A z V) e) 0 4 1 := by
  have ha := spin_jet A V (T.tip e) hu hu' hm (fun i => hA i _)
  have hb := spin_jet A V e.1 hu hu' hm (fun i => hA i _)
  intro j hj
  change ‖iteratedFDeriv ℝ j
    ((fun z => (rotateSpins A z V (T.tip e) : Amb n)) -
      (fun z => (rotateSpins A z V e.1 : Amb n))) 0‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((tail_spin_smooth A V (T.tip e)).contDiffAt.of_le (by simp))
    ((tail_spin_smooth A V e.1).contDiffAt.of_le (by simp))]
  simp only [one_pow, mul_one]
  apply (norm_sub_le _ _).trans
  have h := add_le_add (ha j hj) (hb j hj)
  norm_num at h
  exact h

theorem tail_inner_jet {G : Type} [AddCommGroup G] {m n : ℕ}
    (T : Periods G) (A : Fin m → G → Skew n) (V : Config G n) (e f : EdgeOf G)
    {u : ℝ} (hu : 0 ≤ u) (hu' : 8*u ≤ 1) (hm : m ≤ 8)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    JetBound 8 (fun z => inner ℝ (T.diff (rotateSpins A z V) e)
      (T.diff (rotateSpins A z V) f)) 0 4096 1 := by
  let h (e : EdgeOf G) := tail_chord_jet T A V e hu hu' hm hA
  have hs (e : EdgeOf G) : ContDiff ℝ (⊤ : ℕ∞) (fun z => T.diff (rotateSpins A z V) e) :=
    (tail_spin_smooth A V _).sub (tail_spin_smooth A V _)
  intro j hj
  simp only [one_pow, mul_one]
  apply ((innerSL ℝ).norm_iteratedFDeriv_le_of_bilinear_of_le_one (hs e) (hs f)
    0 (n := j) (by simp) (by
      apply opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul]
      apply opNorm_le_bound _ (norm_nonneg _)
      intro w
      exact abs_real_inner_le_norm v w)).trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (4*4) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← mul_assoc]
      gcongr
      · simpa using h e i (hi'.trans hj)
      · simpa using h f (j-i) ((Nat.sub_le ..).trans hj)
    _ = (2 : ℝ)^j * 16 := by
      rw [← Finset.sum_mul]
      congr 1
      · simpa [one_add_one_eq_two] using (add_pow (1 : ℝ) 1 j).symm
      · norm_num
    _ ≤ 4096 := by
      have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
      norm_num at hh
      linarith

end SigmaModel.ExpTail
