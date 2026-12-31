module

public import SigmaModel.Proofs.Tools.Jet.Composition
public import SigmaModel.Proofs.Obs.Jets.Chart

/-! # Rotation jets of smooth functions on finite ambient read sets (L7073–L7077). -/

public section

namespace SigmaModel.CountTransfer

open ObsJets LiftFlatScore ContinuousLinearMap

variable {n : ℕ} {G I : Type} [Fintype I] {𝕜 : Type} [RCLike 𝕜]

private theorem joint_rotation_smooth {r : ℕ}
    (f : (I → Amb n) → 𝕜) (hf : ContDiff ℝ r f) :
    ContDiff ℝ r (fun p : (I → SpinEnd n) × (I → Amb n) =>
      f fun x => NormedSpace.exp (p.1 x) (p.2 x)) := by
  apply hf.comp
  apply contDiff_pi.mpr
  intro x
  have he : ContDiff ℝ r (NormedSpace.exp : SpinEnd n → SpinEnd n) :=
    contDiff_iff_contDiffAt.mpr fun a => (NormedSpace.exp_analytic (𝕂 := ℝ) a).contDiffAt
  exact (he.comp ((contDiff_apply ℝ (SpinEnd n) x).comp contDiff_fst)).clm_apply
    ((contDiff_apply ℝ (Amb n) x).comp contDiff_snd)

private noncomputable def rotationParam (read : I → G) {m : ℕ}
    (A : Fin m → G → Skew n) : (Fin m → ℝ) →L[ℝ] (I → SpinEnd n) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (fun x => matrixEnd n (A i (read x)))

private theorem rotationParam_norm (read : I → G) {m : ℕ}
    (A : Fin m → G → Skew n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i (x : I) v, ‖Matrix.toEuclideanLin
      (A i (read x) : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ B * ‖v‖) :
    ‖rotationParam read A‖ ≤ m * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  simp only [rotationParam, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, B * ‖z‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have hh : ‖fun x : I => matrixEnd n (A i (read x))‖ ≤ B := by
        apply (pi_norm_le_iff_of_nonneg hB).mpr
        intro x
        exact (matrixEnd n (A i (read x))).opNorm_le_bound hB
          (fun v => by simpa only [matrixEnd_apply] using h i x v)
      exact (mul_le_mul (norm_le_pi_norm z i) hh (norm_nonneg _) (norm_nonneg _)).trans_eq
        (mul_comm _ _)
    _ = _ := by simp [mul_assoc]

/-- A smooth finite ambient read has uniform mixed rotation jets under bounded generators. -/
theorem ambient_rotation_jet (r : ℕ) (f : (I → Amb n) → 𝕜)
    (hf : ContDiff ℝ r f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type} (read : I → G) (m : ℕ), m ≤ r → ∀ (A : Fin m → G → Skew n)
      (q : Config G n) (B : ℝ), 0 ≤ B →
      (∀ i (x : I) v, ‖Matrix.toEuclideanLin (A i (read x) : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        B * ‖v‖) →
      JetAt r (fun z : Fin m → ℝ => f fun x => (rotateSpins A z q (read x) : Amb n)) 0
        (C * (max 1 ((r : ℝ) * B)) ^ r) := by
  let g (p : (I → SpinEnd n) × (I → Amb n)) :=
    f fun x => NormedSpace.exp (p.1 x) (p.2 x)
  have hg : ContDiff ℝ r g := joint_rotation_smooth f hf
  let K : Set ((I → SpinEnd n) × (I → Amb n)) :=
    {0} ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC, hCjet⟩ := JetAt.compact hK (fun x _ => hg.contDiffAt)
  refine ⟨C, hC, ?_⟩
  intro G read m hm A q B hB hA
  let v : I → Amb n := fun x => q (read x)
  let L : (Fin m → ℝ) →L[ℝ] (I → SpinEnd n) × (I → Amb n) :=
    (rotationParam read A).prod 0
  have hv : ‖v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro x
    simp [v]
  have hKV : (0, v) ∈ K := by
    exact ⟨rfl, by simpa [Metric.mem_closedBall, dist_zero_right] using hv⟩
  have hL : ‖L‖ ≤ (r : ℝ) * B := by
    apply L.opNorm_le_bound (by positivity)
    intro z
    have he : L z = (rotationParam read A z, 0) := rfl
    rw [he, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    refine ((rotationParam read A).le_opNorm z).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((rotationParam_norm read A hB hA).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hB)) (norm_nonneg _)
  have hjet : JetAt r (fun z => g ((0, v) + L z)) 0 (C * (max 1 ‖L‖) ^ r) :=
    JetAt.affine L (0, v) (by simpa using hCjet (0, v) hKV)
  have he : (fun z => g ((0, v) + L z)) =
      fun z : Fin m → ℝ => f fun x => (rotateSpins A z q (read x) : Amb n) := by
    funext z
    simp only [g, L, Prod.fst_add, Prod.snd_add, prod_apply, zero_add, zero_apply, add_zero]
    congr 1
    funext x
    simp [rotationParam, v, rotateSpins_ambient, sum_apply]
  rw [← he]
  exact hjet.mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (max_le_max_left _ hL) _) (by linarith))

/-- A smooth finite ambient read has a rotation budget depending only on the read set's
diameter and the finite-dimensional smooth function. -/
theorem ambient_jetLe (r : ℕ) (f : (I → Amb n) → 𝕜) (hf : ContDiff ℝ r f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type} [AddCommGroup G] (T : Periods G)
      (read : I → G) (u B : ℝ) (o : G) (E : Finset (EdgeOf G)),
      0 ≤ B → (∀ x : I, u * (1 + (T.graphDist (read x) o : ℝ)) ^ 8 ≤ B) →
      T.JetLe r u o E (fun q : Config G n => f fun x => (q (read x) : Amb n))
        ((r + 1) * C * (max 1 ((r : ℝ) * B)) ^ r) := by
  obtain ⟨C, hC, hjet⟩ := ambient_rotation_jet r f hf
  refine ⟨C, hC, fun {G} _ T read u B o E hB hd => ?_⟩
  refine ⟨fun _ => C * (max 1 ((r : ℝ) * B)) ^ r, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)
  · intro m hm q _ A hA
    have h := hjet read m hm A q B hB fun i x v =>
      (hA i (read x) v).trans (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _))
    refine ((iteratedFDeriv ℝ m
      (fun z : Fin m → ℝ => f fun x => (rotateSpins A z q (read x) : Amb n)) 0).le_opNorm
        (fun j => Pi.single j 1)).trans ?_
    have hprod : (∏ j : Fin m, ‖(Pi.single j (1 : ℝ) : Fin m → ℝ)‖) ≤ 1 := by
      calc
        _ ≤ ∏ _ : Fin m, (1 : ℝ) := by
          apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          intro j _
          apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
          intro k
          by_cases hj : k = j <;> simp [hj]
        _ = _ := by simp
    exact (mul_le_mul (h.norm_le m hm) hprod (by positivity) (by positivity)).trans_eq
      (mul_one _)

end SigmaModel.CountTransfer
