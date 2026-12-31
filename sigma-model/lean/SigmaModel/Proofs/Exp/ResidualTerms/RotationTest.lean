module

public import SigmaModel.Defs.Exp.Regular
public import SigmaModel.Proofs.Obs.Jets.JetCalculus

/-!
# From mixed rotation tests to the factorial jet norm (L1625)

For at most eight rotation parameters, repeated basis directions are covered by
the same mixed-derivative tests, with a fixed finite-dimensional norm conversion.
-/

public section

namespace SigmaModel.ResidualWalks

open Bg ObsJets ContinuousLinearMap

variable {G : Type} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n r m : ℕ}

private noncomputable def combine {k : ℕ} (a : Fin k → Fin m) :
    (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ∑ i, (proj i).smulRight (Pi.single (a i) 1)

private theorem combine_single {k : ℕ} (a : Fin k → Fin m) (j : Fin k) :
    combine a (Pi.single j 1) = Pi.single (a j) 1 := by
  classical
  simp only [combine, sum_apply, smulRight_apply, proj_apply, Pi.single_apply]
  simp [Finset.sum_ite_eq']

private theorem combine_rotate {k : ℕ} (a : Fin k → Fin m) (A : Fin m → G → Skew n)
    (q : Config G n) (z : Fin k → ℝ) :
    rotateSpins A (combine a z) q = rotateSpins (A ∘ a) z q := by
  classical
  funext x
  unfold rotateSpins
  congr 1
  simp only [combine, sum_apply, smulRight_apply, proj_apply, Finset.sum_apply,
    Pi.smul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.single_apply, ite_smul]

private theorem opNorm_basis {k : ℕ}
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin m → ℝ) V) (N : ℝ) (hN : 0 ≤ N)
    (hb : ∀ a : Fin k → Fin m, ‖D (fun i => Pi.single (a i) 1)‖ ≤ N) :
    ‖D‖ ≤ N * (m : ℝ) ^ k := by
  classical
  apply D.opNorm_le_bound (by positivity)
  intro v
  have hv (i : Fin k) : v i = ∑ j : Fin m, v i j • Pi.single j (1 : ℝ) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have he : D v = ∑ a : Fin k → Fin m, (∏ i, v i (a i)) • D (fun i => Pi.single (a i) 1) := by
    conv_lhs => rw [show v = fun i => ∑ j : Fin m, v i j • Pi.single j (1 : ℝ) from funext hv]
    rw [D.map_sum_finset]
    simp only [Fintype.piFinset_univ, D.map_smul_univ]
  rw [he]
  calc
    _ ≤ ∑ a : Fin k → Fin m, ‖(∏ i, v i (a i)) • D (fun i => Pi.single (a i) 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin k → Fin m, (∏ i, ‖v i‖) * N := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, norm_prod]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm _ _))
        (hb a) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by simp [Nat.cast_pow, nsmul_eq_mul]; ring

theorem jet_test_opNorm {u N : ℝ} {f : Config G n → V} {q : Config G n}
    (h : JetAt r u f q N) (A : Fin m → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖)
    (k : ℕ) (hk : k ≤ r) :
    ‖iteratedFDeriv ℝ k (fun z => f (rotateSpins A z q)) 0‖ ≤ N * (m : ℝ) ^ k := by
  have hN := (norm_nonneg _).trans (h.2 0 (Nat.zero_le _) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i))
  apply opNorm_basis _ _ hN
  intro a
  let L := combine a
  let g := fun z => f (rotateSpins A z q)
  have hdiff : ContDiffAt ℝ k g (L 0) := by
    rw [map_zero]
    exact (h.1 m A).of_le (by exact_mod_cast hk)
  have he := iterated_linear_precomp L hdiff
  have he' := congrArg (fun d : ContinuousMultilinearMap ℝ
    (fun _ : Fin k => Fin k → ℝ) V => d (fun i => Pi.single i 1)) he
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L, combine_single,
    map_zero] at he'
  change iteratedFDeriv ℝ k (fun z => f (rotateSpins A (combine a z) q)) 0
    (fun i => Pi.single i 1) = _ at he'
  simp only [combine_rotate] at he'
  rw [← he']
  exact h.2 k hk (A ∘ a) (fun i => hA (a i))

theorem jet_test_bound {u N : ℝ} {f : Config G n → V} {q : Config G n}
    (h : JetAt r u f q N) (A : Fin m → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) :
    jetNorm r (fun z => f (rotateSpins A z q)) 0 ≤ (r + 1 : ℕ) * (N * (m + 1 : ℝ) ^ r) := by
  have hN := (norm_nonneg _).trans (h.2 0 (Nat.zero_le _) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i))
  apply jet_le_of_derivatives
  intro k hk
  refine (jet_test_opNorm h A hA k hk).trans (mul_le_mul_of_nonneg_left ?_ hN)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith : (m : ℝ) ≤ m + 1) k).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) ≤ m + 1) hk)

end SigmaModel.ResidualWalks
