module

public import Phi44.Defs.S8a.Growth
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Exponential growth of derivative entries and their two derivatives

Convert the entry bounds of Step 1 into the norm bounds needed for
differentiation of the Gaussian average at paper line 2072. The growth
constants here may depend on the torus, since they are used for domination.
-/

open Matrix

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ} {k : ℕ}

private theorem stepA_multilinear_norm {n : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => TorusField N) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ xs : Fin n → TorusSite N, ‖T (fun i => Pi.single (xs i) 1)‖ ≤ B) :
    ‖T‖ ≤ (Fintype.card (Fin n → TorusSite N) : ℝ) * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv (i : Fin n) : v i = ∑ j : TorusSite N, v i j • Pi.single j (1 : ℝ) := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [show v = fun i => ∑ j : TorusSite N, v i j • Pi.single j (1 : ℝ) from funext hv]
  change ‖T.toMultilinearMap (fun i => ∑ j : TorusSite N, v i j • Pi.single j (1 : ℝ))‖ ≤ _
  rw [T.toMultilinearMap.map_sum]
  calc
    _ ≤ ∑ xs : Fin n → TorusSite N, ‖T (fun i => v i (xs i) • Pi.single (xs i) 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin n → TorusSite N, B * ∏ i, ‖v i‖ := by
      refine Finset.sum_le_sum fun xs _ => ?_
      rw [T.map_smul_univ, norm_smul]
      have hp : ‖∏ i, v i (xs i)‖ ≤ ∏ i, ‖v i‖ := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (v i) (xs i))
      exact (mul_le_mul hp (hT xs) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- An exponential bound on each derivative entry gives an exponential
bound on the multilinear operator norm. -/
public theorem stepA_derivBound_norm {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A)
    (h : DerivBound r k H A) (φ : TorusField N) :
    ‖iteratedFDeriv ℝ k H φ‖ ≤
      ((Fintype.card (Fin k → TorusSite N) : ℝ) * A * (Fintype.card (TorusSite N) : ℝ)^2) *
        Real.exp ‖φ‖ := by
  let c : ℝ := Fintype.card (TorusSite N)
  have he (xs : Fin k → TorusSite N) : envGrowth r 1 xs φ ≤ c^2 * Real.exp ‖φ‖ := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul]
    have hn (z u : TorusSite N) :
        Real.exp (-r * torusDist z u + |φ u|) ≤ Real.exp ‖φ‖ := by
      apply Real.exp_le_exp.mpr
      refine (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (Real.sqrt_nonneg _))).trans ?_
      exact (Real.norm_eq_abs (φ u)) ▸ norm_le_pi_norm φ u
    calc
      _ ≤ ∑ _ : TorusSite N, 1 * ∑ _ : TorusSite N, Real.exp ‖φ‖ := by
        refine Finset.sum_le_sum fun z _ => ?_
        exact mul_le_mul
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
            (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)))
          (Finset.sum_le_sum fun u _ => hn z u)
          (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) zero_le_one
      _ = _ := by simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul, pow_two, mul_assoc]
  refine (stepA_multilinear_norm (iteratedFDeriv ℝ k H φ) (B := A * (c^2 * Real.exp ‖φ‖)) (by positivity) fun xs => ?_).trans_eq ?_
  · simpa only [Real.norm_eq_abs, derivEntry] using
      (h φ xs).trans (mul_le_mul_of_nonneg_left (he xs) hA)
  · dsimp [c]
    ring

private theorem stepA_derivEntry_fderiv (hH : ContDiff ℝ (k + 1 : ℕ) H)
    (φ : TorusField N) (xs : Fin k → TorusSite N) (y : TorusSite N) :
    fderiv ℝ (fun ψ => derivEntry k H ψ xs) φ (Pi.single y 1) =
      derivEntry (k + 1) H φ (Fin.cons y xs) := by
  let q : Fin k → TorusField N := fun i => Pi.single (xs i) 1
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ q
  have hd := (hH.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k) φ).hasFDerivAt
  have hcomp := L.hasFDerivAt.comp φ hd
  change fderiv ℝ (L ∘ iteratedFDeriv ℝ k H) φ (Pi.single y 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_iteratedFDeriv]
  change iteratedFDeriv ℝ (k + 1) H φ (Fin.cons (Pi.single y 1) q) = _
  congr 1
  funext i
  exact Fin.cases (by rfl) (fun _ => by rfl) i

/-- Two further coordinate derivatives of a jet entry are obtained by
inserting the two sites into the index tuple. -/
public theorem stepA_jet_hessian (hH : ContDiff ℝ (k + 2 : ℕ) H)
    (φ : TorusField N) (xs : Fin k → TorusSite N) (x y : TorusSite N) :
    iteratedFDeriv ℝ 2 (fun ψ => derivEntry k H ψ xs) φ ![Pi.single y 1, Pi.single x 1] =
      derivEntry (k + 2) H φ (Fin.cons y (Fin.cons x xs)) := by
  have hF : ContDiff ℝ 2 (fun ψ => derivEntry k H ψ xs) := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ (fun i => Pi.single (xs i) 1)
    exact L.contDiff.comp (hH.iteratedFDeriv_right (m := 2) (i := k)
      (by exact_mod_cast (show 2 + k ≤ k + 2 by omega)))
  rw [((hF.differentiable_iteratedFDeriv (m := 1) (by decide) φ).iteratedFDeriv_succ_apply_left')]
  simp only [iteratedFDeriv_one_apply, Fin.tail, Matrix.cons_val_zero]
  have hfirst : (fun ψ => fderiv ℝ (fun ψ' => derivEntry k H ψ' xs) ψ (Pi.single x 1)) =
      (fun ψ => derivEntry (k + 1) H ψ (Fin.cons x xs)) :=
    funext fun ψ => stepA_derivEntry_fderiv (hH.of_le (by exact_mod_cast Nat.le_succ (k + 1))) ψ xs x
  change fderiv ℝ (fun ψ => fderiv ℝ (fun ψ' => derivEntry k H ψ' xs) ψ (Pi.single x 1)) φ
    (Pi.single y 1) = _
  rw [hfirst]
  exact stepA_derivEntry_fderiv hH φ (Fin.cons x xs) y

/-- Bounds at three consecutive orders give the value, gradient and
Hessian domination for the Gaussian derivative formula. -/
public theorem stepA_jet_through_two {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hH : ContDiff ℝ (k + 2 : ℕ) H) (h0 : DerivBound r k H A)
    (h1 : DerivBound r (k + 1) H A) (h2 : DerivBound r (k + 2) H A)
    (xs : Fin k → TorusSite N) :
    let F := fun ψ => derivEntry k H ψ xs
    ContDiff ℝ 2 F ∧ ∃ B ≥ 0,
      (∀ φ, ‖F φ‖ ≤ B * Real.exp ‖φ‖) ∧
      (∀ φ, ‖fderiv ℝ F φ‖ ≤ B * Real.exp ‖φ‖) ∧
      (∀ φ, ‖iteratedFDeriv ℝ 2 F φ‖ ≤ B * Real.exp ‖φ‖) := by
  intro F
  have hnorm (n : ℕ) (hn : DerivBound r n H A) (φ : TorusField N) (ys : Fin n → TorusSite N) :
      ‖derivEntry n H φ ys‖ ≤
        ((Fintype.card (Fin n → TorusSite N) : ℝ) * A * (Fintype.card (TorusSite N) : ℝ)^2) *
          Real.exp ‖φ‖ := by
    refine ((iteratedFDeriv ℝ n H φ).le_opNorm _).trans ?_
    have hs (i : Fin n) : ‖(Pi.single (ys i) 1 : TorusField N)‖ ≤ 1 :=
      by simp [Pi.norm_single]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hs i))).trans ?_
    exact stepA_derivBound_norm hr hA hn φ
  let K (n : ℕ) : ℝ := (Fintype.card (Fin n → TorusSite N) : ℝ) * A * (Fintype.card (TorusSite N) : ℝ)^2
  have hK (n : ℕ) : 0 ≤ K n := by dsimp [K]; positivity
  let B : ℝ := K k + (Fintype.card (TorusSite N) : ℝ) * K (k + 1) +
    (Fintype.card (Fin 2 → TorusSite N) : ℝ) * K (k + 2)
  have hh : ContDiff ℝ 2 F := by
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => TorusField N) ℝ (fun i => Pi.single (xs i) 1)
    exact L.contDiff.comp (hH.iteratedFDeriv_right (m := 2) (i := k) (by exact_mod_cast (show 2 + k ≤ k + 2 by omega)))
  have hK₁ : 0 ≤ (Fintype.card (TorusSite N) : ℝ) * K (k + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (hK _)
  have hK₂ : 0 ≤ (Fintype.card (Fin 2 → TorusSite N) : ℝ) * K (k + 2) :=
    mul_nonneg (Nat.cast_nonneg _) (hK _)
  refine ⟨hh, B, add_nonneg (add_nonneg (hK _) hK₁) hK₂, ?_, ?_, ?_⟩
  · intro φ
    refine (hnorm k h0 φ xs).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    exact (le_add_of_nonneg_right hK₁).trans (le_add_of_nonneg_right hK₂)
  · intro φ
    refine (ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (add_nonneg (add_nonneg (hK _) hK₁) hK₂) (Real.exp_nonneg _)) fun v => ?_)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : TorusSite N, ‖v‖ * (K (k + 1) * Real.exp ‖φ‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [show (Pi.single i (v i)) = v i • Pi.single i (1 : ℝ) by
          rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, norm_smul]
        change ‖v i‖ * ‖fderiv ℝ (fun ψ => derivEntry k H ψ xs) φ (Pi.single i 1)‖ ≤ _
        rw [stepA_derivEntry_fderiv (hH.of_le (by exact_mod_cast Nat.le_succ (k + 1)))]
        exact mul_le_mul (norm_le_pi_norm v i) (hnorm _ h1 φ _) (norm_nonneg _) (norm_nonneg _)
      _ = ((Fintype.card (TorusSite N) : ℝ) * K (k + 1)) * Real.exp ‖φ‖ * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_left (hK _)).trans (le_add_of_nonneg_right hK₂)) (Real.exp_nonneg _)) (norm_nonneg _)
  · intro φ
    refine (stepA_multilinear_norm _ (mul_nonneg (hK (k + 2)) (Real.exp_nonneg ‖φ‖)) fun ys => ?_).trans ?_
    · have hbasis : ![(Pi.single (ys 0) 1 : TorusField N), Pi.single (ys 1) 1] =
          fun i => Pi.single (ys i) 1 := by funext i; fin_cases i <;> rfl
      rw [← hbasis, stepA_jet_hessian hH]
      exact hnorm _ h2 φ _
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      exact le_add_of_nonneg_left (add_nonneg (hK _) hK₁)

end Phi44.Proofs
