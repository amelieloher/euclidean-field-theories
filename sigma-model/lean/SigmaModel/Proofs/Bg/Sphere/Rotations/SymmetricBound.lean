module

public import SigmaModel.Proofs.Bg.Sphere.Rotations.Diagonal
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Polarization

/-!
# Symmetrized rotation bounds for RotWordSymmetric

The mixed derivative bound of L1074–L1078 bounds the sum over all orders
of the directions, by polarization.
-/

public section

namespace SigmaModel.Bg.RotationWords

open ContinuousLinearMap NormedSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

@[expose] def SimultaneousBound (r : ℕ) (F : (ι → Amb n) → E) (q : ι → Amb n)
    (weight : ι → ℝ) (N : ℝ) : Prop :=
  ∀ m ≤ r, ∀ A : Fin m → ι → Amb n →L[ℝ] Amb n,
    (∀ j x, SpinSkew (A j x) ∧ ‖A j x‖ ≤ weight x) →
    ‖iteratedFDeriv ℝ m
      (fun z : Fin m → ℝ => F (fun x => exp (∑ j, z j • A j x) (q x))) 0
      (fun j => Pi.single j 1)‖ ≤ N

private theorem sum_skew {r : ℕ} (A : Fin r → Amb n →L[ℝ] Amb n)
    (hA : ∀ j, SpinSkew (A j)) : SpinSkew (∑ j, A j) := by
  intro u v
  simp only [sum_apply, sum_inner, inner_sum]
  have he (i : Fin r) : inner ℝ (A i u) v = -inner ℝ u (A i v) := hA i u v
  simp only [he, Finset.sum_neg_distrib]

private theorem smul_skew (A : Amb n →L[ℝ] Amb n) (hA : SpinSkew A) (s : ℝ) :
    SpinSkew (s • A) := by
  intro u v
  simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
  rw [hA u v, mul_neg]

omit [Fintype ι] in
private theorem single_weighted (c : Letter ι n) (weight : ι → ℝ)
    (hweight : ∀ x, 0 ≤ weight x) (hc : SpinSkew c.2 ∧ ‖c.2‖ ≤ weight c.1) (x : ι) :
    let B : ι → Amb n →L[ℝ] Amb n := Pi.single c.1 c.2
    SpinSkew (B x) ∧ ‖B x‖ ≤ weight x := by
  dsimp only
  by_cases h : x = c.1
  · subst x
    simpa using hc
  · simp [Pi.single_eq_of_ne h, SpinSkew, hweight]

omit [Fintype ι] [DecidableEq ι] in
private theorem signed_average_weighted {r : ℕ} (hr : 0 < r)
    (u : Fin r → ι → Amb n →L[ℝ] Amb n) (b : Fin r → Bool) (weight : ι → ℝ)
    (hu : ∀ j x, SpinSkew (u j x) ∧ ‖u j x‖ ≤ weight x) (x : ι) :
    let B := (r : ℝ)⁻¹ • ∑ j, wordSign (b j) • u j
    SpinSkew (B x) ∧ ‖B x‖ ≤ weight x := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  simp only [Pi.smul_apply, Finset.sum_apply]
  constructor
  · exact smul_skew _ (sum_skew _ fun j => smul_skew _ (hu j x).1 _) _
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr'), ← div_eq_inv_mul]
    refine (div_le_iff₀ hr').mpr ((norm_sum_le _ _).trans ?_)
    simp only [norm_smul, Real.norm_eq_abs, abs_wordSign, one_mul]
    calc
      _ ≤ ∑ _j : Fin r, weight x := Finset.sum_le_sum fun j _ => (hu j x).2
      _ = weight x * r := by simp [nsmul_eq_mul, mul_comm]

theorem norm_sum_rotation_orders {r : ℕ} (hr : 0 < r) (c : Fin r → Letter ι n)
    (F : (ι → Amb n) → E) (q : ι → Amb n) (weight : ι → ℝ) (N : ℝ)
    (hF : ContDiff ℝ r F) (hs : SimultaneousBound r F q weight N)
    (hweight : ∀ x, 0 ≤ weight x) (hc : ∀ j, SpinSkew (c j).2 ∧ ‖(c j).2‖ ≤ weight (c j).1) :
    ‖∑ σ : Equiv.Perm (Fin r), rotWord (List.ofFn (c ∘ σ)) F q‖ ≤ (r : ℝ) ^ r * N := by
  let M := linearWordMultilinear r F hF q
  let T := M.compLinearMap (fun _ => familyGenerator)
  let u (j : Fin r) : ι → Amb n →L[ℝ] Amb n := Pi.single (c j).1 (c j).2
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hu j x := single_weighted (c j) weight hweight (hc j) x
  have hTp (σ : Equiv.Perm (Fin r)) : T (u ∘ σ) = rotWord (List.ofFn (c ∘ σ)) F q := by
    rw [rotWord_eq_linearWord, List.map_ofFn]
    simp only [T, MultilinearMap.compLinearMap_apply, M, linearWordMultilinear_apply,
      Function.comp_def, u, familyGenerator_single]
  have hTb (b : Fin r → Bool) :
      ‖T (fun _ => ∑ j, wordSign (b j) • u j)‖ ≤ (r : ℝ) ^ r * N := by
    let D := ∑ j, wordSign (b j) • u j
    let B := (r : ℝ)⁻¹ • D
    have hB := signed_average_weighted hr u b weight hu
    have hd : T (fun _ => B) = linearWord (List.replicate r (familyGenerator B)) F q := by
      simp only [T, M, MultilinearMap.compLinearMap_apply, linearWordMultilinear_apply,
        List.ofFn_const]
    have hN := hs r le_rfl (fun _ => B) (fun _ x => hB x)
    have hnorm : ‖T (fun _ => B)‖ ≤ N := by
      rw [hd, linearWord_diagonal B q r F hF]
      exact hN
    have he : D = (r : ℝ) • B := by
      rw [show B = (r : ℝ)⁻¹ • D from rfl, smul_smul, mul_inv_cancel₀ hr'.ne', one_smul]
    change ‖T (fun _ => D)‖ ≤ _
    rw [he, T.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr'.le _)]
    exact mul_le_mul_of_nonneg_left hnorm (pow_nonneg hr'.le _)
  have hpol := signed_diagonal_sum T u
  simp only [hTp] at hpol
  let d : ℝ := Fintype.card (Fin r → Bool)
  have hd : 0 < d := by
    change (0 : ℝ) < (Fintype.card (Fin r → Bool) : ℝ)
    exact_mod_cast (Fintype.card_pos (α := Fin r → Bool))
  have hsum : ‖∑ b : Fin r → Bool, (∏ i, wordSign (b i)) •
      T (fun _ => ∑ i, wordSign (b i) • u i)‖ ≤ d * ((r : ℝ) ^ r * N) := by
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ : Fin r → Bool => (r : ℝ) ^ r * N) ?_).trans_eq ?_)
    · intro b _
      rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod, Finset.prod_congr rfl
        (fun i _ => abs_wordSign (b i)), Finset.prod_const_one, one_mul]
      exact hTb b
    · simp [d, nsmul_eq_mul]
  rw [hpol, norm_smul, Real.norm_of_nonneg hd.le] at hsum
  exact le_of_mul_le_mul_left hsum hd

end SigmaModel.Bg.RotationWords
