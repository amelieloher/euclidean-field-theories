module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds

/-!
# SquareErrorContraction (L1370–L1376)

Reindexing the output rotation fields controls every coordinate of the mixed derivative.
The resulting operator norm estimates give a dimension-independent bilinear product bound.
-/

public section

namespace SigmaModel

open Set Filter
open scoped Matrix

namespace SquareNormal

private theorem rotation_reindex {n m j : ℕ} {G : Type} (A : Fin m → G → Skew n)
    (a : Fin j → Fin m) (V : Config G n) (z : Fin j → ℝ) :
    rotateSpins A (∑ i, z i • Pi.single (a i) (1 : ℝ)) V =
      rotateSpins (fun i => A (a i)) z V := by
  classical
  unfold rotateSpins
  funext x
  congr 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Pi.single_apply, ite_smul]

private theorem mixed_reindex {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r m j : ℕ} {u B : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hj : j ≤ r) (A : Fin m → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖) (a : Fin j → Fin m) :
    ‖iteratedFDeriv ℝ j (fun z : Fin m → ℝ => f (rotateSpins A z V)) 0
      (fun i => Pi.single (a i) 1)‖ ≤ B := by
  classical
  let L : (Fin j → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (Pi.single (a i) (1 : ℝ))
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  have hcomp : F ∘ L = fun z => f (rotateSpins (fun i => A (a i)) z V) := by
    funext z
    exact congrArg f (by simpa [L, sum_apply] using (rotation_reindex A a V z))
  have hL (i : Fin j) : L (Pi.single i 1) = Pi.single (a i) 1 := by
    simp [L, sum_apply, Pi.single_apply, ite_smul]
  have hF := hf.1 m A
  obtain ⟨s, hs, hfs⟩ := hF.contDiffOn (m := (j : WithTop ℕ∞))
    (by exact_mod_cast hj) (by simp)
  obtain ⟨t, ht, hto, h0t⟩ := mem_nhds_iff.1 hs
  have hpre := hto.preimage L.continuous
  have h0 : (0 : Fin j → ℝ) ∈ L ⁻¹' t := by simpa using h0t
  have hder : iteratedFDeriv ℝ j (F ∘ L) 0 =
      (iteratedFDeriv ℝ j F 0).compContinuousLinearMap (fun _ => L) := by
    rw [← iteratedFDerivWithin_of_isOpen j hpre h0,
      L.iteratedFDerivWithin_comp_right (hfs.mono ht) hto.uniqueDiffOn
        hpre.uniqueDiffOn h0 le_rfl, map_zero,
      iteratedFDerivWithin_of_isOpen j hto h0t]
  have h := hf.2 j hj (fun i => A (a i)) (fun i => hA (a i))
  rw [← hcomp, hder, ContinuousMultilinearMap.compContinuousLinearMap_apply] at h
  simpa only [hL] using h

private theorem rotation_operator_bound {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r m j : ℕ} {u B : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hB : 0 ≤ B) (hj : j ≤ r) (hm : m ≤ r)
    (A : Fin m → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖) :
    ‖iteratedFDeriv ℝ j (fun z : Fin m → ℝ => f (rotateSpins A z V)) 0‖ ≤
      ((r : ℝ) + 1) ^ r * B := by
  classical
  let T := iteratedFDeriv ℝ j (fun z : Fin m → ℝ => f (rotateSpins A z V)) 0
  have hpow : (m : ℝ) ^ j ≤ ((r : ℝ) + 1) ^ r := by
    calc
      _ ≤ ((r : ℝ) + 1) ^ j := by gcongr; exact_mod_cast (by omega : m ≤ r + 1)
      _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) hj
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun v => ?_)
  change ‖T v‖ ≤ _
  have hv : v = fun i => ∑ k : Fin m, v i k • Pi.single k (1 : ℝ) := by
    funext i k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [T.map_sum_finset]
  simp only [Fintype.piFinset_univ]
  calc
    _ ≤ ∑ a : Fin j → Fin m, ‖T (fun i => v i (a i) • Pi.single (a i) 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : Fin j → Fin m, B * ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro a ha
      rw [T.map_smul_univ, norm_smul, norm_prod, mul_comm B]
      apply mul_le_mul
      · gcongr with i
        exact norm_le_pi_norm (v i) (a i)
      · exact mixed_reindex hf hj A hA a
      · exact norm_nonneg _
      · positivity
    _ = (m : ℝ) ^ j * B * ∏ i, ‖v i‖ := by
      simp [mul_assoc]
    _ ≤ _ := by gcongr

theorem jet_bilinear {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B D : ℝ} {f : Config G n → E} {g : Config G n → F}
    {V : Config G n} (L : E →L[ℝ] F →L[ℝ] W) (hL : ‖L‖ ≤ 1)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hf : JetAt r u f V B) (hg : JetAt r u g V D) :
    JetAt r u (fun v => L (f v) (g v)) V
      (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B * D) := by
  classical
  refine ⟨fun m A => (L.contDiff.contDiffAt.comp 0 (hf.1 m A)).clm_apply (hg.1 m A), ?_⟩
  intro m hm A hA
  let C := ((r : ℝ) + 1) ^ r
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  let H := fun z : Fin m → ℝ => g (rotateSpins A z V)
  have hF : ContDiffAt ℝ m F 0 := (hf.1 m A).of_le (by exact_mod_cast hm)
  have hH : ContDiffAt ℝ m H 0 := (hg.1 m A).of_le (by exact_mod_cast hm)
  have hb := Bg.ChartEstimates.normBilinearAt L hF hH
  have hprod : (∏ i : Fin m, ‖(Pi.single i (1 : ℝ) : Fin m → ℝ)‖) ≤ 1 := by
    calc
      _ ≤ ∏ _i : Fin m, (1 : ℝ) := by
        gcongr with i
        exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
          by_cases h : k = i <;> simp [h]
      _ = 1 := by simp
  calc
    _ ≤ ‖iteratedFDeriv ℝ m (fun z => L (F z) (H z)) 0‖ :=
      ((iteratedFDeriv ℝ m (fun z => L (F z) (H z)) 0).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hprod)
    _ ≤ ‖L‖ * ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i F 0‖ *
          ‖iteratedFDeriv ℝ (m - i) H 0‖ := hb
    _ ≤ 1 * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C * B) * (C * D) := by
      apply mul_le_mul hL
      · apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have h₁ := rotation_operator_bound hf hB (j := i) (by omega) hm A hA
        have h₂ := rotation_operator_bound hg hD (j := m - i) (by omega) hm A hA
        exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
          (norm_nonneg _) (by positivity)
      · positivity
      · positivity
    _ = 2 ^ m * C ^ 2 * B * D := by
      simp only [one_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
        Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      have hpow : (2 : ℝ) ^ m ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hm
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (sq_nonneg C)) hB) hD

theorem jet_add {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B D : ℝ}
    {f g : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hg : JetAt r u g V D) :
    JetAt r u (fun v => f v + g v) V (B + D) := by
  refine ⟨fun m A => (hf.1 m A).add (hg.1 m A), ?_⟩
  intro m hm A hA
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  let H := fun z : Fin m → ℝ => g (rotateSpins A z V)
  change ‖iteratedFDeriv ℝ m (F + H) 0 _‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf.1 m A).of_le (by exact_mod_cast hm))
    ((hg.1 m A).of_le (by exact_mod_cast hm)), add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 m hm A hA) (hg.2 m hm A hA))

private theorem jet_half {G : Type} {n r : ℕ} {u B : ℝ}
    {f : Config G n → ℝ} {V : Config G n} (hf : JetAt r u f V B) :
    JetAt r u (fun v => (1 / 2 : ℝ) • f v) V (B / 2) := by
  refine ⟨fun m A => (hf.1 m A).const_smul _, ?_⟩
  intro m hm A hA
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  change ‖iteratedFDeriv ℝ m ((1 / 2 : ℝ) • F) 0 _‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((hf.1 m A).of_le (by exact_mod_cast hm)),
    smul_apply, norm_smul]
  rw [show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num [Real.norm_eq_abs]]
  linarith [hf.2 m hm A hA]

private theorem square_decomposition {n : ℕ} (e : Sph n) (x y : Amb n) :
    (‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 =
      (1 / 2 : ℝ) • (inner ℝ (tang (e : Amb n) (x - y)) (tang (e : Amb n) (x + y)) +
        inner ℝ (e : Amb n) (x - y) * inner ℝ (e : Amb n) (x + y)) := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  have h (v : Amb n) : inner ℝ v (e : Amb n) = inner ℝ (e : Amb n) v :=
    real_inner_comm _ _
  simp only [tang, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, h, he, inner_add_right,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  rw [real_inner_comm x y]
  ring

end SquareNormal

/-- The square estimate follows by contracting the tangential and normal components separately. -/
theorem SquareErrorContraction.proof : SquareErrorContraction.Stmt := by
  intro r
  let C : ℝ := 2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2
  have hC : 1 ≤ C := by
    have h₁ : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have h₂ : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ r :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ h₂)
  refine ⟨C, hC, ?_⟩
  intro n G e V F D u' u B hu hB ht₁ ht₂ hn₁ hn₂
  have ht := SquareNormal.jet_bilinear (innerSL ℝ (E := Amb n)) (norm_innerSL_le ℝ)
    (show 0 ≤ B * u ^ 3 by positivity) (mul_nonneg hB hu) ht₁ ht₂
  have hn := SquareNormal.jet_bilinear (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
    (show 0 ≤ B * u ^ 2 by positivity) (show 0 ≤ B * u ^ 2 by positivity) hn₁ hn₂
  have h := SquareNormal.jet_half (SquareNormal.jet_add ht hn)
  change JetAt r u' (fun v => (1 / 2 : ℝ) •
    (inner ℝ (tang (e : Amb n) (F v - D v)) (tang (e : Amb n) (F v + D v)) +
      inner ℝ (e : Amb n) (F v - D v) * inner ℝ (e : Amb n) (F v + D v))) V
    ((C * (B * u ^ 3) * (B * u) + C * (B * u ^ 2) * (B * u ^ 2)) / 2) at h
  rw [show (C * (B * u ^ 3) * (B * u) + C * (B * u ^ 2) * (B * u ^ 2)) / 2 =
    C * B ^ 2 * u ^ 4 by ring] at h
  simpa only [← SquareNormal.square_decomposition] using h

end SigmaModel
