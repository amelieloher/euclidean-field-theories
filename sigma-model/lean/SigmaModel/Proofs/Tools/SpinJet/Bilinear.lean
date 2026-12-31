module

public import SigmaModel.Proofs.Tools.SpinJet.Algebra
public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds

/-! Operator norms and bilinear products of output-spin jets (L1370–L1376).
Use the coordinate reindexing estimate to apply ordinary Fréchet derivative bounds
to rotation pullbacks, as in Exp/SquareNormal/Contraction.
-/

public section

namespace SigmaModel.Tools

open Set Filter
open scoped Matrix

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

/-- Bound a mixed coordinate derivative, allowing repeated coordinate directions. -/
theorem rotation_mixed_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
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

/-- Bound the operator norm of a rotation pullback derivative. -/
theorem rotation_operator_bound {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r m j : ℕ} {u B : ℝ} {f : Config G n → W} {V : Config G n}
    (hf : JetAt r u f V B) (hj : j ≤ r)
    (A : Fin m → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖) :
    ‖iteratedFDeriv ℝ j (fun z : Fin m → ℝ => f (rotateSpins A z V)) 0‖ ≤
      (m : ℝ) ^ j * B := by
  classical
  let T := iteratedFDeriv ℝ j (fun z : Fin m → ℝ => f (rotateSpins A z V)) 0
  have hB := jetAt_nonneg hf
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
      · exact rotation_mixed_bound hf hj A hA a
      · exact norm_nonneg _
      · positivity
    _ = (m : ℝ) ^ j * B * ∏ i, ‖v i‖ := by
      simp [mul_assoc]

/-- Bilinear maps preserve jet bounds with an order-dependent product constant. -/
theorem jetAt_bilinear_norm {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B D : ℝ} {f : Config G n → E} {g : Config G n → F}
    {V : Config G n} (L : E →L[ℝ] F →L[ℝ] W)
    (hf : JetAt r u f V B) (hg : JetAt r u g V D) :
    JetAt r u (fun v => L (f v) (g v)) V
      (‖L‖ * (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B * D)) := by
  classical
  have hB := jetAt_nonneg hf
  have hD := jetAt_nonneg hg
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
    _ ≤ ‖L‖ * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (C * B) * (C * D) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h₁ := rotation_operator_bound hf (j := i) (by omega) A hA
      have h₂ := rotation_operator_bound hg (j := m - i) (by omega) A hA
      have hp (j : ℕ) (hj : j ≤ r) : (m : ℝ) ^ j ≤ C := by
        calc
          _ ≤ ((r : ℝ) + 1) ^ j := by gcongr; exact_mod_cast (by omega : m ≤ r + 1)
          _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) hj
      have h₁' := h₁.trans (mul_le_mul_of_nonneg_right (hp i (by omega)) hB)
      have h₂' := h₂.trans (mul_le_mul_of_nonneg_right (hp (m - i) (by omega)) hD)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₁' (by positivity)) h₂'
        (norm_nonneg _) (by positivity)
    _ = ‖L‖ * (2 ^ m * C ^ 2 * B * D) := by
      simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
        Nat.cast_pow, Nat.cast_ofNat]
      ring
    _ ≤ _ := by
      have hpow : (2 : ℝ) ^ m ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hm
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (sq_nonneg C)) hB) hD) (norm_nonneg L)

/-- A bilinear map of norm at most one has a uniform order-dependent product bound. -/
theorem jetAt_bilinear {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} {n r : ℕ} {u B D : ℝ} {f : Config G n → E} {g : Config G n → F}
    {V : Config G n} (L : E →L[ℝ] F →L[ℝ] W) (hL : ‖L‖ ≤ 1)
    (hf : JetAt r u f V B) (hg : JetAt r u g V D) :
    JetAt r u (fun v => L (f v) (g v)) V
      (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B * D) := by
  have hB := jetAt_nonneg hf
  have hD := jetAt_nonneg hg
  exact jetAt_mono (jetAt_bilinear_norm L hf hg) (mul_le_of_le_one_left (by positivity) hL)

/-- Pointwise scalar products of real-valued functions preserve bounded jets. -/
theorem jetAt_mul {G : Type} {n r : ℕ} {u B D : ℝ} {f g : Config G n → ℝ}
    {V : Config G n} (hf : JetAt r u f V B) (hg : JetAt r u g V D) :
    JetAt r u (fun v => f v * g v) V (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B * D) :=
  jetAt_bilinear (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hf hg

/-- Inner products of vector-valued functions preserve bounded jets. -/
theorem jetAt_inner {G : Type} {n r : ℕ} {u B D : ℝ} {f g : Config G n → Amb n}
    {V : Config G n} (hf : JetAt r u f V B) (hg : JetAt r u g V D) :
    JetAt r u (fun v => inner ℝ (f v) (g v)) V (2 ^ r * (((r : ℝ) + 1) ^ r) ^ 2 * B * D) :=
  jetAt_bilinear (innerSL ℝ) (norm_innerSL_le ℝ) hf hg

end SigmaModel.Tools
