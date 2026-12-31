module

public import SigmaModel.Statements.Exp.Weights
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Rotation directions in SelectionIntegralBase, L1538–L1544 and L1675. -/

public section

namespace SigmaModel.IntegralBase

open Filter Set
open scoped Matrix

/-- The linear map combining parameters attached to the same rotation. -/
noncomputable def combine {j k : ℕ} (a : Fin k → Fin j) :
    (Fin k → ℝ) →L[ℝ] (Fin j → ℝ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (Pi.single (a i) 1)

theorem combine_single {j k : ℕ} (a : Fin k → Fin j) (i : Fin k) :
    combine a (Pi.single i 1) = Pi.single (a i) 1 := by
  classical
  simp only [combine, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply]
  simp [Finset.sum_ite_eq']

theorem combine_rotate {j k n : ℕ} {G : Type} (a : Fin k → Fin j)
    (A : Fin j → G → Skew n) (z : Fin k → ℝ) (V : Config G n) :
    rotateSpins A (combine a z) V = rotateSpins (A ∘ a) z V := by
  classical
  funext x
  unfold rotateSpins
  congr 1
  simp only [combine, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.single_apply, ite_smul]

theorem iterated_comp_linear {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r k : ℕ} {f : E → W} (hf : ContDiffAt ℝ r f 0) (hk : k ≤ r) (L : F →L[ℝ] E) :
    iteratedFDeriv ℝ k (f ∘ L) 0 =
      (iteratedFDeriv ℝ k f 0).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (r : WithTop ℕ∞)) le_rfl (by simp)
  obtain ⟨u, hu, huo, hxu⟩ := mem_nhds_iff.mp hs
  have hL0 : L (0 : F) ∈ u := by simpa using hxu
  have hk' : (k : WithTop ℕ∞) ≤ r := by exact_mod_cast hk
  have hpre := huo.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (hfs.mono hu) huo.uniqueDiffOn
    hpre.uniqueDiffOn hL0 hk'
  rw [iteratedFDerivWithin_of_isOpen k hpre hL0,
    iteratedFDerivWithin_of_isOpen k huo hL0, map_zero] at h
  exact h

theorem norm_map_le_of_basis {k j : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin j → ℝ) W) {N : ℝ}
    (hN : 0 ≤ N) (h : ∀ a : Fin k → Fin j, ‖D (fun i => Pi.single (a i) 1)‖ ≤ N) :
    ‖D‖ ≤ N * (j : ℝ) ^ k := by
  classical
  apply D.opNorm_le_bound (by positivity)
  intro v
  have hv (i : Fin k) : v i = ∑ l : Fin j, v i l • Pi.single l (1 : ℝ) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have he : D v = ∑ a : Fin k → Fin j, (∏ i, v i (a i)) • D (fun i => Pi.single (a i) 1) := by
    conv_lhs => rw [show v = fun i => ∑ l : Fin j, v i l • Pi.single l (1 : ℝ) from funext hv]
    rw [D.map_sum_finset]
    simp only [Fintype.piFinset_univ, D.map_smul_univ]
  rw [he]
  calc
    _ ≤ ∑ a : Fin k → Fin j, ‖(∏ i, v i (a i)) • D (fun i => Pi.single (a i) 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a : Fin k → Fin j, (∏ i, ‖v i‖) * N := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, norm_prod]
      exact mul_le_mul
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm _ _))
        (h a) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by simp [Nat.cast_pow, nsmul_eq_mul]; ring

/-- A mixed rotation bound gives an operator-norm derivative bound on a family of j parameters.
There is only a power of j, independent of the number of spin sites. -/
theorem jetAt_opNorm {W G : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n r j : ℕ} {u N : ℝ} {f : Config G n → W} {V : Config G n}
    (h : JetAt r u f V N) (A : Fin j → G → Skew n)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖)
    (k : ℕ) (hk : k ≤ r) :
    ‖iteratedFDeriv ℝ k (fun z => f (rotateSpins A z V)) 0‖ ≤ N * (j : ℝ) ^ k := by
  have hN := (norm_nonneg _).trans (h.2 0 (Nat.zero_le r) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i))
  apply norm_map_le_of_basis _ hN
  intro a
  have he := iterated_comp_linear (h.1 j A) hk (combine a)
  have he' := congrArg (fun d : ContinuousMultilinearMap ℝ
    (fun _ : Fin k => Fin k → ℝ) W => d (fun i => Pi.single i 1)) he
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, combine_single] at he'
  change iteratedFDeriv ℝ k (fun z => f (rotateSpins A (combine a z) V)) 0
    (fun i => Pi.single i 1) = _ at he'
  simp only [combine_rotate] at he'
  rw [← he']
  exact h.2 k hk (A ∘ a) (fun i => hA (a i))

/-- Rescale directions on the finite set of sites read by a function. -/
theorem anchored_bound {𝕜 : Type} [RCLike 𝕜] {G : Type} [AddCommGroup G] {n r : ℕ}
    (T : Periods G) (u : ℝ) (o : G) (S : Finset G) (E : Finset (EdgeOf G))
    (f : Config G n → 𝕜) (N D : ℝ) (hu : 0 ≤ u) (hN : 0 ≤ N) (hD : 1 ≤ D)
    (hLocal : DependsOn f (S : Set G))
    (hDist : ∀ x ∈ S, (1 + (T.graphDist x o : ℝ)) ^ 8 ≤ D)
    (hJet : ∀ V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) → JetAt r u f V N) :
    T.JetLe r u o E f ((r + 1 : ℕ) * N * D ^ r) := by
  classical
  refine ⟨fun _ => N * D ^ r, ?_, ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  intro m hm V hV A hA
  let A' : Fin m → G → Skew n := fun i x => if x ∈ S then D⁻¹ • A i x else 0
  have h0 : 0 < D := by linarith
  have hA' i x v : ‖Matrix.toEuclideanLin (A' i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * ‖v‖ := by
    by_cases hx : x ∈ S
    · simp only [A', ite_eq_left hx, Submodule.coe_smul, map_smul, LinearMap.smul_apply,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h0.le)]
      calc
        _ ≤ D⁻¹ * (u * (1 + (T.graphDist x o : ℝ)) ^ 8 * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hA i x v) (inv_nonneg.mpr h0.le)
        _ ≤ D⁻¹ * (u * D * ‖v‖) := by gcongr; exact hDist x hx
        _ = _ := by field_simp
    · simp [A', hx, mul_nonneg hu (norm_nonneg v)]
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := D • ContinuousLinearMap.id ℝ _
  have hf : (fun z => f (rotateSpins A z V)) =
      (fun z => f (rotateSpins A' z V)) ∘ L := by
    funext z
    apply hLocal
    intro x hx
    change x ∈ S at hx
    unfold rotateSpins
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [L, A', hx, smul_smul, show D * z i * D⁻¹ = z i by field_simp]
  have hJ := hJet V hV
  rw [hf, iterated_comp_linear (hJ.1 m A') hm L]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    smul_apply, ContinuousLinearMap.id_apply]
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_smul, Real.norm_of_nonneg (pow_nonneg h0.le _)]
  calc
    _ ≤ D ^ m * N := mul_le_mul_of_nonneg_left (hJ.2 m hm A' hA') (pow_nonneg h0.le _)
    _ ≤ N * D ^ r := by rw [mul_comm]; gcongr

end SigmaModel.IntegralBase



