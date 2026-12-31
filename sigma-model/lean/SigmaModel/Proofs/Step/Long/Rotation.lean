module

public import SigmaModel.Proofs.Tools.SpinJet.Bilinear
public import SigmaModel.Proofs.Obs.Jets.InverseJet
public import SigmaModel.Proofs.Tools.JetLe.Transport

/-! Weighted rotation pullbacks for MovedLong (L1873–L1878). -/

public section

namespace SigmaModel.MovedLongAux

open ContinuousLinearMap ObsJets
open scoped Matrix

/-- Convert mixed rotation bounds with a site-dependent weight to operator norms. -/
theorem rotation_operator {G W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n r m : ℕ} {f : Config G n → W} {V : Config G n} (w : G → ℝ) (B : ℝ)
    (hB : 0 ≤ B)
    (hb : ∀ j ≤ r, ∀ A : Fin j → G → Skew n,
      (∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
        w y * ‖v‖) →
      ‖iteratedFDeriv ℝ j (fun z => f (rotateSpins A z V)) 0
        (fun i => Pi.single i 1)‖ ≤ B)
    (A : Fin m → G → Skew n)
    (hs : ContDiffAt ℝ r (fun z => f (rotateSpins A z V)) 0)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      w y * ‖v‖) :
    ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun z => f (rotateSpins A z V)) 0‖ ≤
      (m : ℝ) ^ j * B := by
  classical
  intro j hj
  let F := fun z : Fin m → ℝ => f (rotateSpins A z V)
  let T := iteratedFDeriv ℝ j F 0
  have hmix (a : Fin j → Fin m) : ‖T (fun i => Pi.single (a i) 1)‖ ≤ B := by
    let L : (Fin j → ℝ) →L[ℝ] (Fin m → ℝ) :=
      ∑ i, (ContinuousLinearMap.proj i).smulRight (Pi.single (a i) (1 : ℝ))
    have hcomp : F ∘ L = fun z => f (rotateSpins (fun i => A (a i)) z V) := by
      funext z
      apply congrArg f
      unfold rotateSpins
      funext x
      congr 1
      simp only [L, sum_apply, smulRight_apply, proj_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp [Pi.single_apply, ite_smul]
    have hL (i : Fin j) : L (Pi.single i 1) = Pi.single (a i) 1 := by
      simp [L, sum_apply, Pi.single_apply, ite_smul]
    have hder := iterated_linear_precomp L (f := F) (j := j) (x := 0)
      (by simpa only [map_zero] using hs.of_le (by exact_mod_cast hj))
    have h := hb j hj (fun i => A (a i)) (fun i => hA (a i))
    rw [← hcomp, hder, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply] at h
    simpa only [hL, T] using h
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
      intro a _
      rw [T.map_smul_univ, norm_smul, norm_prod, mul_comm B]
      apply mul_le_mul
      · gcongr with i
        exact norm_le_pi_norm (v i) (a i)
      · exact hmix a
      · exact norm_nonneg _
      · positivity
    _ = (m : ℝ) ^ j * B * ∏ i, ‖v i‖ := by simp [mul_assoc]

/-- A polynomial jet about one site gives an operator derivative estimate about any anchor.
The change of anchor is charged once per differentiation. -/
theorem polynomial_operator {G : Type} [AddCommGroup G] {n r m : ℕ}
    (T : Periods G) (x o : G) {u B : ℝ} (hu : 0 ≤ u)
    {f : Config G n → Amb n} {V : Config G n}
    (h : PolynomialJetAt T x r u f V B) (A : Fin m → G → Skew n)
    (hA : ∀ i y v, ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u * (1 + (T.graphDist y o : ℝ)) ^ 8 * ‖v‖) :
    ContDiffAt ℝ r (fun z => f (rotateSpins A z V)) 0 ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun z => f (rotateSpins A z V)) 0‖ ≤
        (m * (1 + (T.graphDist x o : ℝ)) ^ 8) ^ j * B := by
  let K := (1 + (T.graphDist x o : ℝ)) ^ 8
  have hK : 0 < K := by dsimp [K]; positivity
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.2.2 0 (Nat.zero_le _) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i))
  have hsA (i y v) : ‖Matrix.toEuclideanLin (A i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      K * (u * (1 + (T.graphDist y x : ℝ)) ^ 8) * ‖v‖ :=
    (hA i y v).trans (mul_le_mul_of_nonneg_right
      (Tools.jetLe_anchor_weight T u hu y x o) (norm_nonneg _))
  let D : Fin m → G → Skew n := fun i y => K⁻¹ • A i y
  have hD (i y v) : ‖Matrix.toEuclideanLin (D i y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      (u * (1 + (T.graphDist y x : ℝ)) ^ 8) * ‖v‖ := by
    simp only [D, Submodule.coe_smul, map_smul, LinearMap.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK)]
    refine (mul_le_mul_of_nonneg_left (hsA i y v) (inv_nonneg.mpr hK.le)).trans_eq ?_
    field_simp
  have hs := h.1 m D ⟨u, 8, hD⟩
  have he : (fun z => f (rotateSpins A z V)) =
      fun z => f (rotateSpins D (K • z) V) := by
    funext z
    rw [← ExpLogTuples.rotate_scale]
    have heq : (fun i y => K • D i y) = A := by
      funext i y
      simp [D, smul_smul, hK.ne']
    rw [heq]
  have hsm : ContDiffAt ℝ r (fun z => f (rotateSpins A z V)) 0 := by
    rw [he]
    exact (show ContDiffAt ℝ r (fun z => f (rotateSpins D z V)) (K • 0) by simpa using hs).comp
      0 (contDiffAt_id.const_smul K)
  refine ⟨hsm, fun j hj => ?_⟩
  have hd := rotation_operator (fun y => u * (1 + (T.graphDist y x : ℝ)) ^ 8)
    B hB h.2.2 D hs hD
  rw [he]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  rw [iterated_smul_precomp K (hs.of_le (by exact_mod_cast hj)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hK.le _)]
  refine (mul_le_mul_of_nonneg_left ((iteratedFDeriv ℝ j
    (fun z => f (rotateSpins D z V)) 0).le_opNorm v) (by positivity)).trans ?_
  calc
    _ ≤ K ^ j * ((m : ℝ) ^ j * B * ∏ i, ‖v i‖) := by
      gcongr
      exact hd j hj
    _ = _ := by rw [mul_pow]; ring

end SigmaModel.MovedLongAux

