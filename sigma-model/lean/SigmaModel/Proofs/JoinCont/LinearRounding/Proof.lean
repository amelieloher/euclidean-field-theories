module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import SigmaModel.Proofs.Geom.Energy.Anisotropic
public import SigmaModel.Proofs.JoinCont.LinearRounding.OrthonormalCalculus
public import SigmaModel.Proofs.JoinCont.LinearRounding.SingularFrames
public import SigmaModel.Statements.JoinCont.LinearCut

/-! `JoinContLinearRounding`, P2:L4146–4152 and C4.
The smooth deformation keeps the mean stretch fixed and reduces the difference. -/

public section

namespace SigmaModel

noncomputable section

namespace JoinContLinearRounding

private abbrev uncut (A : E2 ≃L[ℝ] E2) := insertionProfile (fun _ => 1) 1 1 A

private theorem uncut_energy_eq (A : E2 ≃L[ℝ] E2)
    (b c : OrthonormalBasis (Fin 2) ℝ E2) (s : Fin 2 → ℝ)
    (hs : ∀ i, 0 < s i) (h : ∀ i, A (b i) = s i • c i) :
    insertionEnergy (uncut A) = 2 * Real.pi * (s 0 ^ 2 + s 1 ^ 2) / (s 0 * s 1) := by
  let T := A.toLinearEquiv.toLinearMap
  have hd : |T.det| = s 0 * s 1 := by
    rw [← T.normDet_eq_abs_det, T.normDet_eq_norm_det_toMatrix b c,
      toMatrix_eq_diagonal_of_apply_basis b.toBasis c.toBasis T s h,
      Matrix.det_diagonal, Fin.prod_univ_two, Real.norm_of_nonneg (mul_nonneg (hs 0).le (hs 1).le)]
  have hn :=
    sum_norm_sq_eq_of_orthonormalBases (EuclideanSpace.basisFun (Fin 2) ℝ) b T
  have hnorm (i : Fin 2) : ‖T (b i)‖ = s i := by
    change ‖A (b i)‖ = s i
    rw [h, norm_smul, c.norm_eq_one, mul_one, Real.norm_of_nonneg (hs i).le]
  simp only [EuclideanSpace.basisFun_apply, hnorm, Fin.sum_univ_two] at hn
  have he := (InsertionAnisotropicEnergy.proof A 1 one_pos).2.2
  change insertionEnergy (uncut A) =
    2 * Real.pi * (∑ i : Fin 2, ‖T (EuclideanSpace.single i 1)‖ ^ 2) / |T.det| at he
  rw [he, hd, Fin.sum_univ_two, hn]

private theorem norm_bounds (T : E2 →L[ℝ] E2) (b c : OrthonormalBasis (Fin 2) ℝ E2)
    (s : Fin 2 → ℝ) (h : ∀ i, T (b i) = s i • c i)
    {K : ℝ} (hK : 0 < K) (hs : ∀ i, 1 / K ≤ s i ∧ s i ≤ K) (x : E2) :
    (1 / K) * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ K * ‖x‖ := by
  have hl : 0 < 1 / K := one_div_pos.mpr hK
  have hn := norm_sq_of_apply_orthonormalBasis b c T.toLinearMap s h x
  change ‖T x‖ ^ 2 = ∑ i, ‖s i‖ ^ 2 * ‖b.repr x i‖ ^ 2 at hn
  have hw (a : ℝ) : (a * ‖x‖) ^ 2 = ∑ i, a ^ 2 * ‖b.repr x i‖ ^ 2 := by
    rw [mul_pow, ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have hnorm (i : Fin 2) : ‖s i‖ = s i := Real.norm_of_nonneg (hl.le.trans (hs i).1)
  simp only [hnorm] at hn
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hw, hn]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ hl.le (hl.le.trans (hs i).1)).2 (hs i).1) (sq_nonneg _)
  · refine le_of_sq_le_sq ?_ (mul_nonneg hK.le (norm_nonneg _))
    rw [hw, hn]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (hl.le.trans (hs i).1) hK.le).2 (hs i).2) (sq_nonneg _)

private def equivOfNormLower (F : E2 →L[ℝ] E2) {l : ℝ} (hl : 0 < l)
    (hF : ∀ x, l * ‖x‖ ≤ ‖F x‖) : E2 ≃L[ℝ] E2 := by
  have hinj : Function.Injective F.toLinearMap :=
    (injective_iff_map_eq_zero F.toLinearMap).2 fun x hx => by
      change F x = 0 at hx
      have h := hF x
      rw [hx, norm_zero] at h
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hl)
  exact (LinearEquiv.ofBijective F.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv

private theorem distortion_le {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    let k := (a + b) / 2
    let x := (1 - θ) * a + θ * k
    let y := (1 - θ) * b + θ * k
    (x ^ 2 + y ^ 2) / (x * y) ≤ (a ^ 2 + b ^ 2) / (a * b) := by
  dsimp only
  set x := (1 - θ) * a + θ * ((a + b) / 2)
  set y := (1 - θ) * b + θ * ((a + b) / 2)
  have hθ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ₁
  have hk : min a b ≤ (a + b) / 2 := by linarith [min_le_left a b, min_le_right a b]
  have hx : min a b ≤ x := by
    dsimp [x]
    linarith [mul_le_mul_of_nonneg_left (min_le_left a b) hθ,
      mul_le_mul_of_nonneg_left hk hθ₀]
  have hy : min a b ≤ y := by
    dsimp [y]
    linarith [mul_le_mul_of_nonneg_left (min_le_right a b) hθ,
      mul_le_mul_of_nonneg_left hk hθ₀]
  have hp : a * b ≤ x * y := by
    have hid : 4 * (x * y - a * b) = θ * (2 - θ) * (a - b) ^ 2 := by
      dsimp [x, y]
      ring
    have hnonneg : 0 ≤ θ * (2 - θ) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg hθ₀ (by linarith)) (sq_nonneg _)
    linarith
  have hs : x + y = a + b := by
    dsimp [x, y]
    ring
  apply (div_le_div_iff₀ (mul_pos ((lt_min ha hb).trans_le hx) ((lt_min ha hb).trans_le hy))
    (mul_pos ha hb)).2
  calc
    (x ^ 2 + y ^ 2) * (a * b) = (x + y) ^ 2 * (a * b) - 2 * (x * y) * (a * b) := by ring
    _ ≤ (a + b) ^ 2 * (x * y) - 2 * (x * y) * (a * b) := by
      rw [hs]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) _
    _ = (a ^ 2 + b ^ 2) * (x * y) := by ring

private theorem stretch_bounds {K : ℝ} (hK : 0 < K) (A : E2 ≃L[ℝ] E2)
    (hA : ‖A.toContinuousLinearMap‖ ≤ K) (hAi : ‖A.symm.toContinuousLinearMap‖ ≤ K)
    (b c : OrthonormalBasis (Fin 2) ℝ E2) (s : Fin 2 → ℝ)
    (hs : ∀ i, 0 < s i) (h : ∀ i, A (b i) = s i • c i) (i : Fin 2) :
    1 / K ≤ s i ∧ s i ≤ K := by
  have hnorm : ‖A (b i)‖ = s i := by
    rw [h, norm_smul, c.norm_eq_one, mul_one, Real.norm_of_nonneg (hs i).le]
  have hf := A.toContinuousLinearMap.le_opNorm (b i)
  have hi := A.symm.toContinuousLinearMap.le_opNorm (A (b i))
  change ‖A (b i)‖ ≤ ‖A.toContinuousLinearMap‖ * ‖b i‖ at hf
  change ‖A.symm (A (b i))‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A (b i)‖ at hi
  rw [ContinuousLinearEquiv.symm_apply_apply, b.norm_eq_one, hnorm] at hi
  rw [hnorm, b.norm_eq_one, mul_one] at hf
  exact ⟨(div_le_iff₀ hK).2 (hi.trans (mul_le_mul_of_nonneg_right hAi (hs i).le)
    |>.trans_eq (mul_comm _ _)), hf.trans hA⟩

end JoinContLinearRounding

open JoinContLinearRounding in
theorem JoinContLinearRounding.proof : JoinContLinearRounding.Stmt := by
  intro K hK A hA hAi
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hl : 0 < 1 / K := one_div_pos.mpr hKp
  obtain ⟨b, O, s, hs, hdiag⟩ := exists_singularFrame
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
    A.toLinearEquiv.toLinearMap A.injective
  let c := b.map O
  have hAc (i : Fin 2) : A (b i) = s i • c i := hdiag i
  have hsK := stretch_bounds hKp A hA hAi b c s hs hAc
  let k := (s 0 + s 1) / 2
  have hk₀ : 1 / K ≤ k := by dsimp [k]; linarith [(hsK 0).1, (hsK 1).1]
  have hk₁ : k ≤ K := by dsimp [k]; linarith [(hsK 0).2, (hsK 1).2]
  let θ := Real.smoothTransition
  let d (t : ℝ) (i : Fin 2) := (1 - θ t) * s i + θ t * k
  let F (t : ℝ) := (1 - θ t) • A.toContinuousLinearMap +
    (θ t * k) • O.toContinuousLinearEquiv.toContinuousLinearMap
  have hFd (t : ℝ) (i : Fin 2) : F t (b i) = d t i • c i := by
    simp [F, d, hAc, c, smul_smul, add_smul]
  have hdK (t : ℝ) (i : Fin 2) : 1 / K ≤ d t i ∧ d t i ≤ K := by
    have ht₀ : 0 ≤ θ t := Real.smoothTransition.nonneg _
    have ht₁ : 0 ≤ 1 - θ t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    dsimp [d]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (hsK i).1 ht₁, mul_le_mul_of_nonneg_left hk₀ ht₀]
    · linarith only [mul_le_mul_of_nonneg_left (hsK i).2 ht₁, mul_le_mul_of_nonneg_left hk₁ ht₀]
  have hF (t : ℝ) (x : E2) := norm_bounds (F t) b c (d t) (hFd t) hKp (hdK t) x
  let B (t : ℝ) := equivOfNormLower (F t) hl (fun x => (hF t x).1)
  have hB (t : ℝ) : (B t).toContinuousLinearMap = F t := rfl
  refine ⟨(InsertionAnisotropicEnergy.proof A 1 one_pos).2.1, k, O, B, hk₀, hk₁, ?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearEquiv.ext
    funext x
    change F 0 x = A x
    simp [F, θ, Real.smoothTransition.zero_of_nonpos le_rfl]
  · rw [hB]
    apply ContinuousLinearMap.ext
    intro x
    simp [F, θ, Real.smoothTransition.one_of_one_le le_rfl]
  · simp only [hB]
    exact ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      ((Real.smoothTransition.contDiff.mul contDiff_const).smul contDiff_const)
  · intro t
    refine ⟨?_, ?_, (InsertionAnisotropicEnergy.proof (B t) 1 one_pos).2.1, ?_⟩
    · rw [hB]
      exact (F t).opNorm_le_bound hKp.le fun x => (hF t x).2
    · apply (B t).symm.toContinuousLinearMap.opNorm_le_bound hKp.le
      intro y
      have hlow := (hF t ((B t).symm y)).1
      rw [← hB t] at hlow
      change (1 / K) * ‖(B t).symm y‖ ≤ ‖(B t) ((B t).symm y)‖ at hlow
      rw [ContinuousLinearEquiv.apply_symm_apply, one_div, inv_mul_eq_div] at hlow
      exact ((div_le_iff₀ hKp).1 hlow).trans_eq (mul_comm _ _)
    · have hd (i : Fin 2) := hl.trans_le (hdK t i).1
      have hBd (i : Fin 2) : B t (b i) = d t i • c i := hFd t i
      rw [uncut_energy_eq (B t) b c (d t) hd hBd, uncut_energy_eq A b c s hs hAc]
      simp only [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (distortion_le (hs 0) (hs 1) (Real.smoothTransition.nonneg t)
          (Real.smoothTransition.le_one t)) (by positivity)

end

end SigmaModel
