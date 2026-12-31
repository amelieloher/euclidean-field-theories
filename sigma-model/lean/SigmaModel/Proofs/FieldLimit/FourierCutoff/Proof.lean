module

public import SigmaModel.Proofs.FieldLimit.FourierCutoff.Profiles
public import SigmaModel.Statements.FieldLimit.PathRates
public import SigmaModel.Proofs.Bg.Paths.Fourier.Tail

/-! # FieldFourierCutoff.Stmt, L8299–L8304.
Periodize in the strong norm, weaken, truncate, and localize on the plane. -/

public section

namespace SigmaModel.FieldFourierCutoff

open Bg
open scoped SchwartzMap ENNReal

noncomputable section

private theorem fixedCutoff {n : ℕ} {K O : Set E2} (hKO : K ⊆ O) (hO : IsOpen O)
    {φ : 𝓢(E2, ℂ)} (hone : Set.EqOn φ (fun _ => 1) O)
    {u : 𝓢'(E2, EuclideanSpace ℂ (Fin n))}
    (hu : Distribution.IsVanishingOn (fun g : 𝓢(E2, ℂ) => u g) Kᶜ)
    (g : 𝓢(E2, ℂ)) :
    u (SchwartzMap.smulLeftCLM ℂ (fun x => φ x * φ x) g) = u g := by
  let f := SchwartzMap.smulLeftCLM ℂ (fun x => φ x * φ x) g - g
  have hf : tsupport f ⊆ Oᶜ := by
    apply closure_minimal _ hO.isClosed_compl
    intro x hx hxo
    apply hx
    change (SchwartzMap.smulLeftCLM ℂ (fun y => φ y * φ y) g) x - g x = 0
    have hg : (fun y : E2 => φ y * φ y).HasTemperateGrowth :=
      φ.hasTemperateGrowth.mul φ.hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply hg]
    simp [hone hxo]
  simpa [f, map_sub, sub_eq_zero] using hu f (hf.trans (Set.compl_subset_compl.mpr hKO))

private theorem weight_nonneg (ε : ℝ) (m : Mode) : 0 ≤ negativeWeight ε m := by
  unfold negativeWeight modeSq
  positivity

private theorem weight_le_one {ε : ℝ} (hε : 0 ≤ ε) (m : Mode) :
    negativeWeight ε m ≤ 1 := by
  unfold negativeWeight
  have hm : 0 ≤ modeSq m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)

private theorem weight_weaken (α ε : ℝ) (m : Mode) :
    (1 + modeSq m) ^ ((α - ε) / 2) * negativeWeight α m = negativeWeight ε m := by
  have hm : 0 ≤ modeSq m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [negativeWeight, negativeWeight, ← Real.rpow_add (by linarith : 0 < 1 + modeSq m)]
  congr 1
  ring

private theorem reconstructFull {n : ℕ} (a : E2) (l ε : ℝ) (hl : 0 < l)
    (hε : 0 ≤ ε) (φ : 𝓢(E2, ℂ)) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ fourierSquareInterior a l)
    {K O : Set E2} (hKO : K ⊆ O) (hO : IsOpen O)
    (hone : Set.EqOn φ (fun _ => 1) O)
    (S : FourierSpace n →L[ℂ] HNeg n ε)
    (hS : ∀ z (g : 𝓢(E2, ℂ)), HasSum (fun m =>
      (∫ x, φ x * squareMode a l m x * g x) • ((negativeWeight ε m)⁻¹ • z m))
      ((S z).toDistr g))
    (u : HNeg n ε) (hu : Distribution.IsVanishingOn (fun g : 𝓢(E2, ℂ) => u.toDistr g) Kᶜ)
    (z : FourierSpace n) (hz : ∀ m,
      z m = ((l ^ 2)⁻¹ * negativeWeight ε m) • u.toDistr (cutoffSquareMode a l (-m) φ hc)) :
    S z = u := by
  apply BesselPotentialSpace.ext
  apply ContinuousLinearMap.ext
  intro g
  exact (BesselLocalCompatibility.proof n a l ε hl hε φ φ hc hc hs hs S hS
    u.toDistr z hz g).trans (fixedCutoff hKO hO hone hu g)

private theorem weightedSamples {n k : ℕ} {I : Finset Mode}
    (e : Fin k ≃ I × Fin 2) (a : E2) (l : ℝ)
    (φ : 𝓢(E2, ℂ)) (hc : HasCompactSupport φ)
    (u : 𝓢'(E2, EuclideanSpace ℂ (Fin n))) (v : EuclideanSpace ℝ (Fin k × Fin n))
    (hv : ∀ i, u (modeTest a l φ hc (e i).1 (e i).2) =
      toC (WithLp.toLp 2 fun c => v (i, c))) (m : I) :
    sampleMode e v m = u (cutoffSquareMode a l (-m) φ hc) := by
  rw [← modeTest_combine a l φ hc, map_add, map_smul]
  have h0 := hv (e.symm (m, 0))
  have h1 := hv (e.symm (m, 1))
  rw [Equiv.apply_symm_apply] at h0 h1
  rw [h0, h1]
  ext c
  rw [sampleMode_apply]
  apply Complex.ext <;> simp [toC, Complex.mul_re, Complex.mul_im]

private theorem retain_apply {n : ℕ} (I : Finset Mode) (z : FourierSpace n) (m : Mode) :
    retainFourierModes n I z m = if m ∈ I then z m else 0 := by
  classical
  have heval (j : Mode) : (lp.evalCLM ℂ _ 2 j) z = z j := rfl
  simp only [retainFourierModes, sum_apply, ContinuousLinearMap.comp_apply,
    heval, lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply,
    lp.coeFn_single, Finset.sum_pi_single]

private theorem sampleReconstruction {n k : ℕ} {I : Finset Mode}
    (e : Fin k ≃ I × Fin 2) (a : E2) (l : ℝ)
    (φ : 𝓢(E2, ℂ)) (hc : HasCompactSupport φ)
    (u : 𝓢'(E2, EuclideanSpace ℂ (Fin n))) (v : EuclideanSpace ℝ (Fin k × Fin n))
    (hv : ∀ i, u (modeTest a l φ hc (e i).1 (e i).2) =
      toC (WithLp.toLp 2 fun c => v (i, c)))
    (w : Mode → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ m, |w m| ≤ D)
    (z : FourierSpace n) (hz : ∀ m, z m = w m • u (cutoffSquareMode a l (-m) φ hc)) :
    reconstruction e w hD hw v = retainFourierModes n I z := by
  classical
  apply Subtype.ext
  funext m
  change reconstruction e w hD hw v m = retainFourierModes n I z m
  rw [reconstruction_apply, retain_apply]
  by_cases hm : m ∈ I
  · rw [dite_eq_left hm, ite_eq_left hm, weightedSamples e a l φ hc u v hv, hz]
  · rw [dite_eq_right hm, ite_eq_right hm]

private theorem fourierCutoff : FieldFourierCutoff.Stmt := by
  classical
  intro n α ε T hα hαε _ χ hχ hcχ
  have hε : 0 ≤ ε := hα.le.trans hαε
  obtain ⟨a, l, A, φ, O, hl, hA, hc, hs, hφ, hO, hKO, hone, hAf⟩ :=
    auxiliaryCutoff χ hcχ
  obtain ⟨R, hR⟩ := BesselPeriodize.proof n a l α hl hα.le φ hc hs
  obtain ⟨S, hS⟩ := BesselLocalize.proof n a l ε hl hε φ hc hs
  obtain ⟨C₁, hC₁, hcount⟩ := CutoffFourierModes.proof.1
  obtain ⟨C₂, hC₂, hprofiles⟩ := profileFamily a l A hl χ hχ hcχ hAf φ hc hφ
  let D : ℝ := (l ^ 2)⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let w : Mode → ℝ := fun m => D * negativeWeight ε m
  have hw : ∀ m, |w m| ≤ D := by
    intro m
    rw [abs_of_nonneg (mul_nonneg hD (weight_nonneg ε m))]
    exact mul_le_of_le_one_right hD (weight_le_one hε m)
  let C : ℝ := 1 + 2 * C₁ + C₂ + ‖S‖ * D + ‖S‖ * ‖R‖
  have hC : 1 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (norm_nonneg S) hD, mul_nonneg (norm_nonneg S) (norm_nonneg R)]
  have hcCount : 2 * C₁ ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (norm_nonneg S) hD, mul_nonneg (norm_nonneg S) (norm_nonneg R)]
  have hcProf : C₂ ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (norm_nonneg S) hD, mul_nonneg (norm_nonneg S) (norm_nonneg R)]
  have hcOp : ‖S‖ * D ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (norm_nonneg S) (norm_nonneg R)]
  have hcTail : ‖S‖ * ‖R‖ ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (norm_nonneg S) hD]
  refine ⟨C, A, hC, hA, ?_⟩
  intro Λ hΛ
  obtain ⟨I, hI, hcard⟩ := hcount Λ hΛ
  obtain ⟨J, _, hJ, htail⟩ := FourierTail.proof n α ε Λ hαε hΛ
  let k := Fintype.card (I × Fin 2)
  let e : Fin k ≃ I × Fin 2 := (Fintype.equivFin _).symm
  have hkEq : k = I.card * 2 := by simp [k, Fintype.card_prod]
  have hk : 1 ≤ k := by
    have hz : (0 : Mode) ∈ I := (hI 0).mpr (by simp [modeSq, sq_nonneg])
    have hpos := Finset.card_pos.mpr ⟨0, hz⟩
    omega
  let g := fun i : Fin k => modeTest a l φ hc (e i).1 (e i).2
  let f := fun i x => χ x * (g i x).re
  obtain ⟨hprof, hfg⟩ := hprofiles Λ hΛ I (fun m hm => (hI m).mp hm) k hk e
  let Q : EuclideanSpace ℝ (Fin k × Fin n) →L[ℝ] HNeg n ε :=
    (S.restrictScalars ℝ).comp (reconstruction e w hD hw)
  let L : ProfilePath n k T →L[ℝ] PathSpace n ε T :=
    Q.compLeftContinuous ℝ (Set.Icc (0 : ℝ) T)
  have hQ (v : EuclideanSpace ℝ (Fin k × Fin n)) : ‖Q v‖ ≤ C * ‖v‖ := by
    change ‖S (reconstruction e w hD hw v)‖ ≤ _
    calc
      _ ≤ ‖S‖ * ‖reconstruction e w hD hw v‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (D * ‖v‖) := by
        gcongr
        exact ((reconstruction e w hD hw).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (reconstruction_norm e w hD hw) (norm_nonneg v))
      _ ≤ _ := by rw [← mul_assoc]; gcongr
  have hL : ‖L‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
    intro V
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖Q (V t)‖ ≤ C * ‖V‖
    exact (hQ _).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm V t)
      (by linarith))
  refine ⟨k, f, L, ?_, ?_, hL, g, hfg, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hprof
    refine ⟨h1, ?_, h3, h4, fun i j hj x => (h5 i j hj x).trans ?_⟩
    · exact h2.trans (mul_le_mul_of_nonneg_right hcProf (by positivity))
    · exact mul_le_mul_of_nonneg_right hcProf (by positivity)
  · rw [hkEq, Nat.cast_mul, Nat.cast_ofNat]
    calc
      (I.card : ℝ) * 2 ≤ (C₁ * Λ ^ 2) * 2 := by gcongr
      _ = (2 * C₁) * Λ ^ 2 := by ring
      _ ≤ C * Λ ^ 2 := by gcongr
  · intro X X' V hX heq hV
    have hΛr : 0 ≤ Λ ^ (α - ε) := Real.rpow_nonneg (by linarith) _
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    let z := R (X' t)
    have hz (m : Mode) : J z m = w m • (X t).toDistr (cutoffSquareMode a l (-m) φ hc) := by
      rw [hJ, hR, ← heq, smul_smul]
      change _ = ((l ^ 2)⁻¹ * negativeWeight ε m) • _
      rw [mul_left_comm, weight_weaken]
    have hfull : S (J z) = X t :=
      reconstructFull a l ε hl hε φ hc hs hKO hO hone S hS (X t) (hX t) (J z) hz
    have hfinite : reconstruction e w hD hw (V t) = retainFourierModes n I (J z) :=
      sampleReconstruction e a l φ hc (X t).toDistr (V t) (hV t) w hD hw (J z) hz
    change ‖X t - S (reconstruction e w hD hw (V t))‖ ≤ _
    rw [hfinite, ← hfull, ← map_sub]
    calc
      _ ≤ ‖S‖ * ‖J z - retainFourierModes n I (J z)‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (Λ ^ (α - ε) * ‖z‖) := by gcongr; exact htail I hI z
      _ ≤ ‖S‖ * (Λ ^ (α - ε) * (‖R‖ * ‖X' t‖)) := by
        gcongr
        exact R.le_opNorm _
      _ = (‖S‖ * ‖R‖) * Λ ^ (α - ε) * ‖X' t‖ := by ring
      _ ≤ C * Λ ^ (α - ε) * ‖X'‖ := by
        gcongr
        exact ContinuousMap.norm_coe_le_norm X' t

end

end SigmaModel.FieldFourierCutoff

namespace SigmaModel

theorem FieldFourierCutoff.proof : FieldFourierCutoff.Stmt :=
  FieldFourierCutoff.fourierCutoff

end SigmaModel
