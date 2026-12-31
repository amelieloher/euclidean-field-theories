module

public import SigmaModel.Proofs.Exp.TransferBound.MovingLaw
public import SigmaModel.Proofs.Exp.TransferBound.Frames
public import SigmaModel.Proofs.Exp.TransferBound.Sampling

/-!
# Local moving marginal and spin readout (DensityTransferBound, L1487–L1491)
-/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates MeasureTheory Matrix Bg Classical ObsJets
open scoped Matrix

noncomputable section

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
  (B : Finset G') (μ : Finset (Mark G G'))
  (η : Config (X.fixed B μ) n) (I₀ I : Finset G) (V : Config G' n)
  {j : ℕ} (A : Fin j → G' → Skew n)

open Classical in
@[expose] def heldSites : Finset I := Finset.univ.filter fun i => (i : G) ∈ I₀

@[expose] def stepPoles : I → Sph n := fun i => X.parent V i

@[expose] def stepFrames (z : Fin j → ℝ) (i : I) : Amb n ≃ₗᵢ[ℝ] Amb n :=
  frameRotation A z (X.T.blockOf X.g X.T' i)

@[expose] def stepMean (z : Fin j → ℝ) (i : I) : Amb n :=
  let V' := rotateSpins A z V
  X.mu ⟨B, μ, V', X.withFixed B μ V' η⟩ i

theorem stepFrames_zero (i : I) :
    stepFrames X I A 0 i = LinearIsometryEquiv.refl ℝ (Amb n) := by
  ext1 v
  exact frameRotation_zero A _ v

theorem stepPoles_rotated (z : Fin j → ℝ) (i : I) :
    rotatedSphere (stepFrames X I A z i) (stepPoles X I V i) =
      X.parent (rotateSpins A z V) i := by
  apply Subtype.ext
  exact frameRotation_spin A z V _

theorem stepMean_tangent (z : Fin j → ℝ) (i : I) :
    inner ℝ (stepFrames X I A z i (stepPoles X I V i : Amb n))
      (stepMean X B μ η I V A z i) = 0 := by
  have hp := congrArg Subtype.val (stepPoles_rotated X I V A z i)
  rw [show stepFrames X I A z i (stepPoles X I V i : Amb n) =
    (X.parent (rotateSpins A z V) i : Amb n) from hp]
  unfold stepMean StepOn.mu
  dsimp only
  split
  · rw [tangentMean, inner_neg_right]
    exact neg_eq_zero.mpr (spin_inner_tangent _ ⟨_, tang_mem _ _⟩)
  · simp

open Classical in
/-- In the moving marginal only the fixed values and sites of I are needed. -/
@[expose] def stepTest (Ψ : Config G' n → Config G n → 𝕜)
    (z : Fin j → ℝ) (q : Config I n) : 𝕜 :=
  Ψ (rotateSpins A z V) (restrictedInput X B μ I (rotateSpins A z V) η q)

theorem stepTest_measurable (Ψ : Config G' n → Config G n → 𝕜)
    (hΨ : Measurable (fun p : Config G' n × Config G n => Ψ p.1 p.2))
    (z : Fin j → ℝ) : Measurable (stepTest X B μ η I V A Ψ z) := by
  classical
  apply hΨ.comp (measurable_const.prodMk ?_)
  apply Measurable.of_eval
  intro x
  change Measurable (fun q : Config I n => restrictedInput X B μ I (rotateSpins A z V) η q x)
  by_cases hx : x ∈ I
  · simp only [restrictedInput, dite_eq_left hx]
    exact measurable_pi_apply (⟨x,hx⟩ : I)
  · simp [restrictedInput, hx]

theorem stepTest_cap (Ψ : Config G' n → Config G n → 𝕜)
    (_hI : I₀ ⊆ I) (hcap : ∀ V' q, Ψ V' q ≠ 0 →
      ∀ x ∈ I₀, X.turnSq V' q x ≤ (3 * X.Kc * X.u) ^ 2)
    (hu : 0 ≤ 3 * X.Kc * X.u) (hsmall : 3 * X.Kc * X.u ≤ 1 / 8) :
    ∀ z q, stepTest X B μ η I V A Ψ z q ≠ 0 →
      ∀ i ∈ heldSites I₀ I, ‖(q i : Amb n) -
        stepFrames X I A z i (stepPoles X I V i : Amb n)‖ ≤ 1 / 8 := by
  classical
  intro z q hq i hi
  have hi' : (i : G) ∈ I₀ := (Finset.mem_filter.mp hi).2
  have h := hcap _ _ hq i hi'
  rw [StepOn.turnSq, restrictedInput, dite_eq_left i.property] at h
  have hp := congrArg Subtype.val (stepPoles_rotated X I V A z i)
  rw [← hp] at h
  exact ((sq_le_sq₀ (norm_nonneg _) hu).mp h).trans hsmall

/-- The fixed-coordinate test equals the original rotation test on its finite read set. -/
theorem stepTest_held (Ψ : Config G' n → Config G n → 𝕜)
    (hI : I ⊆ X.free B μ)
    (hdep : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G))
    (z : Fin j → ℝ) (v : I → Amb n) :
    stepTest X B μ η I V A Ψ z
      (heldRead (stepPoles X I V) (heldSites I₀ I) (stepFrames X I A z) v) =
      Ψ (rotateSpins A z V) (X.moveInput (I₀ ∪ X.fixed B μ) A z
        (restrictedInput X B μ I V η (fun i => chartSpin (stepPoles X I V i) (v i)))) := by
  classical
  apply hdep
  intro x hx
  change x ∈ I ∪ X.fixed B μ at hx
  by_cases hi : x ∈ I
  · have hd : x ∉ X.fixed B μ := fun h =>
      Finset.disjoint_left.mp (fixed_free_disjoint X B μ) h (hI hi)
    by_cases h₀ : x ∈ I₀
    · simp [restrictedInput, hi, heldRead, heldSites, h₀, StepOn.moveInput]
    · simp only [restrictedInput, hi, dite_eq_left hi, heldRead, heldSites,
        Finset.mem_filter, Finset.mem_univ, true_and, h₀, ite_false, StepOn.moveInput,
        Finset.mem_union, hd, or_false, rotateRead]
      apply Subtype.ext
      change frameRotation A z (X.T.blockOf X.g X.T' x)
        ((chartSpin (stepPoles X I V ⟨x,hi⟩) (v ⟨x,hi⟩) : Sph n) : Amb n) = _
      rw [frameRotation_apply, rotateSpins_ambient]
      rw [restrictedInput, dite_eq_left hi]
  · have hf := (Finset.mem_union.mp hx).resolve_left hi
    simp [restrictedInput, hi, StepOn.moveInput, hf, StepOn.withFixed]

/-- Restriction from the Gaussian on all free sites to the sites read by the test. -/
@[expose] def freeEmbedding (hI : I ⊆ X.free B μ) : I ↪ X.free B μ :=
  ⟨fun i => ⟨i, hI i.property⟩,
    fun _i _j h => Subtype.ext (congrArg (fun x : X.free B μ => (x : G)) h)⟩

@[expose] def marginalCoords (hI : I ⊆ X.free B μ)
    (Z : X.free B μ × Fin n → ℝ) : AmbientIndex I n → ℝ :=
  fun p => Z (freeEmbedding X B μ I hI p.1, p.2)

theorem marginalCoords_measurable (hI : I ⊆ X.free B μ) :
    Measurable (marginalCoords X B μ I hI : (X.free B μ × Fin n → ℝ) → _) :=
  Measurable.of_eval fun p => measurable_pi_apply (freeEmbedding X B μ I hI p.1,p.2)

@[expose] def marginalCov (hI : I ⊆ X.free B μ) : Matrix I I ℝ :=
  (X.matC B μ).submatrix (freeEmbedding X B μ I hI) (freeEmbedding X B μ I hI)

theorem marginalCoords_law (hI : I ⊆ X.free B μ) (hC : (X.matC B μ).PosSemidef) :
    (X.noise n B μ).map (marginalCoords X B μ I hI) =
      gaussianCoords 0 (componentwise n (marginalCov X B μ I hI)) := by
  classical
  have h := projected_gaussian_marginal (n := n) (X.matC B μ) hC
    (freeEmbedding X B μ I hI) (1 : Matrix (AmbientIndex I n) (AmbientIndex I n) ℝ)
  change (gaussianCoords 0 (componentwise n (X.matC B μ))).map
    (fun z => z ∘ fun p : AmbientIndex I n => (freeEmbedding X B μ I hI p.1, p.2)) = _
  simpa only [Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    marginalCov] using h

theorem movedSample_restrict (hI : I ⊆ X.free B μ)
    (z : Fin j → ℝ) (Z : X.free B μ × Fin n → ℝ) :
    movedSample (stepPoles X I V) (stepFrames X I A z) (stepMean X B μ η I V A z)
      X.eps (marginalCoords X B μ I hI Z) =
      fun i : I => X.sample B μ (rotateSpins A z V) η Z i := by
  classical
  funext i
  unfold movedSample
  rw [stepPoles_rotated]
  unfold StepOn.sample
  rw [dite_eq_left (hI i.property)]
  apply chartSpin_congr_proj
  rw [tangentSample, map_add, map_smul, map_add, map_smul]
  congr 1
  change X.eps • tangL (X.parent (rotateSpins A z V) i : Amb n)
      (unflatten (marginalCoords X B μ I hI Z) i) =
    X.eps • tangL (X.parent (rotateSpins A z V) i : Amb n)
      (tangL (X.parent (rotateSpins A z V) i : Amb n)
        (unflatten (marginalCoords X B μ I hI Z) i))
  rw [tangL_idem]

theorem step_marginal_integral (hI : I ⊆ X.free B μ) (hC : (X.matC B μ).PosSemidef)
    (Ψ : Config G' n → Config G n → 𝕜)
    (hΨ : Measurable (fun p : Config G' n × Config G n => Ψ p.1 p.2))
    (hdep : ∀ V', DependsOn (Ψ V') ((I ∪ X.fixed B μ : Finset G) : Set G))
    (z : Fin j → ℝ) :
    (∫ Z, Ψ (rotateSpins A z V) (X.sample B μ (rotateSpins A z V) η Z)
      ∂X.noise n B μ) =
      ∫ Z, stepTest X B μ η I V A Ψ z
        (movedSample (stepPoles X I V) (stepFrames X I A z) (stepMean X B μ η I V A z)
          X.eps Z) ∂gaussianCoords 0 (componentwise n (marginalCov X B μ I hI)) := by
  let f : (AmbientIndex I n → ℝ) → 𝕜 := fun Z => stepTest X B μ η I V A Ψ z
    (movedSample (stepPoles X I V) (stepFrames X I A z) (stepMean X B μ η I V A z) X.eps Z)
  have hf : Measurable f := by
    apply (stepTest_measurable X B μ η I V A Ψ hΨ z).comp
    apply Measurable.of_eval
    intro i
    apply (chartSpin_measurable _).comp
    unfold unflatten
    fun_prop
  rw [← marginalCoords_law X B μ I hI hC,
    integral_map (marginalCoords_measurable X B μ I hI).aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with Z
  unfold f
  rw [movedSample_restrict X B μ η I V A hI z Z]
  exact restrictedInput_depends X B μ I _ η _ (hdep _) Z

end

end SigmaModel.DensityTransferBound

