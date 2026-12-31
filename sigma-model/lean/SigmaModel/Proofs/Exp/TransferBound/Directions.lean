module

public import SigmaModel.Defs.Obs.Class
public import SigmaModel.Proofs.Obs.Jets.RotationCoordinates

/-!
# Rotation direction estimates for DensityTransferBound (L1507–L1514)

A bound for the mixed coordinate derivative controls the full derivative of a rotation
pullback, by expressing its arguments as linear combinations of rotation directions.
-/

public section

namespace SigmaModel.DensityTransferBound

open ContinuousLinearMap
open scoped Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem derivative_comp_at_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ} {f : F → W}
    (L : E →L[ℝ] F) (hf : ContDiffAt ℝ r f 0) :
    iteratedFDeriv ℝ r (f ∘ L) 0 =
      (iteratedFDeriv ℝ r f 0).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUs, hU, h0⟩ := mem_nhds_iff.mp hs
  have hU' := hU.preimage L.continuous
  have h0' : (0 : E) ∈ L ⁻¹' U := by simpa using h0
  rw [← iteratedFDerivWithin_of_isOpen r hU' h0',
    L.iteratedFDerivWithin_comp_right (hfs.mono hUs) hU.uniqueDiffOn hU'.uniqueDiffOn h0' le_rfl,
    map_zero, iteratedFDerivWithin_of_isOpen r hU h0]

noncomputable def combine {j k : ℕ} (s : Fin j → Fin k → ℝ) :
    (Fin j → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ∑ a, (proj a).smulRight (s a)

private theorem combine_apply {j k : ℕ} (s : Fin j → Fin k → ℝ)
    (z : Fin j → ℝ) (b : Fin k) : combine s z b = ∑ a, z a * s a b := by
  simp [combine, Finset.sum_apply, Pi.smul_apply]

private theorem combine_basis {j k : ℕ} (s : Fin j → Fin k → ℝ) (a : Fin j) :
    combine s (Pi.single a 1) = s a := by
  ext b
  simp [combine_apply, Pi.single_apply, ite_mul]

private theorem derivative_eq_mixed {k j : ℕ} {f : (Fin k → ℝ) → W}
    (s : Fin j → Fin k → ℝ) (h : ContDiffAt ℝ j f 0) :
    iteratedFDeriv ℝ j (f ∘ combine s) 0 (fun a => Pi.single a 1) =
      iteratedFDeriv ℝ j f 0 s := by
  rw [derivative_comp_at_zero _ h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [combine_basis]

/-- The standard mixed derivative bounds can be used with the operator norm. -/
theorem mixed_derivative_norm {k j : ℕ} {f : (Fin k → ℝ) → W}
    (h : ContDiffAt ℝ j f 0) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ s : Fin j → Fin k → ℝ, (∀ a, ‖s a‖ ≤ 1) →
      ‖iteratedFDeriv ℝ j (f ∘ combine s) 0 (fun a => Pi.single a (1 : ℝ))‖ ≤ C) :
    ‖iteratedFDeriv ℝ j f 0‖ ≤ C := by
  classical
  let D := iteratedFDeriv ℝ j f 0
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun s => ?_
  by_cases hs : ∃ a, s a = 0
  · obtain ⟨a, ha⟩ := hs
    rw [D.map_coord_zero a ha, norm_zero]
    positivity
  let t : Fin j → Fin k → ℝ := fun a => ‖s a‖⁻¹ • s a
  have hpos (a : Fin j) : 0 < ‖s a‖ := norm_pos_iff.mpr fun ha => hs ⟨a, ha⟩
  have ht (a : Fin j) : ‖t a‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos a).le), inv_mul_cancel₀ (hpos a).ne']
  have heq : (fun a => ‖s a‖ • t a) = s := by
    funext a
    rw [smul_smul, mul_inv_cancel₀ (hpos a).ne', one_smul]
  have hb := hm t ht
  rw [derivative_eq_mixed t h] at hb
  change ‖D t‖ ≤ C at hb
  change ‖D s‖ ≤ C * ∏ a, ‖s a‖
  conv_lhs => rw [← heq, D.map_smul_univ, norm_smul]
  have hp : 0 ≤ ∏ a, ‖s a‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [Real.norm_of_nonneg hp, mul_comm]
  exact mul_le_mul_of_nonneg_right hb hp


/-- A finite-dimensional pullback in a family of skew fields. -/
@[expose] noncomputable def fieldPullback {G : Type} {n k : ℕ} (f : (G → Skew n) → W)
    (A : Fin k → G → Skew n) (z : Fin k → ℝ) : W :=
  f (fun x => ∑ i, z i • A i x)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
private theorem fieldPullback_combine {G : Type} {n k j : ℕ} (f : (G → Skew n) → W)
    (A : Fin k → G → Skew n) (s : Fin j → Fin k → ℝ) :
    fieldPullback f A ∘ combine s =
      fieldPullback f (fun i x => ∑ b, s i b • A b x) := by
  funext z
  simp only [Function.comp_apply, fieldPullback]
  congr 1
  funext x
  simp only [combine_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The uniform mixed-coordinate rotation bound controls all the pullback derivatives. -/
theorem fieldPullback_norm {G : Type} {n j k : ℕ} (f : (G → Skew n) → W)
    (A : Fin k → G → Skew n) {u C : ℝ} (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hA : ∀ i x v, ‖Matrix.toEuclideanLin (A i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖)
    (hf : ContDiffAt ℝ j (fieldPullback f A) 0)
    (h : ∀ A' : Fin j → G → Skew n,
      (∀ i x v, ‖Matrix.toEuclideanLin (A' i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖) →
      ‖iteratedFDeriv ℝ j (fieldPullback f A') 0 (fun i => Pi.single i (1 : ℝ))‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (fieldPullback f A) 0‖ ≤ C * (1 + k : ℝ) ^ j := by
  apply mixed_derivative_norm hf (by positivity)
  intro s hs
  let c : ℝ := 1 + k
  have hc : 0 < c := by dsimp [c]; positivity
  let t : Fin j → Fin k → ℝ := fun i => c⁻¹ • s i
  let A' : Fin j → G → Skew n := fun i x => ∑ b, t i b • A b x
  have hA' (i : Fin j) (x : G) (v : Amb n) :
      ‖Matrix.toEuclideanLin (A' i x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ u * ‖v‖ := by
    have ht (b : Fin k) : ‖t i b‖ ≤ c⁻¹ := by
      change ‖c⁻¹ * s i b‖ ≤ c⁻¹
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hc.le)
        ((norm_le_pi_norm (s i) b).trans (hs i))
    simp only [A', Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    calc
      _ ≤ ∑ b, ‖t i b • Matrix.toEuclideanLin (A b x : Matrix (Fin n) (Fin n) ℝ) v‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin k, c⁻¹ * (u * ‖v‖) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_smul]
        exact mul_le_mul (ht b) (hA b x v) (norm_nonneg _) (inv_nonneg.mpr hc.le)
      _ = k * c⁻¹ * (u * ‖v‖) := by simp; ring
      _ ≤ _ := by
        have hk : (k : ℝ) * c⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hc]
          dsimp [c]
          linarith
        exact mul_le_of_le_one_left (by positivity) hk
  have hB := h A' hA'
  have hEq : fieldPullback f A' = fieldPullback f A ∘ combine t :=
    (fieldPullback_combine f A t).symm
  rw [hEq, derivative_eq_mixed t hf] at hB
  rw [derivative_eq_mixed s hf]
  let D := iteratedFDeriv ℝ j (fieldPullback f A) 0
  have hst : (fun i => c • t i) = s := by
    funext i
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  change ‖D s‖ ≤ _
  rw [← hst, D.map_smul_univ, norm_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.norm_of_nonneg (pow_nonneg hc.le _)]
  exact (mul_le_mul_of_nonneg_left hB (pow_nonneg hc.le _)).trans_eq (mul_comm _ _)

end SigmaModel.DensityTransferBound
