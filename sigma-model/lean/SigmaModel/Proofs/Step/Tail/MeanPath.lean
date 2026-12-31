module

public import SigmaModel.Proofs.Step.OrbitDomination.Sample
public import SigmaModel.Proofs.Exp.IntegralBase.SampleLocal
public import SigmaModel.Proofs.Exp.TransferBound.MeanBudget
public import SigmaModel.Proofs.Exp.LogTuples.Jets
public import SigmaModel.Proofs.Tools.Place.Stencil

/-! The mean field with unmarked input reads only the common region.
Rescaling the rotation directions costs a power of its diameter (L1818–L1823). -/

public section

namespace SigmaModel.StepTail

open LiftFlatScore OrbitDomination
open scoped Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  (X : StepOn 𝕜 n G G')

/-- In the absence of marks the fixed input configuration drops out of the mean. -/
theorem mean_unmarked (B : Finset G') (V : Config G' n) (q : Config G n) (y : G) :
    X.mu ⟨B, ∅, V, q⟩ y = X.mu ⟨B, ∅, V, fun z => X.parent V z⟩ y := by
  classical
  have h (z : G) (hz : z ∈ X.fixed B ∅) : X.parent V z = q z := by
    exfalso
    simp [StepOn.fixed, near_empty X] at hz
  exact (IntegralBase.mu_q_congr X (s := ⟨B, ∅, V, q⟩) (q' := X.parent V) h y).symm

/-- Equality of output configurations on a finite region preserves the unmarked mean. -/
theorem mean_region_congr (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (V W : Config G' n) (h : ∀ Y ∈ B, W Y = V Y) (y : G) :
    X.mu ⟨B, ∅, W, X.parent W⟩ y = X.mu ⟨B, ∅, V, X.parent V⟩ y := by
  classical
  have hp : (fun z : X.free B ∅ => X.parent W z) = fun z : X.free B ∅ => X.parent V z :=
    funext fun z => IntegralBase.parent_on_region X hg hc B V W h z
      (Finset.mem_filter.mp z.property).1
  have ha : (fun row : X.rows B ∅ => X.affine ⟨B, ∅, W, X.parent W⟩ row) =
      fun row : X.rows B ∅ => X.affine ⟨B, ∅, V, X.parent V⟩ row := by
    funext row
    simp only [StepOn.affine, StepOn.fixed, near_empty X, Finset.filter_false,
      Finset.sum_empty, add_zero]
    exact IntegralBase.phys_parent_congr X hg hc B V W h row
  unfold StepOn.mu
  split
  · rw [hp, ha]
  · rfl

/-- Bounded derivatives of the old mean under the polynomially weighted output rotations. -/
theorem mean_path_jet (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') (V : Config G' n) (o : G') (y : G)
    (m : ℕ) (A : Fin m → G' → Skew n) (D C : ℝ)
    (hm : m ≤ 8) (hu : 0 ≤ X.u') (hD : 1 ≤ D) (hC : 0 ≤ C)
    (hdiam : ∀ Y ∈ B, 1 + (X.T'.graphDist Y o : ℝ) ≤ D)
    (hA : ∀ i Y v, ‖Matrix.toEuclideanLin (A i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 * ‖v‖)
    (h : SigmaModel.JetAt 8 X.u' (fun U => X.mu ⟨B, ∅, U, X.parent V⟩ y) V C) :
    LiftFlatScore.JetAt 8 (fun z =>
      let U := rotateSpins A z V
      X.mu ⟨B, ∅, U, X.parent U⟩ y) 0 (9 ^ 8 * C * D ^ 64) := by
  classical
  let d := D ^ 8
  have hd : 1 ≤ d := one_le_pow₀ hD
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  let A₀ : Fin m → G' → Skew n := fun i Y =>
    if Y ∈ B then d⁻¹ • A i Y else 0
  have hA₀ (i Y v) : ‖Matrix.toEuclideanLin (A₀ i Y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      X.u' * ‖v‖ := by
    by_cases hY : Y ∈ B
    · simp only [A₀, hY, ite_true, Submodule.coe_smul, map_smul,
        LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd₀.le)]
      refine (mul_le_mul_of_nonneg_left (hA i Y v) (inv_nonneg.mpr hd₀.le)).trans ?_
      have hp : (1 + (X.T'.graphDist Y o : ℝ)) ^ 8 ≤ d :=
        pow_le_pow_left₀ (by positivity) (hdiam Y hY) 8
      calc
        _ ≤ d⁻¹ * (X.u' * d * ‖v‖) := by gcongr
        _ = _ := by field_simp [hd₀.ne']
    · simp [A₀, hY, mul_nonneg hu]
  let s : StepState n G G' := ⟨B, ∅, V, X.parent V⟩
  have hmean := DensityTransferBound.mean_pointJet X s y m hm A₀ hC hu hA₀ h
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := d • ContinuousLinearMap.id ℝ _
  have hL : ‖L‖ ≤ d := by
    simpa only [L, norm_smul, Real.norm_of_nonneg hd₀.le, mul_one] using
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
        (E := Fin m → ℝ)) hd₀.le
  have hscale : LiftFlatScore.JetAt 8 (fun z =>
      X.mu {s with V := rotateSpins A₀ (L z) V} y) 0 (9 ^ 8 * C * D ^ 64) := by
    have h' := LiftFlatScore.JetAt.affine (r := 8) (g := fun z =>
      X.mu {s with V := rotateSpins A₀ z V} y) (x := (0 : Fin m → ℝ)) L 0
      (by simpa using hmean)
    simp only [zero_add] at h'
    refine h'.mono ?_
    rw [show D ^ 64 = d ^ 8 by dsimp [d]; rw [← pow_mul]]
    gcongr
    exact max_le hd hL
  have he (z : Fin m → ℝ) :
      X.mu {s with V := rotateSpins A₀ (L z) V} y =
        X.mu ⟨B, ∅, rotateSpins A z V, X.parent (rotateSpins A z V)⟩ y := by
    let U := rotateSpins A₀ (L z) V
    rw [show {s with V := U} = (⟨B, ∅, U, X.parent V⟩ : StepState n G G') from rfl,
      mean_unmarked X]
    apply mean_region_congr X hg hc
    intro Y hY
    change rotateSpins A₀ (L z) V Y = rotateSpins A z V Y
    rw [show L z = d • z by rfl, ← ExpLogTuples.rotate_scale]
    simp [rotateSpins, A₀, hY, smul_smul, hd₀.ne']
  apply hscale.congr
  exact Filter.Eventually.of_forall fun z => (he z).symm

end SigmaModel.StepTail
