module

public import SigmaModel.Proofs.Pin.Source.ChartAction

/-! First-order coefficients of the common-frame multiplier, L4407–L4434. -/

public section

open scoped Matrix
open ContinuousLinearMap

namespace SigmaModel.PinSourceChart

open Bg LiftFlat LiftVelocity

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

@[expose] def baseCoeff (e : Sph n) (a : D.InputCoord) (τ : RotPlane n) : ℝ :=
  actionCoeff (e, 0, 0) τ a.2

@[expose] def slope (e : Sph n) (a : D.InputCoord) (τ : RotPlane n) :
    D.CommonCoords →L[ℝ] ℝ :=
  (fderiv ℝ (fun q => actionCoeff q τ a.2) (e, 0, 0)).comp (localExtract D a.1)

@[expose] def inputSlope (e : Sph n) (a : D.InputCoord) (τ : RotPlane n)
    (b : D.InputCoord) : ℝ :=
  slope D e a τ (0, Pi.single b 1)

@[expose] def outputSlope (e : Sph n) (a : D.InputCoord) (τ : RotPlane n)
    (b : D.OutputCoord) : ℝ :=
  slope D e a τ (Pi.single b 1, 0)

private theorem sum_single {I : Type} [Fintype I] [DecidableEq I] (v : I → ℝ) :
    ∑ j, v j • (Pi.single j 1 : I → ℝ) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- The local multiplier slope splits into the two coordinate matrices. -/
theorem slope_apply (e : Sph n) (a : D.InputCoord) (τ : RotPlane n) (p : D.CommonCoords) :
    slope D e a τ p =
      (∑ b, inputSlope D e a τ b * p.2 b) + ∑ b, outputSlope D e a τ b * p.1 b := by
  classical
  let A := slope D e a τ
  have h : p = (0, p.2) + (p.1, 0) := by simp
  conv_lhs => rw [h, map_add]
  have hz : (0, p.2) = ∑ b : D.InputCoord, p.2 b • ((0 : D.OutputCoord → ℝ), Pi.single b 1) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simpa only [Prod.snd_sum, Prod.smul_mk] using (sum_single p.2).symm
  have hw : (p.1, 0) = ∑ b : D.OutputCoord, p.1 b • (Pi.single b 1, (0 : D.InputCoord → ℝ)) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum, Prod.smul_mk] using (sum_single p.1).symm
    · simp [Prod.snd_sum]
  rw [hz, hw, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, inputSlope, outputSlope, mul_comm]

/-- The input derivative of the multiplier is confined to its own site.
Each coefficient has the same bound as the local differential. -/
theorem inputSlope_bound (e : Sph n) (a b : D.InputCoord) (τ : RotPlane n)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ‖fderiv ℝ (fun q => actionCoeff q τ a.2) (e, 0, 0)‖ ≤ B) :
    |inputSlope D e a τ b| ≤ B ∧ (a.1 ≠ b.1 → inputSlope D e a τ b = 0) := by
  classical
  let J := fderiv ℝ (fun q => actionCoeff q τ a.2) (e, 0, 0)
  have he : localExtract D a.1 (0, Pi.single b 1) =
      (0, 0, if a.1 = b.1 then EuclideanSpace.single b.2 1 else 0) := by
    rw [localExtract_apply]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · ext j
        rfl
      · by_cases hab : a.1 = b.1
        · rw [ite_eq_left hab]
          ext j
          have heq : (b.1, j) = b ↔ j = b.2 :=
            ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩
          simp [coordinatesAt, Pi.single_apply, hab, heq]
        · rw [ite_eq_right hab]
          ext j
          have hne : (a.1, j) ≠ b := by
            intro h
            have h' := congrArg (fun k : D.InputCoord => k.1) h
            exact hab h'
          simp [coordinatesAt, Pi.single_apply, hne]
  have hd : inputSlope D e a τ b = J (localExtract D a.1 (0, Pi.single b 1)) := rfl
  rw [hd, he]
  constructor
  · rw [← Real.norm_eq_abs]
    refine (J.le_opNorm _).trans ?_
    by_cases hab : a.1 = b.1
    · rw [ite_eq_left hab]
      simpa using h
    · simpa [hab] using hB
  · intro hab
    rw [ite_eq_right hab]
    exact J.map_zero

/-- The coefficient and its linear approximation along the scaled chart. -/
theorem scaled_coeff_taylor (e : Sph n) (a : D.InputCoord) (τ : RotPlane n)
    {B R g : ℝ} (hB : 1 ≤ B) (hg : 0 ≤ g) (hgR : g * R ≤ 1 / 2)
    (hjet : ∀ u v : Amb n, ‖u‖ ≤ 1 / 2 → ‖v‖ ≤ 1 / 2 →
      LiftFlatScore.JetAt 2 (fun p => actionCoeff p τ a.2) (e, u, v) B)
    (p : D.CommonCoords) (hp : ‖localExtract D a.1 p‖ ≤ R) :
    let t := actionCoeff (e, g • coordinatesAt p.1 (D.chart.parent a.1),
      g • coordinatesAt p.2 a.1) τ a.2
    |t| ≤ B ∧ |slope D e a τ p| ≤ B * R ∧
      |t - baseCoeff D e a τ - g * slope D e a τ p| ≤ B * g ^ 2 * R ^ 2 := by
  dsimp only
  let u := coordinatesAt p.1 (D.chart.parent a.1)
  let v := coordinatesAt p.2 a.1
  have hp' : max ‖u‖ ‖v‖ ≤ R := by
    rw [localExtract_apply] at hp
    exact (le_max_right _ _).trans hp
  have hu : ‖g • u‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hp') hg).trans hgR
  have hv : ‖g • v‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hg]
    exact (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hp') hg).trans hgR
  obtain ⟨_, hder, ht, herr⟩ := actionCoeff_taylor e τ a.2 hB hjet (g • u) (g • v) hu hv
  refine ⟨ht, ?_, ?_⟩
  · rw [slope, comp_apply, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hder hp (norm_nonneg _) (by linarith))
  · have he : (0, g • u, g • v) =
        g • localExtract D a.1 p := by
      rw [localExtract_apply]
      simp [u, v, Prod.smul_mk]
    rw [he, map_smul, smul_eq_mul] at herr
    change |actionCoeff (e, g • u, g • v) τ a.2 - _ - _| ≤ _
    refine herr.trans ?_
    have hs : max ‖g • u‖ ‖g • v‖ ≤ g * R := by
      rw [max_le_iff]
      constructor <;> rw [norm_smul, Real.norm_of_nonneg hg]
      · exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hp') hg
      · exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hp') hg
    calc
      _ ≤ B * (g * R) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) hs _) (by linarith)
      _ = _ := by ring

end

end SigmaModel.PinSourceChart
