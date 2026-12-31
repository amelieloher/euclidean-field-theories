module

public import SigmaModel.Proofs.Mass.LocalDirection.Gram
public import SigmaModel.Proofs.Mass.LocalDirection.Read
public import SigmaModel.Proofs.Model.Literal.MeanSpinNonzero
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! L6262 and L6266: converting direction and Gram errors into the required moment bounds. -/

public section

namespace SigmaModel.MassLocalDirection

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

variable {n ℓ R : ℕ} [NeZero R]

theorem continuous_direction {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : Continuous y) : Continuous (fun q : Config (MobOffset ℓ) n => y (ambient q)) :=
  hy.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

theorem continuous_jacobianSize {ι : Type*} [Fintype ι]
    {y : (ι → Amb n) → Amb n} (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) :
    Continuous (jacobianSize y) := by
  have hamb : Continuous (ambient : Config ι n → ι → Amb n) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hf := (hy.fderiv_right (m := 0) (by simp)).continuous.comp hamb
  have hframe (d : ι × Fin n) : Continuous (fun q : Config ι n => FormCalc.frame q d) :=
    (Bg.Codifferential.smooth_ambFrame d).continuous.comp hamb
  unfold jacobianSize
  apply Real.continuous_sqrt.comp
  apply continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun d _ => ?_
  have h := hf.clm_apply (hframe d)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) a).comp h).pow 2

theorem length_le {β p C : ℝ} (hn : 3 ≤ n) (ho : 0 < ℓ)
    {y : (MobOffset ℓ → Amb n) → Amb n} (hy : Continuous y)
    (hnorm : ∀ q : Config (MobOffset ℓ) n, ‖y (ambient q)‖ ≤ 1)
    (o : Site R R)
    (hc : eLpNorm (fun q => y (ambient (mobCellSpins o q)) - meanDir q (square o ℓ))
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal C) :
    eLpNorm (fun q => 1 - ‖y (ambient (mobCellSpins o q))‖)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal C := by
  have hS : (square o ℓ).Nonempty :=
    ⟨o, CostTuples.mem_square_coords.mpr ⟨0, ho, 0, ho, by simp [CostTuples.squareCorner]⟩⟩
  have hmu := MeanSpinNonzero.proof n (by omega) β R (square o ℓ) hS
  have hY := (continuous_direction hy).comp (continuous_cell o)
  apply le_trans (eLpNorm_mono_ae (continuous_const.sub hY.norm).aestronglyMeasurable ?_) hc
  filter_upwards [hmu] with q hq
  change |1 - ‖y (ambient (mobCellSpins o q))‖| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (hnorm _)), ← hq.2]
  exact norm_sub_norm_le _ _ |>.trans_eq (norm_sub_rev _ _)

theorem gram_moment {β b p C : ℝ} (hn : 3 ≤ n) (hβ : 0 < β) (hb : 0 < b)
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hℓ : 0 < ℓ)
    {y : (MobOffset ℓ → Amb n) → Amb n} (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y)
    (o : Site R R)
    (hg : eLpNorm (fun q => mobGram (b / β) y (mobCellSpins o q) -
      mobProjection (mobRightDir o ℓ q)) (ENNReal.ofReal p) (torusLaw β R R n)
        ≤ ENNReal.ofReal C) :
    eLpNorm (fun q => jacobianSize y (mobCellSpins o q)) (ENNReal.ofReal p)
      (torusLaw β R R n) ≤ ENNReal.ofReal ((n : ℝ) * (1 + C) / (ℓ * Real.sqrt (b / β))) := by
  let μ := torusLaw β R R n
  let E (q : Config (Site R R) n) :=
    ‖mobGram (b / β) y (mobCellSpins o q) - mobProjection (mobRightDir o ℓ q)‖
  let D := (n : ℝ) / (ℓ * Real.sqrt (b / β))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : eLpNorm E (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
    have hm := aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hg)
    exact (eLpNorm_norm _ hm).le.trans hg
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hone : eLpNorm (fun _ : Config (Site R R) n => (1 : ℝ)) (ENNReal.ofReal p) μ = 1 := by
    rw [eLpNorm_const _ (by positivity) (NeZero.ne μ), measure_univ]
    simp
  have hpoint (q : Config (Site R R) n) :
      jacobianSize y (mobCellSpins o q) ≤ D * (1 + E q) := by
    have ht : 0 < b / β * Fintype.card (MobOffset ℓ) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      positivity
    have h := jacobianSize_le y (mobCellSpins o q) (mobRightDir o ℓ q) ht
    have hs : Real.sqrt (b / β * Fintype.card (MobOffset ℓ)) =
        (ℓ : ℝ) * Real.sqrt (b / β) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      rw [Real.sqrt_mul (by positivity : 0 ≤ b / β), ← pow_two,
        Real.sqrt_sq (by positivity : 0 ≤ (ℓ : ℝ)), mul_comm]
    simpa only [hs, D, E] using h
  calc
    _ ≤ eLpNorm (D • ((fun _ : Config (Site R R) n => (1 : ℝ)) + E))
        (ENNReal.ofReal p) μ := by
      apply eLpNorm_mono ((continuous_jacobianSize hy).comp
        (continuous_cell o)).aestronglyMeasurable
      intro q
      change |jacobianSize y (mobCellSpins o q)| ≤ |D * (1 + E q)|
      rw [abs_of_nonneg (jacobianSize_nonneg _ _),
        abs_of_nonneg (mul_nonneg hD (by dsimp [E]; positivity))]
      exact hpoint q
    _ ≤ ENNReal.ofReal D * (1 + ENNReal.ofReal C) := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg hD]
      gcongr
      exact (eLpNorm_add_le hp').trans (by rw [hone]; exact add_le_add_right hE _)
    _ = _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hC,
        ← ENNReal.ofReal_mul hD]
      congr 1
      dsimp [D]
      ring

end
end SigmaModel.MassLocalDirection
