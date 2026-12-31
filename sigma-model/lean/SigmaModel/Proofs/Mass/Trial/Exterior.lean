module

public import SigmaModel.Proofs.Mass.Trial.Derivative
public import SigmaModel.Proofs.Mass.Trial.IntegralNorm

/-! The exterior angle weight and its mean error in MassAngleTrial, L6361–L6365. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.MassTrial

variable {n R ℓ : ℕ}

/-- Direction read from a cell, as a continuous function of the spin array. -/
theorem continuous_cellDirection {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : Continuous y) (o : Site R R) :
    Continuous (fun q : Config (Site R R) n => y (ambient (mobCellSpins o q))) := by
  apply hy.comp
  apply continuous_pi
  intro d
  exact continuous_subtype_val.comp (continuous_apply (mobSite o d))

theorem continuous_weight {Ω : Type*} [TopologicalSpace Ω] (α : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) {u v : Ω → Amb n}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun q => massAngleWeight α A (u q) (v q)) := by
  unfold massAngleWeight
  apply Continuous.div
  · have he : (fun q => Matrix.toEuclideanLin A (u q)) =
        (fun q => rotation A (u q)) := by
      funext q
      exact (DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A) _).symm
    have hc : Continuous (fun q => ⟪Matrix.toEuclideanLin A (u q), v q⟫_ℝ) := by
      change Continuous (fun q => ⟪(fun q => Matrix.toEuclideanLin A (u q)) q, v q⟫_ℝ)
      rw [he]
      exact ((rotation A).continuous.comp hu).inner hv
    exact continuous_const.mul hc
  · unfold massChord
    exact (continuous_const.add (continuous_const.mul ((hu.sub hv).norm.pow 2))).sqrt
  · intro q
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (chord_one_le α (u q) (v q)))

/-- A normalized angle weight read from two cells exterior to a given box. -/
theorem exterior_depends {y : (MobOffset ℓ → Amb n) → Amb n}
    (α D : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (u v : Site R R) (X : Finset (Site R R))
    (hu : ∀ d : MobOffset ℓ, mobSite u d ∉ X)
    (hv : ∀ d : MobOffset ℓ, mobSite v d ∉ X) :
    DependsOn (fun q : Config (Site R R) n =>
      massAngleWeight α A (y (ambient (mobCellSpins u q)))
        (y (ambient (mobCellSpins v q))) / D) (↑X : Set (Site R R))ᶜ := by
  intro q q' he
  have hcell (a : Site R R) (ha : ∀ d : MobOffset ℓ, mobSite a d ∉ X) :
      mobCellSpins (s := ℓ) a q = mobCellSpins a q' := by
    funext d
    exact he _ (ha d)
  dsimp only
  rw [hcell u hu, hcell v hv]

/-- Lower bound for the pairing of the local angle weight with the displaced
weight, allowing a common uniform bound D on the rotation norms. -/
theorem weight_pair {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u w v : Ω → Amb n} (hu : Continuous u) (hw : Continuous w) (hv : Continuous v)
    (hv1 : ∀ q, ‖v q‖ ≤ 1) {α D b : ℝ} (hα : 0 ≤ α) (hD : 0 < D)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Bg.SpinSkew (rotation A))
    (hAD : ‖rotation A‖ ≤ D) (hb : 0 ≤ b)
    (hδ : eLpNorm (fun q => u q - w q) 2 μ ≤ ENNReal.ofReal b) :
    let p := fun q => massAngleWeight α A (u q) (v q)
    let χ := fun q => massAngleWeight α A (w q) (v q) / D
    (∀ q, |χ q| ≤ 1) ∧
      (∫ q, (p q)^2 ∂μ) ≤ D * (∫ q, χ q * p q ∂μ) + 2 * D^2 * α * b := by
  let p := fun q => massAngleWeight α A (u q) (v q)
  let r := fun q => massAngleWeight α A (w q) (v q)
  let χ := fun q => r q / D
  have hp : Continuous p := continuous_weight α A hu hv
  have hr : Continuous r := continuous_weight α A hw hv
  have hχ : Continuous χ := hr.div_const D
  have hpb (q : Ω) : |p q| ≤ D := (weight_bound hα hA _ _ (hv1 q)).trans hAD
  have hrb (q : Ω) : |r q| ≤ D := (weight_bound hα hA _ _ (hv1 q)).trans hAD
  refine ⟨fun q => ?_, ?_⟩
  · change |r q / D| ≤ 1
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, one_mul]
    exact hrb q
  have hmean := integral_norm_le_of_eLpNorm_two hb (hu.sub hw).aestronglyMeasurable hδ
  have hpoint (q : Ω) : (p q)^2 ≤ D * (χ q * p q) + 2 * D^2 * α * ‖u q-w q‖ := by
    have hd := weight_change hα hA (u q) (w q) (v q) (hv1 q)
    have hd' : |p q - r q| ≤ 2 * D * α * ‖u q-w q‖ := by
      refine hd.trans ?_
      gcongr
    have he : (p q - r q) * p q ≤ 2 * D^2 * α * ‖u q-w q‖ := by
      calc
        _ ≤ |(p q-r q)*p q| := le_abs_self _
        _ = |p q-r q| * |p q| := abs_mul _ _
        _ ≤ (2 * D * α * ‖u q-w q‖) * D :=
          mul_le_mul hd' (hpb q) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hχeq : D * χ q = r q := by
      change D * (r q / D) = _
      field_simp
    rw [← mul_assoc, hχeq]
    nlinarith
  have hleft : Integrable (fun q => (p q)^2) μ := (hp.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hright : Integrable (fun q => χ q * p q) μ := (hχ.mul hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hdist : Integrable (fun q => ‖u q-w q‖) μ :=
    (hu.sub hw).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono hleft
    ((hright.const_mul D).add (hdist.const_mul (2 * D^2 * α))) hpoint
  change (∫ q, (p q)^2 ∂μ) ≤ ∫ q, D * (χ q * p q) + 2 * D^2 * α * ‖u q-w q‖ ∂μ at h
  rw [integral_add (hright.const_mul D) (hdist.const_mul (2 * D^2 * α)),
    integral_const_mul, integral_const_mul] at h
  apply h.trans
  change (∫ q, ‖u q - w q‖ ∂μ) ≤ b at hmean
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmean
    (show 0 ≤ 2 * D^2 * α by positivity))

end SigmaModel.MassTrial

