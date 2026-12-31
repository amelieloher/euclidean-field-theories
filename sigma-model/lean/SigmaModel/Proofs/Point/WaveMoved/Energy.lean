module

public import SigmaModel.Proofs.Point.WaveMoved.Source
public import SigmaModel.Proofs.Cost.Adjoint.FibreNorm

/-! Summing the squared drift blocks gives the squared inner-boundary energy (L7433–L7434). -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace SigmaModel.WaveMoved

open Bg

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n
local notation "Vec" => EuclideanSpace ℂ (Fin n)

private theorem source_frame (I N : Finset (Site t w)) (hN : ∀ y ∈ N, y ∉ I)
    (q : Ω) (v : Site t w → Vec) :
    ∑ y ∈ N, ∑ τ : RotPlane n,
      ‖∑ k : Fin 2 × Bool, if neighbour y k ∈ I then
        ⟪complexify (spinProj (q (neighbour y k)) (planeGenerator τ (q y))),
          v (neighbour y k)⟫_ℂ else 0‖ ^ 2 ≤
      16 * ∑ x ∈ I, ‖rangeInner I x • v x‖ ^ 2 := by
  let p (x : Site t w) := complexProj (q x) (v x)
  have he (y : Site t w) (τ : RotPlane n) :
      (∑ k : Fin 2 × Bool, if neighbour y k ∈ I then
        ⟪complexify (spinProj (q (neighbour y k)) (planeGenerator τ (q y))),
          v (neighbour y k)⟫_ℂ else 0) =
      ∑ i, (planeGenerator τ (q y) i : ℂ) *
        (∑ k : Fin 2 × Bool, if neighbour y k ∈ I then p (neighbour y k) else 0) i := by
    rw [← inner_complexify, inner_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : neighbour y k ∈ I
    · simp only [hk, ite_true, p, projected_inner]
    · simp [hk]
  simp only [he]
  refine (boundary_frame_bound I N hN q p).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  rw [norm_smul, norm_smul]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (complexProj_norm (q x) (v x)) (norm_nonneg _)) _

/-- The square of an L² class's norm as a nonnegative integral. -/
theorem lp_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} (a : Lp E 2 ν) :
    ENNReal.ofReal (‖a‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖a q‖ ^ 2) ∂ν := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  exact CostAdjoint.eLpNorm_two_sq (Lp.aestronglyMeasurable a)

/-- The squared norms of the exterior drift blocks have total energy at most sixteen
times the inner-boundary energy. -/
theorem sources_energy (I N : Finset (Site t w)) (hN : ∀ y ∈ N, y ∉ I)
    (a : FormL2 μ) :
    ∑ y ∈ N, ∑ τ : RotPlane n,
      ENNReal.ofReal (‖sourceMap I y (planeGenerator τ) a‖ ^ 2) ≤
      16 * rangeWeightedNorm (rangeInner I) a ^ 2 := by
  classical
  let b (y : Site t w) (τ : RotPlane n) := sourceMap I y (planeGenerator τ) a
  have hb (y : Site t w) (τ : RotPlane n) :
      Measurable (fun q => ENNReal.ofReal (‖b y τ q‖ ^ 2)) :=
    ((Lp.stronglyMeasurable (b y τ)).measurable.norm.pow_const 2).ennreal_ofReal
  have hae : ∀ᵐ q ∂μ, ∀ y, ∀ τ : RotPlane n, b y τ q =
      ∑ k : Fin 2 × Bool, if neighbour y k ∈ I then
        ⟪complexify (spinProj (q (neighbour y k)) (planeGenerator τ (q y))),
          a (q, neighbour y k)⟫_ℂ else 0 :=
    ae_all_iff.mpr fun y => ae_all_iff.mpr fun τ => sourceMap_ae I y (planeGenerator τ) a
  have hw : Measurable (fun z : Ω × Site t w => rangeInner I z.2 • a z) :=
    ((measurable_of_countable (rangeInner I)).comp measurable_snd).smul
      (Lp.stronglyMeasurable a).measurable
  rw [rangeWeightedNorm, CostAdjoint.eLpNorm_two_sq hw.aestronglyMeasurable,
    lintegral_prod _ (hw.norm.pow_const 2).ennreal_ofReal.aemeasurable]
  rw [← lintegral_const_mul'' _ (by
    exact (Measurable.lintegral_prod_right'
      (hw.norm.pow_const 2).ennreal_ofReal).aemeasurable)]
  change ∑ y ∈ N, ∑ τ : RotPlane n, ENNReal.ofReal (‖b y τ‖ ^ 2) ≤ _
  simp_rw [lp_sq, ← lintegral_finsetSum _ (fun τ _ => hb _ τ)]
  rw [← lintegral_finsetSum _ (fun y _ => Finset.measurable_fun_sum _ fun τ _ => hb y τ)]
  apply lintegral_mono_ae
  filter_upwards [hae] with q hq
  have h := source_frame I N hN q (fun x => a (q, x))
  have he : (∑ y ∈ N, ∑ τ : RotPlane n, ENNReal.ofReal (‖b y τ q‖ ^ 2)) =
      ENNReal.ofReal (∑ y ∈ N, ∑ τ : RotPlane n, ‖b y τ q‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun y _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro y _
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  rw [he]
  simp_rw [hq]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (16 : ℝ)), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), lintegral_count]
  gcongr
  exact ENNReal.sum_le_tsum I

end

end SigmaModel.WaveMoved
