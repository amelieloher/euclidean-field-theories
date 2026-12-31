module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S16.Order.Rate
import Phi44Eps.Proofs.S16.Slopes.Length
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The rate of a length

Paper `paper/phi44eps.tex`, lines 6273–6278. The target is `lengthBijection`. The response `Γ_κ` of the zero wave is continuous and strictly decreasing in `κ`, since its derivative is negative. It tends to the variance as
`κ ↓ 0`, and `Γ_κ ≤ 1/κ`. So `ℓ_R` is a decreasing bijection by the intermediate value theorem. The mobility `ā_R(ℓ) = 1/(κ ℓ^α)` with `κ = rateAt ℓ` is nondecreasing since `κ Γ_κ` is nondecreasing in `κ`, and it is
continuous since the rate, the inverse of a decreasing bijection, is.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ObsSlopes

variable {M : ObsModel} {R : ℝ≥0∞}

private theorem strictAntiOn_zeroResponse (hM : M.IsAdmissible) (hb : M.IsBase R 0) : StrictAntiOn (M.zeroResponse R) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun κ hκ => (hasDerivAt_zeroResponse hM hb hκ).continuousAt.continuousWithinAt) fun κ hκ => ?_
  rw [interior_Ioi] at hκ
  rw [(hasDerivAt_zeroResponse hM hb hκ).deriv]
  exact neg_neg_of_pos (mul_pos (inv_pos.2 hκ) (sub_pos.2 (fast_lt_zeroResponse hM hb hκ)))

/-- `κ Γ_κ` is nondecreasing in `κ` (line 6271). -/
private theorem monotoneOn_mul_zeroResponse (hM : M.IsAdmissible) (hb : M.IsBase R 0) : MonotoneOn (fun κ => κ * M.zeroResponse R κ) (Ioi 0) := by
  have hd (κ : ℝ) (hκ : 0 < κ) := ((responseRate M hM R 0 hb (zeroWave M.N)).1 κ hκ).2.1
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun κ hκ => (hd κ hκ).continuousAt.continuousWithinAt) (fun κ hκ => ?_) fun κ hκ => ?_
  · rw [interior_Ioi] at hκ
    exact (hd κ hκ).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hκ
    exact (integral_nonneg fun η => sq_nonneg _).trans_eq (hd κ hκ).deriv.symm

private theorem strictAntiOn_length (hM : M.IsAdmissible) (hb : M.IsBase R 0) : StrictAntiOn (M.length R) (Ioi 0) := fun _ h₁ _ h₂ h =>
  Real.rpow_lt_rpow (zeroResponse_pos hM hb h₂).le (strictAntiOn_zeroResponse hM hb h₁ h₂ h) (one_div_pos.2 (α_pos hM))

private theorem length_mem (hM : M.IsAdmissible) (hb : M.IsBase R 0) {κ : ℝ} (hκ : 0 < κ) :
    M.length R κ ∈ Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw R 0] ^ (1 / M.α)) := by
  have h2 : 0 < κ / 2 := half_pos hκ
  refine ⟨length_pos hM hb hκ, Real.rpow_lt_rpow (zeroResponse_pos hM hb hκ).le ?_ (one_div_pos.2 (α_pos hM))⟩
  exact (strictAntiOn_zeroResponse hM hb h2 hκ (half_lt_self hκ)).trans_le ((responseRate M hM R 0 hb (zeroWave M.N)).1 _ h2).2.2.2.2.2

private theorem exists_length_eq (hM : M.IsAdmissible) (hb : M.IsBase R 0) {l : ℝ} (hl : l ∈ Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw R 0] ^ (1 / M.α))) :
    ∃ κ, 0 < κ ∧ M.length R κ = l := by
  have hα := α_pos hM
  obtain ⟨hl0, hl1⟩ := hl
  have hc : 0 < l ^ M.α := Real.rpow_pos_of_pos hl0 _
  have hV : l ^ M.α < Var[M.obs (zeroWave M.N); M.etaLaw R 0] := by
    have h := Real.rpow_lt_rpow hl0.le hl1 hα
    rwa [← Real.rpow_mul (variance_nonneg _ _), one_div_mul_cancel hα.ne', Real.rpow_one] at h
  -- a small rate with a large response
  obtain ⟨k₁, h₁, hk₁⟩ := ((((responseRate M hM R 0 hb (zeroWave M.N)).2.eventually (lt_mem_nhds hV))).and self_mem_nhdsWithin).exists
  -- a large rate with a small response
  have hk₂ : 0 < (l ^ M.α)⁻¹ := inv_pos.2 hc
  have h₂ : M.zeroResponse R (l ^ M.α)⁻¹ ≤ l ^ M.α := by
    have h := mul_zeroResponse_le hM hb hk₂
    rwa [inv_mul_le_iff₀ hc, mul_one] at h
  obtain ⟨κ, hκ, e⟩ := isPreconnected_Ioi.intermediate_value (mem_Ioi.2 hk₂) (mem_Ioi.2 hk₁)
    (fun κ hκ => (hasDerivAt_zeroResponse hM hb hκ).continuousAt.continuousWithinAt) (⟨h₂, le_of_lt h₁⟩ : l ^ M.α ∈ Icc _ _)
  refine ⟨κ, hκ, ?_⟩
  change M.zeroResponse R κ ^ (1 / M.α) = l
  rw [e, ← Real.rpow_mul hl0.le, mul_one_div_cancel hα.ne', Real.rpow_one]

private theorem rateAt_length (hM : M.IsAdmissible) (hb : M.IsBase R 0) {κ : ℝ} (hκ : 0 < κ) : M.rateAt R (M.length R κ) = κ := by
  have e : {k : ℝ | 0 < k ∧ M.length R k ≤ M.length R κ} = Ici κ := by
    ext k
    refine ⟨fun h => ((strictAntiOn_length hM hb).le_iff_ge h.1 hκ).1 h.2, fun h => ?_⟩
    have hk : 0 < k := lt_of_lt_of_le hκ h
    exact ⟨hk, ((strictAntiOn_length hM hb).le_iff_ge hk hκ).2 h⟩
  rw [ObsModel.rateAt, e, csInf_Ici]

/-- The rate is a continuous function of the length. -/
private theorem continuousOn_rateAt (hM : M.IsAdmissible) (hb : M.IsBase R 0) :
    ContinuousOn (M.rateAt R) (Ioo 0 (Var[M.obs (zeroWave M.N); M.etaLaw R 0] ^ (1 / M.α))) := by
  intro l hl
  obtain ⟨κ, hκ, rfl⟩ := exists_length_eq hM hb hl
  have hanti := strictAntiOn_length hM hb
  rw [ContinuousWithinAt, rateAt_length hM hb hκ]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- the rate is above `max a (κ/2)` for the lengths below that of this rate
    have h1 : 0 < max a (κ / 2) := lt_max_of_lt_right (half_pos hκ)
    have h2 : max a (κ / 2) < κ := max_lt ha (half_lt_self hκ)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hanti h1 hκ h2))] with l hl hlt
    obtain ⟨k, hk, rfl⟩ := exists_length_eq hM hb hl
    rw [rateAt_length hM hb hk]
    exact (le_max_left _ _).trans_lt ((hanti.lt_iff_gt hk h1).1 hlt)
  · have h1 : 0 < a := hκ.trans ha
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hanti hκ h1 ha))] with l hl hlt
    obtain ⟨k, hk, rfl⟩ := exists_length_eq hM hb hl
    rw [rateAt_length hM hb hk]
    exact (hanti.lt_iff_gt h1 hk).1 hlt

end ObsSlopes

open ObsSlopes

/-- **The rate of a length** (`Phi44Eps.LengthBijection.Stmt`, lines 6273–6278). -/
theorem lengthBijection : Phi44Eps.LengthBijection.Stmt := by
  intro M hM R hR L
  have hb := isBase_zero hM hR
  have hanti := strictAntiOn_length hM hb
  have hrate {l : ℝ} (hl : l ∈ L) : 0 < M.rateAt R l ∧ M.length R (M.rateAt R l) = l := by
    obtain ⟨κ, hκ, rfl⟩ := exists_length_eq hM hb hl
    rw [rateAt_length hM hb hκ]
    exact ⟨hκ, rfl⟩
  have hpos {l : ℝ} (hl : l ∈ L) : 0 < M.rateAt R l * M.zeroResponse R (M.rateAt R l) := mul_pos (hrate hl).1 (zeroResponse_pos hM hb (hrate hl).1)
  refine ⟨⟨fun κ hκ => length_mem hM hb hκ, hanti.injOn, fun l hl => ?_⟩, hanti, fun κ hκ => rateAt_length hM hb hκ, fun l hl => hrate hl, fun l hl l' hl' h => ?_, fun l hl => ?_, ?_⟩
  · obtain ⟨κ, hκ, e⟩ := exists_length_eq hM hb hl
    exact ⟨κ, hκ, e⟩
  · have h1 : M.rateAt R l' ≤ M.rateAt R l := (hanti.le_iff_ge (hrate hl).1 (hrate hl').1).1 (by rwa [(hrate hl).2, (hrate hl').2])
    rw [ObsModel.invMobAt_eq, ObsModel.invMobAt_eq]
    exact inv_anti₀ (hpos hl') (monotoneOn_mul_zeroResponse hM hb (hrate hl').1 (hrate hl).1 h1)
  · rw [ObsModel.invMobAt_eq]
    exact (one_le_inv₀ (hpos hl)).2 (mul_zeroResponse_le hM hb (hrate hl).1)
  · have e : EqOn (M.invMobAt R) (fun l => (M.rateAt R l * l ^ M.α)⁻¹) L := fun l hl => by
      have h := length_rpow hM hb (hrate hl).1
      rw [(hrate hl).2] at h
      rw [ObsModel.invMobAt_eq, ← h]
    refine ContinuousOn.congr (((continuousOn_rateAt hM hb).mul (continuousOn_id.rpow_const fun l hl => Or.inl (ne_of_gt hl.1))).inv₀ fun l hl => ?_) e
    exact (mul_pos (hrate hl).1 (Real.rpow_pos_of_pos hl.1 _)).ne'

end Phi44Eps.Proofs
