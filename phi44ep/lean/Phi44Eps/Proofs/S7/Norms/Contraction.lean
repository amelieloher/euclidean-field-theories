module

public import Phi44Eps.Proofs.S7.Norms.Family
public import Phi44Eps.Statements.S7.WeakStatements

/-!
# The upper right derivative of the norm of a class of test functions

Paper `paper/phi44eps.tex`, lines 2119–2143 (Lemma 7.10), for a general family of weights `E r` with `R ∂_R E_R = κ ∑_i (J_i - E_R) - a E_R + F`, where the measures `J_i` (the jumps) have
integrals at most the norm of `E_R`. The bracket at line 2137 is an average, and the change of the unit of length gives the additional contraction `b`.
-/

public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.NormFlow

variable {m : ℕ} {R : ℝ} {T : Set ((Fin m → Space) → ℝ)} {θ : ℝ → ℝ} {E : ℝ → (Fin m → Site) → ℝ}

private theorem tendsto_ratio (hR : 0 < R) : Tendsto (fun r => R / r) (𝓝 R) (𝓝 1) := by
  have h : ContinuousAt (fun r : ℝ => R / r) R := continuousAt_const.div continuousAt_id hR.ne'
  simpa only [ContinuousAt, div_self hR.ne'] using h

private theorem tendsto_ratio' (hR : 0 < R) : Tendsto (fun r => r / R) (𝓝 R) (𝓝 1) := by
  have h : ContinuousAt (fun r : ℝ => r / R) R := continuousAt_id.div_const R
  simpa only [ContinuousAt, div_self hR.ne'] using h

/-- The norms are continuous in the length (line 2143). -/
theorem classNorm_continuousAt (hT : IsTestClass T θ) (hR : 0 < R) (hE : MomentLip R E) (hθ : Tendsto θ (𝓝 1) (𝓝 1)) :
    ContinuousAt (fun r => classNorm T r (E r)) R := by
  obtain ⟨S, hS⟩ := hE.momentNorm_sub_le
  have hm := hE.hasMoment
  have hmR := hm.self_of_nhds
  set N := classNorm T R (E R) with hN
  set C := growthConst m R with hC
  have hC0 : 0 ≤ C := growthConst_nonneg hR
  have hpos : ∀ᶠ r in 𝓝 R, 0 < r := lt_mem_nhds hR
  have herr : Tendsto (fun r => C * (|r - R| * S)) (𝓝 R) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => |r - R|) (𝓝 R) (𝓝 0) := by
      simpa using ((continuous_id.sub continuous_const).abs.tendsto R : Tendsto (fun r : ℝ => |r - R|) (𝓝 R) (𝓝 |R - R|))
    simpa using (h.mul_const S).const_mul C
  have h1 := hθ.comp (tendsto_ratio hR)
  have h2 := hθ.comp (tendsto_ratio' hR)
  have hup : Tendsto (fun r => θ (R / r) * (N + C * (|r - R| * S))) (𝓝 R) (𝓝 N) := by
    simpa using h1.mul (herr.const_add N)
  have hlow : Tendsto (fun r => (N - C * (|r - R| * S)) / θ (r / R)) (𝓝 R) (𝓝 N) := by
    have h := (herr.const_sub N).div h2 one_ne_zero
    rw [sub_zero, div_one] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hS, hm, hpos] with r hS hr h0
    have hle := hT.classNorm_le_add hR hmR hr
    have hsymm : momentNorm (fun x => E R x - E r x) = momentNorm fun x => E r x - E R x := by simp only [momentNorm, abs_sub_comm]
    have hsc := hT.classNorm_scale h0 hR hr
    rw [div_le_iff₀ (hT.scale_pos _ (div_pos h0 hR)), mul_comm]
    rw [hsymm] at hle
    linarith [mul_le_mul_of_nonneg_left hS hC0]
  · filter_upwards [hS, hm, hpos] with r hS hr h0
    refine (hT.classNorm_scale hR h0 hr).trans (mul_le_mul_of_nonneg_left ?_ (hT.scale_pos _ (div_pos hR h0)).le)
    linarith [hT.classNorm_le_add hR hr hmR, mul_le_mul_of_nonneg_left hS hC0]

/-- The first order expansion of the norm (lines 2130–2141). -/
theorem classNorm_upperRightDeriv (hT : IsTestClass T θ) (hR : 0 < R) (hE : MomentLip R E) {J : Fin m → (Fin m → Site) → ℝ} {F : (Fin m → Site) → ℝ} {κ a b : ℝ}
    (hκ : 0 ≤ κ) (hd : ∀ x, HasDerivAt (fun r => E r x) (R⁻¹ * (κ * ∑ i, (J i x - E R x) - a * E R x + F x)) R)
    (hJ : ∀ i, HasMoment (J i)) (hJT : ∀ i, ∀ f ∈ T, shapeIntegral R (J i) f ≤ classNorm T R (E R)) (hF : HasMoment F)
    (hθ : Tendsto θ (𝓝 1) (𝓝 1)) (hθ' : Tendsto (fun r => (r - R)⁻¹ * (θ (R / r) - 1)) (𝓝[>] R) (𝓝 (-(R⁻¹ * b)))) :
    UpperRightDerivLE (fun r => classNorm T r (E r)) R (R⁻¹ * (-(a + b) * classNorm T R (E R) + classNorm T R F)) := by
  set D : (Fin m → Site) → ℝ := fun x => R⁻¹ * (κ * ∑ i, (J i x - E R x) - a * E R x + F x) with hDdef
  obtain ⟨hD, hq, ht⟩ := hE.derivative hd
  have hm := hE.hasMoment
  have hmR := hm.self_of_nhds
  set N := classNorm T R (E R) with hN
  set L := classNorm T R F with hL
  set C := growthConst m R with hC
  have hN0 : 0 ≤ N := classNorm_nonneg _ _ _
  have hL0 : 0 ≤ L := classNorm_nonneg _ _ _
  have hC0 : 0 ≤ C := growthConst_nonneg hR
  let δ (r : ℝ) : ℝ := momentNorm fun x => quotient E R r x - D x
  have hright : 𝓝[>] R ≤ 𝓝[≠] R := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  have hδ : Tendsto δ (𝓝[>] R) (𝓝 0) := ht.mono_left hright
  -- the integral of the derivative
  have hint (f : (Fin m → Space) → ℝ) (hf : f ∈ T) : shapeIntegral R D f =
      R⁻¹ * (κ * ∑ i, (shapeIntegral R (J i) f - shapeIntegral R (E R) f) - a * shapeIntegral R (E R) f + shapeIntegral R F f) := by
    have hg := hT.growth f hf
    have h1 (i : Fin m) : HasMoment fun x => J i x - E R x := (hJ i).sub hmR
    have h2 : HasMoment fun x => ∑ i, (J i x - E R x) := HasMoment.sum univ fun i _ => h1 i
    rw [hDdef, shapeIntegral_const_mul, shapeIntegral_add hR hg ((h2.const_mul κ).sub (hmR.const_mul a)) hF,
      shapeIntegral_sub hR hg (h2.const_mul κ) (hmR.const_mul a), shapeIntegral_const_mul, shapeIntegral_const_mul,
      shapeIntegral_sum hR hg univ fun i _ => h1 i]
    simp only [fun i => shapeIntegral_sub hR hg (hJ i) hmR]
  -- the bound before the change of unit
  have hsmall : ∀ᶠ r in 𝓝[>] R, 0 ≤ 1 - (r - R) * (R⁻¹ * (a + κ * m)) ∧ 0 ≤ N * (1 - (r - R) * (R⁻¹ * a)) := by
    have hl (c : ℝ) : ∀ᶠ r in 𝓝[>] R, 0 ≤ 1 - (r - R) * c := by
      have h : Tendsto (fun r : ℝ => 1 - (r - R) * c) (𝓝 R) (𝓝 1) := by
        have h : Continuous fun r : ℝ => 1 - (r - R) * c := by fun_prop
        simpa using h.tendsto R
      exact ((h.eventually (lt_mem_nhds one_pos)).mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
    filter_upwards [hl (R⁻¹ * (a + κ * m)), hl (R⁻¹ * a)] with r h1 h2
    exact ⟨h1, mul_nonneg hN0 h2⟩
  have hbound : ∀ᶠ r in 𝓝[>] R, classNorm T R (E r) ≤ N + (r - R) * (R⁻¹ * (-a * N + L) + C * δ r) := by
    filter_upwards [hq.filter_mono hright, hm.filter_mono nhdsWithin_le_nhds, hsmall, self_mem_nhdsWithin] with r hq hr hs hrR
    have ht0 : 0 < r - R := sub_pos.2 hrR
    have hδ0 : 0 ≤ δ r := momentNorm_nonneg _
    have hR' : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
    refine classNorm_le ?_ fun f hf => ?_
    · have h1 : 0 ≤ (r - R) * (R⁻¹ * L + C * δ r) := by positivity
      linarith [hs.2]
    · have hg := hT.growth f hf
      have he : shapeIntegral R (quotient E R r) f = (r - R)⁻¹ * (shapeIntegral R (E r) f - shapeIntegral R (E R) f) := by
        rw [← shapeIntegral_sub hR hg hr hmR, ← shapeIntegral_const_mul]
        rfl
      have h1 := (le_abs_self _).trans (abs_shapeIntegral_le hR hg (hq.sub hD))
      rw [shapeIntegral_sub hR hg hq hD, he, sub_le_iff_le_add, inv_mul_le_iff₀ ht0, sub_le_iff_le_add, hint f hf] at h1
      have h2 : ∑ i, (shapeIntegral R (J i) f - shapeIntegral R (E R) f) ≤ m * (N - shapeIntegral R (E R) f) := by
        refine (sum_le_sum fun i _ => sub_le_sub_right (hJT i f hf) _).trans_eq ?_
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h3 := hT.le_classNorm hR hF hf
      have h4 := mul_le_mul_of_nonneg_left (hT.le_classNorm hR hmR hf) hs.1
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hκ) (mul_nonneg ht0.le hR')
      have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg ht0.le hR')
      refine h1.trans ?_
      change (r - R) * (C * δ r + _) + _ ≤ _
      linarith only [h4, h5, h6]
  -- the slope
  have hθ1 : Tendsto (fun r => θ (R / r)) (𝓝[>] R) (𝓝 1) := (hθ.comp (tendsto_ratio hR)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r => (r - R)⁻¹ * (θ (R / r) - 1) * N + θ (R / r) * (R⁻¹ * (-a * N + L) + C * δ r)) (𝓝[>] R)
      (𝓝 (R⁻¹ * (-(a + b) * N + L))) := by
    have h := (hθ'.mul_const N).add (hθ1.mul ((hδ.const_mul C).const_add (R⁻¹ * (-a * N + L))))
    convert h using 2
    ring
  intro c' hc'
  filter_upwards [hlim.eventually (gt_mem_nhds hc'), hbound, hm.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h1 h2 hr hrR
  refine lt_of_le_of_lt ?_ h1
  have ht0 : 0 < r - R := sub_pos.2 hrR
  have hr0 : 0 < r := hR.trans hrR
  have h3 := (hT.classNorm_scale hR hr0 hr).trans (mul_le_mul_of_nonneg_left h2 (hT.scale_pos _ (div_pos hR hr0)).le)
  rw [slope_def_field, div_le_iff₀ ht0]
  have h4 : ((r - R)⁻¹ * (θ (R / r) - 1) * N + θ (R / r) * (R⁻¹ * (-a * N + L) + C * δ r)) * (r - R) =
      θ (R / r) * (N + (r - R) * (R⁻¹ * (-a * N + L) + C * δ r)) - N := by
    field_simp
    ring
  rw [h4]
  exact sub_le_sub_right h3 _

end Phi44Eps.Proofs.NormFlow
