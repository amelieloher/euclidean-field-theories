module

public import SigmaModel.Statements.Bg.Complex.Hurwitz
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Hurwitz's theorem for entire functions

Proves `Hurwitz.Stmt` used at L6426, L6436, L6462, L6491, L6497 and L6519.
The proof ports the
one-variable argument from the Lee–Yang part of a companion φ⁴ formalization,
`lean/Phi44Eps/Proofs/Foundations/LeeYang/Hurwitz.lean`.

-/

public section

open Filter Set Metric Topology

namespace SigmaModel.Bg

private theorem lowerAtCenter {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {x : ℂ} {r m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hnz : ∀ y ∈ closedBall x r, F y ≠ 0) (hb : ∀ y ∈ sphere x r, m ≤ ‖F y‖) :
    m ≤ ‖F x‖ := by
  have hc : closure (ball x r) = closedBall x r := closure_ball x hr.ne'
  have hi : DiffContOnCl ℂ (fun y => (F y)⁻¹) (ball x r) :=
    hF.diffContOnCl.inv (fun y hy => hnz y (hc ▸ hy))
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hi
    (C := m⁻¹) (fun y hy => ?_) (subset_closure (mem_ball_self hr))
  · rw [norm_inv] at hh
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hnz x (mem_closedBall_self hr.le))) hm).mp hh
  rw [frontier_ball x hr.ne'] at hy
  rw [norm_inv]
  exact (inv_le_inv₀ (hm.trans_le (hb y hy)) hm).mpr (hb y hy)

private theorem sphereInOpenWithNoZeros {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a x : ℂ} (ha : f a ≠ 0) {U : Set ℂ} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ r > 0, closedBall x r ⊆ U ∧ ∀ y ∈ sphere x r, f y ≠ 0 := by
  have hana : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hiso : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
    rcases (hana x (mem_univ x)).eventually_eq_zero_or_eventually_ne_zero with he | he
    · exact (ha (hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ x) he (mem_univ a))).elim
    · exact he
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨δ, hδ, hδnz⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
  let r := min R δ / 2
  have hr : 0 < r := half_pos (lt_min hR hδ)
  have hrR : r < R := (half_lt_self (lt_min hR hδ)).trans_le (min_le_left _ _)
  have hrδ : r < δ := (half_lt_self (lt_min hR hδ)).trans_le (min_le_right _ _)
  refine ⟨r, hr, (closedBall_subset_ball hrR).trans hsub, fun y hy => ?_⟩
  have hd := mem_sphere.mp hy
  exact hδnz (hd.trans_lt hrδ) (mem_compl_singleton_iff.mpr (dist_pos.mp (hd ▸ hr)))


theorem Hurwitz.proof : Hurwitz.Stmt := by
  intro ι l _ U hU F f hF hlim hnz ⟨a, ha⟩ x hx
  have hf : Differentiable ℂ f := by
    rw [← differentiableOn_univ]
    exact (tendstoLocallyUniformlyOn_univ.mpr hlim).differentiableOn
      (Eventually.of_forall fun i => (hF i).differentiableOn) isOpen_univ
  obtain ⟨r, hr, hclosed, hsp⟩ := sphereInOpenWithNoZeros hf ha hU hx
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere x r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hf.continuous.norm.continuousOn
  have hm : 0 < ‖f y‖ / 2 := half_pos (norm_pos_iff.mpr (hsp y hy))
  have hunif := (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim)
    (sphere x r) (isCompact_sphere _ _)
  have hb : ∀ᶠ i in l, ‖f y‖ / 2 ≤ ‖F i x‖ := by
    filter_upwards [hnz, Metric.tendstoUniformlyOn_iff.mp hunif _ hm] with i hn hnear
    refine lowerAtCenter (hF i) hr hm (fun z hz => hn z (hclosed hz)) fun z hz => ?_
    have h₁ : ‖f y‖ ≤ ‖f z‖ := hmin hz
    have h₂ := norm_le_insert' (f z) (F i z)
    have h₃ := hnear z hz
    rw [dist_eq_norm] at h₃
    linarith only [h₁, h₂, h₃]
  have hpt := hlim.tendstoLocallyUniformlyOn (s := univ) |>.tendsto_at (mem_univ x)
  exact norm_pos_iff.mp (hm.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds hpt.norm hb))


/-- Apply the one-variable theorem to the affine line through the test point and
the nonvanishing witness. This is the restriction used at L6519–L6521. -/
theorem HurwitzTube.proof : HurwitzTube.Stmt := by
  intro ι E _ _ l _ U hU F f hF hlim hnz ⟨w, hw⟩ z hz
  let L : ℂ → E := fun s => z + s • (w - z)
  have hL : Differentiable ℂ L := by fun_prop
  have h := @Hurwitz.proof ι l _ (L ⁻¹' U) (hU.preimage hL.continuous)
    (fun i s => F i (L s)) (fun s => f (L s))
    (fun i => (hF i).comp hL) (hlim.comp L hL.continuous)
    (hnz.mono fun i hi s hs => hi _ hs)
    ⟨1, by simpa [L] using hw⟩ 0 (by simpa [L] using hz)
  simpa [L] using h

end SigmaModel.Bg
