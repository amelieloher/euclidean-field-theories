module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.Order.Compact
import KPZ.Proofs.Sec05.Contacts.Laplacian
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Maximum principle on a compact parabolic cylinder

The first-extremum argument follows EllipticRegularityLean,
`PDE.parabolic_weak_max_principle`. The hypotheses here allow slice-wise
spatial regularity, separate time derivatives, and continuity at the top time.
The spatial derivative test uses Mathlib's basis-independent Laplacian.
-/

open Filter InnerProductSpace Laplacian Set
open scoped Topology

namespace KPZ.Contacts

private theorem second_direction_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) (v : E) :
    iteratedFDeriv ℝ 2 f x ![v, v] ≤ 0 := by
  let a := fun s : ℝ => x + s • v
  let g := f ∘ a
  have ha0 : a 0 = x := by simp [a]
  have hac : ContinuousAt a 0 := by dsimp [a]; fun_prop
  have ht : Tendsto a (𝓝 0) (𝓝 x) := ha0 ▸ hac
  have hdd : deriv (deriv g) 0 = iteratedFDeriv ℝ 2 f x ![v, v] :=
    contact_line_second hf v
  have hgm : IsLocalMax g 0 := by
    filter_upwards [ht.eventually hmax] with s hs
    simpa only [g, Function.comp_apply, ha0] using hs
  by_contra hn
  have hgmin : IsLocalMin g 0 :=
    isLocalMin_of_deriv_deriv_pos (hdd ▸ lt_of_not_ge hn) hgm.deriv_eq_zero
      (hf.continuousAt.comp_of_eq hac ha0)
  have hc : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hgmin, hgm] with s hmin hmax'
    exact le_antisymm hmax' hmin
  have hzero : deriv g =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    simpa only [deriv_const'] using hc.deriv
  rw [← hdd, hzero.deriv_eq, deriv_const] at hn
  exact hn le_rfl

/-- At a local maximum of a twice differentiable function, its Laplacian is nonpositive. -/
public theorem laplacian_nonpos_at_contact_max {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) : Δ f x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonpos fun i _ => second_direction_nonpos hf hmax (stdOrthonormalBasis ℝ E i)

private theorem time_derivative_nonneg {g : ℝ → ℝ} {g' a b t : ℝ}
    (hg : HasDerivAt g g' t) (ha : a < t) (hb : t ≤ b)
    (hmax : IsMaxOn g (Icc a b) t) : 0 ≤ g' := by
  have hdir : -(t - a) ∈ posTangentConeAt (Icc a b) t := by
    apply mem_posTangentConeAt_of_segment_subset
    intro z hz
    have he : t + -(t - a) = a := by ring
    rw [he, segment_symm, segment_eq_Icc ha.le] at hz
    exact ⟨hz.1, hz.2.trans hb⟩
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hg.hasDerivWithinAt.hasFDerivWithinAt hdir
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h
  exact nonneg_of_mul_nonpos_right h (by linarith only [ha])

/-- Comparison from the initial and lateral boundary of a compact cylinder.

At an interior spatial maximum, the differential inequality must imply a
nonpositive time derivative. For a parabolic subsolution this follows from
the nonnegative diffusion coefficients and the vanishing spatial gradient.
-/
public theorem contact_parabolic_maximum {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {a b : ℝ}
    {f : ℝ × X → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ K))
    (hbot : ∀ x ∈ K, f (a, x) ≤ 0)
    (hside : ∀ t ∈ Icc a b, ∀ x ∈ K, x ∉ interior K → f (t, x) ≤ 0)
    (hder : ∀ t ∈ Ioo a b, ∀ x ∈ interior K, ∃ d : ℝ,
      HasDerivAt (fun s => f (s, x)) d t ∧ (IsLocalMax (fun y => f (t, y)) x → d ≤ 0)) :
    ∀ q ∈ Icc a b ×ˢ K, f q ≤ 0 := by
  have hpre (t : ℝ) (ht : t ∈ Ico a b) (x : X) (hx : x ∈ K) : f (t, x) ≤ 0 := by
    by_contra! hpos
    have hta : a < t := by
      refine lt_of_le_of_ne ht.1 ?_
      rintro rfl
      exact (not_lt_of_ge (hbot x hx)) hpos
    let ε := f (t, x) / (2 * (t - a))
    have hε : 0 < ε := by dsimp [ε]; positivity
    let F := fun q : ℝ × X => f q - ε * (q.1 - a)
    have hF : ContinuousOn F (Icc a t ×ˢ K) :=
      (hf.mono (prod_mono (Icc_subset_Icc_right ht.2.le) Subset.rfl)).sub
        (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const))
    obtain ⟨⟨u, y⟩, ⟨hu, hy⟩, hm⟩ :=
      (isCompact_Icc.prod hK).exists_isMaxOn ⟨(t, x), ⟨⟨hta.le, le_rfl⟩, hx⟩⟩ hF
    have hFt : F (t, x) = f (t, x) / 2 := by dsimp [F, ε]; field_simp [sub_ne_zero.mpr hta.ne']; ring
    have hFm : 0 < F (u, y) := by
      have hh : F (t, x) ≤ F (u, y) := hm (show (t, x) ∈ Icc a t ×ˢ K from ⟨⟨hta.le, le_rfl⟩, hx⟩)
      rw [hFt] at hh
      exact (half_pos hpos).trans_le hh
    have hua : a < u := by
      refine lt_of_le_of_ne hu.1 ?_
      intro he
      simp only [← he, sub_self, mul_zero, sub_zero, F] at hFm
      exact (not_lt_of_ge (hbot y hy)) hFm
    have hub := hu.2.trans_lt ht.2
    have hyi : y ∈ interior K := by
      by_contra hn
      have hh := hside u ⟨hua.le, hub.le⟩ y hy hn
      exact (not_lt_of_ge (sub_nonpos_of_le
        (hh.trans (mul_nonneg hε.le (sub_nonneg.mpr hua.le))))) hFm
    have hloc : IsLocalMax (fun z => f (u, z)) y := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hyi] with z hz
      have hh := hm (show (u, z) ∈ Icc a t ×ˢ K from ⟨hu, hz⟩)
      exact (sub_le_sub_iff_right (ε * (u - a))).mp hh
    obtain ⟨d, hd, hn⟩ := hder u ⟨hua, hub⟩ y hyi
    have hFd : HasDerivAt (fun s => F (s, y)) (d - ε) u := by
      have hlin : HasDerivAt (fun s : ℝ => ε * (s - a)) ε u := by
        simpa only [mul_one, id_eq] using ((hasDerivAt_id u).sub_const a).const_mul ε
      convert hd.sub hlin using 1
    have htime := time_derivative_nonneg hFd hua hu.2
      (fun s hs => hm (show (s, y) ∈ Icc a t ×ˢ K from ⟨hs, hy⟩))
    linarith only [htime, hn hloc, hε]
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  rcases ht.2.lt_or_eq with hlt | rfl
  · exact hpre t ⟨ht.1, hlt⟩ x hx
  rcases ht.1.lt_or_eq with hab | he
  · have hc : ContinuousOn (fun s => f (s, x)) (Icc a t) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hs => ⟨hs, hx⟩)
    have hcl : t ∈ closure (Ico a t) := by rw [closure_Ico hab.ne]; exact ht
    let S := {s ∈ Icc a t | f (s, x) ≤ 0}
    have hs : IsClosed S := isClosed_Icc.isClosed_le hc continuousOn_const
    have hsub : Ico a t ⊆ S := fun _ h => ⟨⟨h.1, h.2.le⟩, hpre _ h x hx⟩
    exact (closure_minimal hsub hs hcl).2
  · change a = t at he
    rw [← he]
    exact hbot x hx

end KPZ.Contacts
