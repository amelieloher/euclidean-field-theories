module

public import Phi44.Proofs.S8b.Tangent.Implicit
public import Phi44.Proofs.S8b.Tangent.Chart
public import Phi44.Statements.S8b.MovingStop
import Phi44.Proofs.S8b.Shoot.StopGeometry
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! Continuation of the zero-defect graph to nearby stops, including the
one-sided endpoints in paper line 2381. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology ContDiff

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- A zero branch inside the common band and walls is the unique tuned
branch, locally on the full closed interval. -/
public theorem tangent_continue_stop {θ g Cbar K' : ℝ} (s : Stop b θ M)
    {l : ℝ} {Λ : ℝ → ℝ}
    (hΛ : ∀ u ∈ Icc (θ / (b : ℝ) ^ 2) θ, IsStopMass b Q M θ g s.n u Cbar K' (Λ u))
    (hunique : ∀ u ∈ Icc (θ / (b : ℝ) ^ 2) θ,
      ∃! q, IsStopMass b Q M θ g s.n u Cbar K' q)
    (hl : Λ s.θ' = l)
    (hband : |l - bandCentre (s.sched 0)| < Cbar * g)
    {V R G : ℕ → ℝ × ℝ → ℝ}
    (hcharts : ∀ m ≤ s.n,
      ContinuousAt (R m) (l,s.θ') ∧
      ∀ᶠ p in 𝓝 (l,s.θ'), p.2 ∈ Icc (θ / (b : ℝ) ^ 2) θ →
        IsCoords b m (levelSide Q b M m) θ (schedAt b s.n p.2 m)
          (flowEnergy b Q M p.1 g m) (V m p) (R m p) (G m p))
    (hwalls : ∀ m ≤ s.n, |R m (l,s.θ')| < K' * couplingScale g m ^ 2)
    (hr : R s.n (l,s.θ') = 0)
    (hθ : θ ≤ 1) {X Y : ℝ}
    (hX : X ≠ 0) (hR : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => R s.n (p.2,p.1)) (s.θ',l))
    (hbare : HasDerivAt (fun u => R s.n (u,s.θ')) X l)
    (htd : HasDerivAt (fun u => R s.n (l,u)) Y s.θ') :
    ContDiffWithinAt ℝ 1 Λ (Icc (θ / (b : ℝ) ^ 2) θ) s.θ' ∧
      HasDerivWithinAt Λ (-Y / X) (Icc (θ / (b : ℝ) ^ 2) θ) s.θ' := by
  let I := Icc (θ / (b : ℝ) ^ 2) θ
  obtain ⟨ψ, hψ₀, hψ, _, hψroot, hψder⟩ := tangent_implicit_graph hR hX hbare
  have hedge : HasDerivAt ψ (-Y / X) s.θ' := by
    simpa only [id_eq] using hψder id s.θ' Y 1 rfl (hasDerivAt_id _) htd
  have hψt : Tendsto (fun u : ℝ => (ψ u,u)) (𝓝 s.θ') (𝓝 (l,s.θ')) := by
    rw [← hψ₀]
    exact (hψ.continuousAt.prodMk continuousAt_id).tendsto
  have hw (m : ℕ) (hm : m ≤ s.n) :
      ∀ᶠ u in 𝓝 s.θ', |R m (ψ u,u)| < K' * couplingScale g m ^ 2 := by
    exact hψt.eventually (((hcharts m hm).1.abs).eventually (Iio_mem_nhds (hwalls m hm)))
  have hmall : ∀ᶠ u in 𝓝 s.θ', ∀ m ≤ s.n,
      |R m (ψ u,u)| < K' * couplingScale g m ^ 2 ∧
      (u ∈ I → IsCoords b m (levelSide Q b M m) θ (schedAt b s.n u m)
          (flowEnergy b Q M (ψ u) g m) (V m (ψ u,u)) (R m (ψ u,u)) (G m (ψ u,u))) := by
    classical
    have hh : ∀ m ∈ Finset.range (s.n + 1), ∀ᶠ u in 𝓝 s.θ',
        |R m (ψ u,u)| < K' * couplingScale g m ^ 2 ∧
        (u ∈ I → IsCoords b m (levelSide Q b M m) θ (schedAt b s.n u m)
          (flowEnergy b Q M (ψ u) g m) (V m (ψ u,u)) (R m (ψ u,u)) (G m (ψ u,u))) := by
      intro m hm
      have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      exact (hw m hm').and (hψt.eventually (hcharts m hm').2)
    exact ((Filter.eventually_all_finset (Finset.range (s.n + 1))).mpr hh).mono fun u hu m hm =>
      hu m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have hcentre : ContinuousAt (fun u => bandCentre (schedAt b s.n u 0)) s.θ' := by
    have ht := shooting_sched_mem s (Nat.zero_le s.n)
    have hd : 1 - s.sched 0 / 64 ≠ 0 := by
      linarith only [ht.2, hθ]
    unfold bandCentre
    change ContinuousAt (fun u => schedAt b s.n u 0 / (1 - schedAt b s.n u 0 / 64)) s.θ'
    apply ContinuousAt.div
    · unfold schedAt
      fun_prop
    · unfold schedAt
      fun_prop
    · exact hd
  have hband' : ∀ᶠ u in 𝓝 s.θ', |ψ u - bandCentre (schedAt b s.n u 0)| < Cbar * g := by
    have hh : |ψ s.θ' - bandCentre (schedAt b s.n s.θ' 0)| < Cbar * g := by
      rw [hψ₀]
      exact hband
    exact ((hψ.continuousAt.sub hcentre).abs).eventually
      (show ∀ᶠ u in 𝓝 |ψ s.θ' - bandCentre (schedAt b s.n s.θ' 0)|, u < Cbar * g from Iio_mem_nhds hh)
  have heq : Λ =ᶠ[𝓝[I] s.θ'] ψ := by
    filter_upwards [hband'.filter_mono nhdsWithin_le_nhds, hmall.filter_mono nhdsWithin_le_nhds,
      hψroot.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hm hz huI
    have hzero : R s.n (ψ u,u) = 0 := hz.trans hr
    have hmass : IsStopMass b Q M θ g s.n u Cbar K' (ψ u) := by
      refine ⟨⟨hu.le, fun m hm' => ?_⟩, ?_⟩
      · obtain ⟨hwall, hcoord⟩ := hm m hm'
        have hh := abs_le.mp hwall.le
        exact ⟨_, _, _, hcoord huI, by simpa only [zero_mul, neg_zero, zero_sub] using hh.1, hh.2⟩
      · have hh := (hm s.n le_rfl).2 huI
        have hlast : schedAt b s.n u s.n = u := by simp [schedAt]
        rw [hlast, hzero] at hh
        exact ⟨_, _, hh⟩
    obtain ⟨x, _, hx⟩ := hunique u huI
    exact (hx _ (hΛ u huI)).trans (hx _ hmass).symm
  have hsI : s.θ' ∈ I := ⟨s.lower,s.upper⟩
  exact ⟨hψ.contDiffWithinAt.congr_of_eventuallyEq heq (by rw [hl, hψ₀]),
    hedge.hasDerivWithinAt.congr_of_eventuallyEq heq (by rw [hl, hψ₀])⟩

end Phi44.Proofs
