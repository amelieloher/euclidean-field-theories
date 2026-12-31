module

public import Phi44.Statements.S1314.InfVol
import Phi44.Proofs.S1314.Analytic.Momentum
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Uniform convergence over torus momenta in a compact set

The sequential formulation of Lemma 13.7 gives the uniform volume limits
used in paper line 4958. A putative bad subsequence is extended to a full
approximating sequence by filling its complement with rounded momenta.
-/

open Filter Topology

namespace Phi44.Proofs

/-- A limit holding along every sequence of approximating torus momenta
holds uniformly over the torus momenta in any compact subset of the
Brillouin zone, when the limiting function is continuous there. -/
public theorem ou_uniform_momentum_limit
    (N : ℕ → ℕ) [∀ M, NeZero (N M)]
    (hN : Tendsto (fun M => (N M : ℝ)) atTop atTop)
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) (hKB : K ⊆ brillouinZone)
    (F : ∀ M, TorusSite (N M) → ℝ) (f : (Fin 4 → ℝ) → ℝ) (hf : ContinuousOn f K)
    (hLim : ∀ p ∈ K, ∀ k : ∀ M, TorusSite (N M),
      Tendsto (fun M => torusMomentumBZ (k M)) atTop (𝓝 p) →
        Tendsto (fun M => F M (k M)) atTop (𝓝 (f p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ j : TorusSite (N M), torusMomentumBZ j ∈ K →
      |F M j - f (torusMomentumBZ j)| < ε := by
  classical
  by_contra! hBad
  have hFreq : ∃ᶠ M in atTop, ∃ j : TorusSite (N M), torusMomentumBZ j ∈ K ∧
      ε ≤ |F M j - f (torusMomentumBZ j)| := by
    exact hBad
  obtain ⟨m, hm, hk⟩ := extraction_of_frequently_atTop hFreq
  choose j hjK hjBad using hk
  let q := fun n => torusMomentumBZ (j n)
  obtain ⟨p, hp, n, hn, hq⟩ := hK.tendsto_subseq (x := q) hjK
  let d := m ∘ n
  have hd : StrictMono d := hm.comp hn
  obtain ⟨j₀, hj₀⟩ := exists_torusMomentumBZ_tendsto N hN (hKB hp)
  let k (M : ℕ) : TorusSite (N M) :=
    if h : M ∈ Set.range d then h.choose_spec ▸ j (n h.choose) else j₀ M
  have hcast (i l : ℕ) (e : d l = d i) :
      (e ▸ j (n l) : TorusSite (N (d i))) = j (n i) := by
    have hh := hd.injective e
    subst l
    rfl
  have hkEq (i : ℕ) : k (d i) = j (n i) := by
    have hi : d i ∈ Set.range d := ⟨i, rfl⟩
    unfold k
    rw [dite_eq_left hi]
    exact hcast i hi.choose hi.choose_spec
  have hqEq (i : ℕ) : torusMomentumBZ (k (d i)) = q (n i) := by rw [hkEq]
  have hkt : Tendsto (fun M => torusMomentumBZ (k M)) atTop (𝓝 p) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hj₀ δ hδ)
    obtain ⟨b, hb⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hq δ hδ)
    apply eventually_atTop.mpr
    refine ⟨max b₀ (d b), fun M hM => ?_⟩
    by_cases h : M ∈ Set.range d
    · obtain ⟨i, rfl⟩ := h
      rw [hqEq]
      exact hb i (hd.le_iff_le.mp ((le_max_right b₀ (d b)).trans hM))
    · have he : k M = j₀ M := dite_eq_right h
      rw [he]
      exact hb₀ M ((le_max_left b₀ (d b)).trans hM)
  have hFt := (hLim p hp k hkt).comp hd.tendsto_atTop
  have hft : Tendsto (fun i => f (q (n i))) atTop (𝓝 (f p)) :=
    (hf p hp).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (q ∘ n)
      hq (Eventually.of_forall fun i => hjK (n i)))
  have ht := (hFt.sub hft).abs
  simp only [sub_self, abs_zero] at ht
  have hSmall := ht.eventually (gt_mem_nhds hε)
  have hNever : ∀ᶠ i in atTop, ε ≤ |F (d i) (k (d i)) - f (q (n i))| :=
    Eventually.of_forall fun i => by rw [hkEq]; exact hjBad (n i)
  have hFalse : ∀ᶠ _ : ℕ in atTop, False :=
    (hSmall.and hNever).mono fun _ h => (not_lt_of_ge h.2) h.1
  obtain ⟨i, hi⟩ := eventually_atTop.mp hFalse
  exact hi i le_rfl

end Phi44.Proofs
