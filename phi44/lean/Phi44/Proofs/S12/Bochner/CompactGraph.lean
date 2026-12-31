module

public import Phi44.Proofs.S12.Bochner.Divergence
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.Sequences

/-! Compactly supported graph elements are approximated by convolution. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.Bochner

open OneForm

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem toLp_sum {α I : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype I]
    {a : I → α → ℂ} (ha : ∀ i, MemLp (a i) 2 μ) :
    (memLp_finsetSum Finset.univ (fun i _ => ha i)).toLp (fun z => ∑ i, a i z) =
      ∑ i, (ha i).toLp (a i) := by
  apply Lp.ext
  filter_upwards [(memLp_finsetSum Finset.univ (fun i _ => ha i)).coeFn_toLp,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => (ha i).toLp (a i)),
    eventually_all.mpr (fun i => (ha i).coeFn_toLp)] with z h1 h2 h3
  simp only [h1, h2, h3]

omit [Fintype X] [DecidableEq X] in
theorem compact_sum {I : Type*} (S : Finset I) {a : I → (X → ℝ) → ℂ}
    (ha : ∀ i ∈ S, HasCompactSupport (a i)) : HasCompactSupport (fun z => ∑ i ∈ S, a i z) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero (α := X → ℝ) (β := ℂ)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self _ _)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

@[expose] noncomputable def generator (H : (X → ℝ) → ℝ) (a : (X → ℝ) → ℂ) (z : X → ℝ) :=
  (∑ i, partialAt (partialAt a i) i z) - drift H (classicalGrad a) z

theorem generator_memLp {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    {a : (X → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    {μ : Measure (X → ℝ)} [IsFiniteMeasure μ] : MemLp (generator H a) 2 μ := by
  refine (continuous_finsetSum _ fun i _ =>
    (smoothPartial (smoothPartial ha i) i).continuous).memLp_of_hasCompactSupport ?_ |>.sub ?_
  · exact compact_sum _ fun i _ => compactPartial (compactPartial hc i) i
  · exact (continuous_finsetSum _ fun i _ => (smoothPartial hH i).continuous.smul
      (smoothPartial ha i).continuous).memLp_of_hasCompactSupport
        (compact_sum _ fun i _ => (compactPartial hc i).smul_left)

variable (X)

/-- The three components of the generator graph, as weighted L² classes. -/
abbrev GraphSpace (μ : Measure (X → ℝ)) :=
  Lp ℂ 2 μ × (X → Lp ℂ 2 μ) × Lp ℂ 2 μ

variable {X}

/-- The graph element associated to chosen scalar and gradient representatives. -/
@[expose] noncomputable def graph {μ : Measure (X → ℝ)}
    (a h : (X → ℝ) → ℂ) (G : (X → ℝ) → X → ℂ)
    (ha : MemLp a 2 μ) (hG : ∀ i, MemLp (fun z => G z i) 2 μ) (hh : MemLp h 2 μ) :
    GraphSpace X μ :=
  (ha.toLp a, fun i => (hG i).toLp (fun z => G z i), hh.toLp h)

omit [Fintype X] [DecidableEq X] in
theorem graph_congr {μ : Measure (X → ℝ)} {a a' h h' : (X → ℝ) → ℂ}
    {G G' : (X → ℝ) → X → ℂ}
    {ha : MemLp a 2 μ} {hG : ∀ i, MemLp (fun z => G z i) 2 μ} {hh : MemLp h 2 μ}
    {ha' : MemLp a' 2 μ} {hG' : ∀ i, MemLp (fun z => G' z i) 2 μ} {hh' : MemLp h' 2 μ}
    (ea : a = a') (eh : h = h') (eG : G = G') :
    graph a h G ha hG hh = graph a' h' G' ha' hG' hh' := by
  subst a' h' G'
  rfl

@[expose] noncomputable def smoothGraph {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H)
    (hd : HasGibbsDensity H) (a : (X → ℝ) → ℂ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    GraphSpace X (gibbsLaw H) :=
  letI : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  graph a (generator H a) (classicalGrad a) (smoothWeakGrad ha hc).1
    (smoothWeakGrad ha hc).2.1 (generator_memLp hH ha hc)

@[expose] def smoothGraphSet {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H) :
    Set (GraphSpace X (gibbsLaw H)) :=
  {u | ∃ a : (X → ℝ) → ℂ, ∃ (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a),
    smoothGraph hH hd a ha hc = u}

omit [Fintype X] [DecidableEq X] in
theorem graph_tendsto {μ : Measure (X → ℝ)}
    {a k : ℕ → (X → ℝ) → ℂ} {G : ℕ → (X → ℝ) → X → ℂ}
    {a₀ k₀ : (X → ℝ) → ℂ} {G₀ : (X → ℝ) → X → ℂ}
    {ha : ∀ n, MemLp (a n) 2 μ} {hG : ∀ n i, MemLp (fun z => G n z i) 2 μ}
    {hk : ∀ n, MemLp (k n) 2 μ}
    {ha₀ : MemLp a₀ 2 μ} {hG₀ : ∀ i, MemLp (fun z => G₀ z i) 2 μ} {hk₀ : MemLp k₀ 2 μ}
    (hA : Tendsto (fun n => (ha n).toLp (a n)) atTop (𝓝 (ha₀.toLp a₀)))
    (hV : ∀ i, Tendsto (fun n => (hG n i).toLp (fun z => G n z i)) atTop
      (𝓝 ((hG₀ i).toLp (fun z => G₀ z i))))
    (hK : Tendsto (fun n => (hk n).toLp (k n)) atTop (𝓝 (hk₀.toLp k₀))) :
    Tendsto (fun n => graph (a n) (k n) (G n) (ha n) (hG n) (hk n)) atTop
      (𝓝 (graph a₀ k₀ G₀ ha₀ hG₀ hk₀)) :=
  hA.prodMk_nhds ((tendsto_pi_nhds.mpr hV).prodMk_nhds hK)

omit [DecidableEq X] in
private theorem plainMollifyLimit {H : (X → ℝ) → ℝ}
    (hH : Continuous H) (hd : HasGibbsDensity H)
    {a : (X → ℝ) → ℂ} (ha : MemLp a 2 volume) (hc : HasCompactSupport a) :
    ∃ (hn : ∀ n, MemLp (mollify ((mollifier (X := X) n).normed volume) a) 2 (gibbsLaw H))
      (h₀ : MemLp a 2 (gibbsLaw H)),
      Tendsto (fun n => (hn n).toLp (mollify ((mollifier (X := X) n).normed volume) a)) atTop
        (𝓝 (h₀.toLp a)) := by
  obtain ⟨hn, h₀, ht⟩ := compactMollifyLimit (p := fun _ => 1) hH hd continuous_const ha hc
  exact ⟨fun n => by simpa only [one_smul] using hn n, by simpa only [one_smul] using h₀,
    by simpa only [one_smul] using ht⟩

theorem compactGraph_mem_closure {H : (X → ℝ) → ℝ} (hH : ContDiff ℝ ∞ H) (hd : HasGibbsDensity H)
    {a k : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ}
    (ha : IsWeakGrad (gibbsLaw H) a G) (hdiv : WeakDiv G k) (hk : MemLp k 2 (gibbsLaw H))
    (hac : HasCompactSupport a) (hGc : ∀ i, HasCompactSupport (fun z => G z i))
    (hkc : HasCompactSupport k) (hk' : MemLp (fun z => k z - drift H G z) 2 (gibbsLaw H)) :
    graph a (fun z => k z - drift H G z) G ha.1 ha.2.1 hk' ∈ closure (smoothGraphSet hH hd) := by
  let μ := gibbsLaw H
  let : IsProbabilityMeasure μ := hd.isProbabilityMeasure
  let ρ := fun n => (mollifier n).normed (volume : Measure (X → ℝ))
  have hρ (n : ℕ) : ContDiff ℝ ∞ (ρ n) := (mollifier n).contDiff_normed
  have hρc (n : ℕ) : HasCompactSupport (ρ n) := (mollifier n).hasCompactSupport_normed
  let aN := fun n => mollify (ρ n) a
  let gN := fun n z i => mollify (ρ n) (fun y => G y i) z
  let kN := fun n => mollify (ρ n) k
  have haV := gibbsMemLpCompact hH.continuous hd ha.1 hac
  have hgV (i : X) := gibbsMemLpCompact hH.continuous hd (ha.2.1 i) (hGc i)
  have hkV := gibbsMemLpCompact hH.continuous hd hk hkc
  have haN (n : ℕ) := mollifySmooth (hρ n) (hρc n) (haV.locallyIntegrable (by norm_num))
  have haNc (n : ℕ) := mollifyCompact (hρc n) hac
  have hgrad (n : ℕ) : classicalGrad (aN n) = gN n := by
    funext z i
    exact mollifyPartial (hρ n) (hρc n) (haV.locallyIntegrable (by norm_num)) ha i z
  have hgen (n : ℕ) : generator H (aN n) = fun z => kN n z - drift H (gN n) z := by
    funext z
    have hg (i : X) : partialAt (aN n) i = fun y => gN n y i := by
      funext y
      exact congrFun (congrFun (hgrad n) y) i
    simp only [generator, hgrad, hg]
    rw [mollify_div (hρ n) (hρc n) (fun i => (hgV i).locallyIntegrable (by norm_num)) hdiv z]
  obtain ⟨hAm, _, hAt⟩ := plainMollifyLimit hH.continuous hd haV hac
  obtain ⟨hKm, _, hKt⟩ := plainMollifyLimit hH.continuous hd hkV hkc
  have hGm (i : X) := plainMollifyLimit hH.continuous hd (hgV i) (hGc i)
  have hDm (i : X) := compactMollifyLimit hH.continuous hd (smoothPartial hH i).continuous (hgV i) (hGc i)
  choose hGN hG₀ hGt using hGm
  choose hDN hD₀ hDt using hDm
  have hdt := tendsto_finsetSum Finset.univ (fun i _ => hDt i)
  simp_rw [← toLp_sum] at hdt
  have htt := hKt.sub hdt
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n => smoothGraph hH hd (aN n) (haN n) (haNc n), fun n => ⟨_, _, _, rfl⟩, ?_⟩
  have hT := graph_tendsto hAt hGt (by
    simp only [← MemLp.toLp_sub] at htt
    exact htt)
  have he (n : ℕ) :
      smoothGraph hH hd (aN n) (haN n) (haNc n) =
        graph (aN n) (kN n - drift H (gN n)) (gN n) (hAm n) (fun i => hGN i n)
          ((hKm n).sub (memLp_finsetSum _ fun i _ => hDN i n)) :=
    graph_congr rfl (hgen n) (hgrad n)
  exact (hT.congr fun n => (he n).symm)

end Phi44.Proofs.Bochner
