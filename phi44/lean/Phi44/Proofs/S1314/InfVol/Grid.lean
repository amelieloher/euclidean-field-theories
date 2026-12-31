module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sequences
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# The diagonal limit on the momentum grids

The sequential limit of paper line 4703 yields local control near each
momentum, continuity of the limit, and uniform convergence on compact grids.
-/

public section

open Filter Set
open scoped Topology

namespace Phi44.Proofs.InfVol

variable {E Y : Type*} [MetricSpace E] [MetricSpace Y]
variable {J : ℕ → Type*} {K : Set E} {q : ∀ M, J M → E}
variable {f : ∀ M, J M → Y} {F : E → Y}

/-- A sequence on an increasing subsequence of grids can be inserted into a
full sequence with the same momentum limit. -/
private theorem extend_subsequence {p : E} (a : ∀ M, J M)
    (ha : Tendsto (fun M => q M (a M)) atTop (𝓝 p))
    {u : ℕ → ℕ} (hu : StrictMono u) (b : ∀ n, J (u n))
    (hb : Tendsto (fun n => q (u n) (b n)) atTop (𝓝 p)) :
    ∃ c : ∀ M, J M, Tendsto (fun M => q M (c M)) atTop (𝓝 p) ∧ ∀ n, c (u n) = b n := by
  classical
  let c (M : ℕ) : J M := if h : M ∈ range u then cast (congrArg J h.choose_spec) (b h.choose) else a M
  have hc n : c (u n) = b n := by
    let h : u n ∈ range u := mem_range_self n
    have he : h.choose = n := hu.injective h.choose_spec
    simp only [c, dite_eq_left h]
    have hdep {i j : ℕ} (e : i = j) : HEq (b i) (b j) := by subst j; rfl
    exact eq_of_heq ((cast_heq _ _).trans (hdep he))
  refine ⟨c, Metric.tendsto_nhds.mpr fun ε hε => ?_, hc⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hb ε hε)
  filter_upwards [Metric.tendsto_nhds.mp ha ε hε, eventually_ge_atTop (u N)] with M hM hMN
  by_cases h : M ∈ range u
  · obtain ⟨n, rfl⟩ := h
    rw [hc]
    exact hN _ (hu.le_iff_le.mp hMN)
  · simpa only [c, dite_eq_right h] using hM

variable (ha : ∀ p ∈ K, ∃ a : ∀ M, J M, Tendsto (fun M => q M (a M)) atTop (𝓝 p))
variable (hf : ∀ p ∈ K, ∀ c : ∀ M, J M, Tendsto (fun M => q M (c M)) atTop (𝓝 p) →
    Tendsto (fun M => f M (c M)) atTop (𝓝 (F p)))

include ha hf

private theorem grid_control {p : E} (hp : p ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ M in atTop, ∀ j, dist (q M j) p < δ → dist (f M j) (F p) < ε := by
  classical
  by_contra! h
  have hex (n : ℕ) : ∃ M ≥ n, ∃ j, dist (q M j) p < (1 : ℝ) / (n + 1) ∧
      ε ≤ dist (f M j) (F p) :=
    frequently_atTop.mp (h _ (by positivity)) n
  choose v hv b hqb hfb using hex
  obtain ⟨w, hw, hvw⟩ := strictMono_subseq_of_id_le hv
  have hb : Tendsto (fun n => q (v (w n)) (b (w n))) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (hqb (w n)).le) ?_
    have htTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      htTop.const_div_atTop _
    exact ht.comp hw.tendsto_atTop
  obtain ⟨a, hap⟩ := ha p hp
  obtain ⟨c, hc, hcb⟩ := extend_subsequence a hap hvw (fun n => b (w n)) hb
  have ht := (hf p hp c hc).comp hvw.tendsto_atTop
  have hbad := Metric.tendsto_nhds.mp ht ε hε
  obtain ⟨n, hn⟩ := hbad.exists
  change dist (f (v (w n)) (c (v (w n)))) (F p) < ε at hn
  have he : c (v (w n)) = b (w n) := hcb n
  rw [he] at hn
  exact (not_lt_of_ge (hfb (w n))) hn

/-- Continuity from the convergence of values along every grid approximation. -/
theorem continuousOn_of_grid_limits : ContinuousOn F K := by
  apply Metric.continuousOn_iff.mpr
  intro p hp ε hε
  obtain ⟨δ, hδ, hcontrol⟩ := grid_control ha hf hp (show 0 < ε / 2 by positivity)
  refine ⟨δ / 2, by positivity, fun y hy hyclose => ?_⟩
  obtain ⟨a, hay⟩ := ha y hy
  have hclose := Metric.tendsto_nhds.mp hay (δ / 2) (by positivity)
  have he : ∀ᶠ M in atTop, dist (f M (a M)) (F p) ≤ ε / 2 := by
    filter_upwards [hcontrol, hclose] with M hM hnear
    apply (hM _ ?_).le
    linarith only [dist_triangle (q M (a M)) y p, hnear, hyclose]
  exact (le_of_tendsto ((hf y hy a hay).dist tendsto_const_nhds) he).trans_lt (by linarith)

/-- Uniform error on grids contained in a compact set. -/
theorem eventually_uniform_grid_limits (hK : IsCompact K) (hq : ∀ M j, q M j ∈ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ j, dist (f M j) (F (q M j)) < ε := by
  classical
  by_contra! h
  choose v hv b hb using frequently_atTop.mp h
  obtain ⟨p, hp, w, hw, hlim⟩ :=
    hK.tendsto_subseq (x := fun n => q (v n) (b n)) (fun n => hq (v n) (b n))
  obtain ⟨δ, hδ, hcontrol⟩ := grid_control ha hf hp (show 0 < ε / 2 by positivity)
  have hvw : Tendsto (v ∘ w) atTop atTop :=
    (tendsto_atTop_mono hv tendsto_id).comp hw.tendsto_atTop
  have hclose := Metric.tendsto_nhds.mp hlim δ hδ
  have hF := ((continuousOn_of_grid_limits ha hf) p hp).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun n => hq (v (w n)) (b (w n))))
  have hnear := Metric.tendsto_nhds.mp hF (ε / 2) (by positivity)
  have hcw : ∀ᶠ n : ℕ in atTop, ∀ j, dist (q (v (w n)) j) p < δ →
      dist (f (v (w n)) j) (F p) < ε / 2 := hvw.eventually hcontrol
  have hempty : ∀ᶠ _ : ℕ in atTop, False := by
    filter_upwards [hcw, hclose, hnear] with n hc hq' hF'
    change dist (F (q (v (w n)) (b (w n)))) (F p) < ε / 2 at hF'
    have hbound := hc (b (w n)) hq'
    have htri := dist_triangle (f (v (w n)) (b (w n))) (F p) (F (q (v (w n)) (b (w n))))
    rw [dist_comm (F p)] at htri
    exact (not_lt_of_ge (hb (w n))) (by linarith only [hbound, htri, hF'])
  exact hempty.exists.elim fun _ h => h

end Phi44.Proofs.InfVol
