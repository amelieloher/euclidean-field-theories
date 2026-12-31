module

public import KPZ.Proofs.Foundations.Flow.Pullback.Limit
import KPZ.Proofs.Foundations.Flow.Tools
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The flow carries the pullback limits

The two sequences of starting times can be compared on their
last shared unit intervals. Comparison also propagates uniform convergence
through a fixed finite time interval.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Foundations.Pullback

theorem uniform_transfer {X Y : ℕ → Height} {Z : Height} {B : ℕ → ℝ≥0∞}
    (hB : (∑' n, B n) ≠ ⊤)
    (hclose : ∀ n x, ENNReal.ofReal |X n x - Y n x| ≤ B n)
    (hX : TendstoUniformly (fun n => (X n : Plane → ℝ)) Z atTop) :
    TendstoUniformly (fun n => (Y n : Plane → ℝ)) Z atTop := by
  have hb : Tendsto (fun n => (B n).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hB)
  rw [Metric.tendstoUniformly_iff] at hX ⊢
  intro ε hε
  filter_upwards [hX (ε / 2) (half_pos hε), hb.eventually_lt_const (half_pos hε)] with n hn hb' x
  have hc : dist (X n x) (Y n x) ≤ (B n).toReal := by
    rw [Real.dist_eq]
    exact abs_le_toReal (ENNReal.ne_top_of_tsum_ne_top hB n) (hclose n x)
  exact (dist_triangle _ (X n x) _).trans_lt (by linarith only [hn x, hb', hc])

private theorem comparison_tendsto {F : Height → Height} {l : ℝ≥0∞}
    (hF : ∀ f g : Height, IsPeriodic l f → IsPeriodic l g →
      ∀ c : ℝ, (∀ x, g x ≤ f x + c) → ∀ x, F g x ≤ F f x + c)
    {X : ℕ → Height} {Z : Height} (hper : ∀ n, IsPeriodic l (X n)) (hpZ : IsPeriodic l Z)
    (hX : TendstoUniformly (fun n => (X n : Plane → ℝ)) Z atTop) :
    TendstoUniformly (fun n => (F (X n) : Plane → ℝ)) (F Z) atTop := by
  rw [Metric.tendstoUniformly_iff] at hX ⊢
  intro ε hε
  filter_upwards [hX (ε / 2) (half_pos hε)] with n hn x
  have hxy (y : Plane) := hn y
  simp only [Real.dist_eq, abs_lt] at hxy ⊢
  have h₁ := hF Z (X n) hpZ (hper n) (ε / 2) (fun y => by linarith only [(hxy y).1]) x
  have h₂ := hF (X n) Z (hper n) hpZ (ε / 2) (fun y => by linarith only [(hxy y).2]) x
  constructor <;> linarith only [h₁, h₂, hε]

private theorem center_sub_const {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (h : Height) (c : ℝ) :
    center l (h - ContinuousMap.const Plane c) = center l h := by
  ext x
  change h x - c - cellMean l (h - ContinuousMap.const Plane c) = h x - cellMean l h
  rw [mean_sub hl hlt, mean_const hl hlt]
  ring

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ}

theorem limit_cocycle (h1 : FlowBasic.Stmt) (h2 : FlowSmoothing.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s < t) {Zs Zt : Ω → Height}
    (hs : ∀ᵐ ω ∂P, IsPeriodic l (Zs ω) ∧
      TendstoUniformly (fun n => (approx η d v ξ s n ω : Plane → ℝ)) (Zs ω) atTop)
    (ht : ∀ᵐ ω ∂P,
      TendstoUniformly (fun n => (approx η d v ξ t n ω : Plane → ℝ)) (Zt ω) atTop) :
    ∀ᵐ ω ∂P, Zt ω = center l (flow η d v ξ s t (Zs ω) ω) := by
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  have hc := (heightBasics l hl hlt).2.1
  obtain ⟨M, q, hM, hq, hb⟩ := shared_blocks (η := η) h1 h2 hd hv hdl hlt hξ
  have hb' (n : ℕ) := hb (startTime t n) n
  have he (n : ℕ) : startTime t n + (n : ℝ) + 1 = t := by unfold startTime; ring
  simp_rw [he] at hb'
  choose B hB hE hbound using hb'
  have hsum := finite_bound_sum hM hq (fun n => slab_measurable hξ.toIsWhiteNoise (hB n)) hE
  have hclose (n : ℕ) := compare_earlier (η := η) h1 hd hv hdl hlt hξ
    (u := startTime t n) (w := startTime s n) le_rfl
    (by unfold startTime; linarith) (startTime_le t n) (hbound n)
  have hF := (h1 η d v l hd hv hdl hlt Ω P ξ hξ s t hst.le).2.2.1
  have hn (n : ℕ) := h1 η d v l hd hv hdl hlt Ω P ξ hξ (startTime s n) s (startTime_le s n)
  have hper (n : ℕ) := (hn n).2.2.1
  have hcomp (n : ℕ) := (hn n).2.2.2.2.1 t hst.le
  filter_upwards [hs, ht, hsum, ae_all_iff.mpr hclose, hF,
    ae_all_iff.mpr hper, ae_all_iff.mpr hcomp] with ω hsω htω hsumω hcloseω hf hp hco
  let G (n : ℕ) := flow η d v ξ (startTime s n) s 0 ω
  have hpG (n : ℕ) : IsPeriodic l (G n) := (hp n _ (periodic_zero l)).1
  let F (f : Height) := flow η d v ξ s t f ω
  have hperiodic : ∀ n, IsPeriodic l (approx η d v ξ s n ω) :=
    fun n => periodic_center (hpG n)
  have hl₁ := comparison_tendsto (F := F)
    (fun f g hpf hpg c h => (hf f hpf).2.2 g c hpg h)
    hperiodic hsω.1 hsω.2
  have hl₂ : Tendsto (fun n => center l (F (approx η d v ξ s n ω))) atTop
      (𝓝 (center l (F (Zs ω)))) := (hc.tendsto _).comp (uniform_tendsto hl₁)
  have hsame (n : ℕ) : center l (F (approx η d v ξ s n ω)) =
      center l (flow η d v ξ (startTime s n) t 0 ω) := by
    have hshift := (hf _ (hperiodic n)).2.1 (cellMean l (G n))
    have hadd : approx η d v ξ s n ω + ContinuousMap.const Plane (cellMean l (G n)) = G n := by
      change G n - ContinuousMap.const Plane (cellMean l (G n)) + _ = G n
      exact sub_add_cancel _ _
    rw [hadd] at hshift
    have hshift' : F (approx η d v ξ s n ω) = F (G n) -
        ContinuousMap.const Plane (cellMean l (G n)) := eq_sub_of_add_eq (hshift.symm)
    rw [hshift', center_sub_const hl hlt]
    exact congrArg (center l) (hco n 0 (periodic_zero l))
  have hl₃ : Tendsto (fun n => center l (flow η d v ξ (startTime s n) t 0 ω)) atTop
      (𝓝 (Zt ω)) := uniform_tendsto (uniform_transfer hsumω hcloseω htω)
  exact tendsto_nhds_unique hl₃ (hl₂.congr hsame)

end KPZ.Foundations.Pullback
