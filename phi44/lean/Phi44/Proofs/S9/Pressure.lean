module

public import Phi44.Statements.Foundations.S9.Correlation
public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.S9.Pressure.Box

/-! # The common pressure limit (paper lines 2750–2752) -/

public section

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- Torus and zero-exterior box pressures converge to the same limit. -/
theorem pressureLimit_of (h1 : Phi44.GibbsMoments.Stmt) (h2 : Phi44.DataGibbsIsProbability.Stmt) :
    Phi44.PressureLimit.Stmt := by
  intro g hg mass h
  refine ⟨fun N _ => ((h2 g hg).2.2 N mass h).1, Pressure.zeroBox_density h1 g mass h hg, ?_⟩
  let p (n : ℕ) := torusPressure (n + 1) mass g h
  obtain ⟨B, _, hcut, htile⟩ := Pressure.torus_cut_estimates h1 g mass h hg
  have hpair (n m : ℕ) :
      dist (p n) (p m) ≤ (2 * B) / ((n + 1 : ℕ) : ℝ) + (2 * B) / ((m + 1 : ℕ) : ℝ) := by
    have hc (n k : ℕ) :
        dist (p n) (torusPressure ((k + 1) * (n + 1)) mass g h) ≤
          (2 * B) / ((n + 1 : ℕ) : ℝ) := by
      have hh := dist_triangle (p n) (Pressure.cutCubePressure (n + 1) g mass h)
        (torusPressure ((k + 1) * (n + 1)) mass g h)
      rw [dist_comm (Pressure.cutCubePressure (n + 1) g mass h)] at hh
      simp only [p, Real.dist_eq] at hh
      have he := hh.trans (add_le_add (hcut (n + 1)) (htile (k + 1) (n + 1)))
      rwa [← add_div, ← two_mul] at he
    have hm := hc m n
    have he (a b : ℕ) [NeZero a] [NeZero b] (hab : a = b) :
        torusPressure a mass g h = torusPressure b mass g h := by subst b; rfl
    rw [he _ _ (Nat.mul_comm (n + 1) (m + 1))] at hm
    exact (dist_triangle (p n) _ (p m)).trans (add_le_add (hc n m) (by rwa [dist_comm]))
  have hvanish (A : ℝ) : Tendsto (fun n : ℕ => A / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat A).comp (tendsto_add_atTop_nat 1)
  have hcauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he := (hvanish (2 * B)).eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.mp he
    refine ⟨N, fun n hn m hm => (hpair n m).trans_lt ?_⟩
    exact (add_lt_add (hN n hn) (hN m hm)).trans_eq (add_halves ε)
  have hlimit : Tendsto p atTop (𝓝 (pressure g mass h)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  refine ⟨hlimit, ?_⟩
  have hside : Tendsto (fun r : ℕ => 2 * r) atTop atTop := by
    refine tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun r hr => ?_
    omega
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := (hvanish B).eventually (gt_mem_nhds (half_pos hε))
  have hp := Metric.tendsto_nhds.mp hlimit (ε / 2) (half_pos hε)
  filter_upwards [hside.eventually he, hside.eventually hp] with r hr hs
  rw [Pressure.zeroBoxPressure_eq_cut]
  refine (dist_triangle _ (p (2 * r)) _).trans_lt ?_
  have hb : dist (Pressure.cutCubePressure (2 * r + 1) g mass h) (p (2 * r)) ≤
      B / ((2 * r + 1 : ℕ) : ℝ) := by
    rw [dist_comm, Real.dist_eq]
    exact hcut (2 * r + 1)
  exact (add_lt_add (hb.trans_lt hr) hs).trans_eq (add_halves ε)

end Phi44.Proofs
