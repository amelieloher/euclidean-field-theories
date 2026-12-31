module

public import SigmaModel.Proofs.Obs.EdgeMap.Stream
public import SigmaModel.Proofs.Obs.EdgeMap.Metric

/-! Scaling of the line-tail division in the stream estimate, L970–L973. -/

public section

namespace SigmaModel.ObsEdgeMap

/-- The geometric-series loss is at most linear in the inverse rate. -/
theorem inverse_geometric_le {t : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-t))⁻¹ ≤ (1+t)/t := by
  have hp : 0 < 1 - Real.exp (-t) := by
    have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)
    linarith
  have he : (1+t) * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp t]
  apply (le_div_iff₀ ht).mpr
  rw [mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  nlinarith only [he]

/-- The sum of the absolute coordinate displacements is between the Euclidean
distance and twice that distance. -/
theorem centreDist_sum_abs (g : StepGrid) (x Y : Lattice) :
    g.centreDist x Y ≤ ∑ i, |(x i : ℝ) - g.centre Y i| ∧
    (∑ i, |(x i : ℝ) - g.centre Y i|) ≤ 2 * g.centreDist x Y := by
  let u : ℝ := (x 0 : ℝ) - g.centre Y 0
  let v : ℝ := (x 1 : ℝ) - g.centre Y 1
  rw [Fin.sum_univ_two]
  change √(u^2+v^2) ≤ |u|+|v| ∧ |u|+|v| ≤ 2*√(u^2+v^2)
  have hs : 0 ≤ u^2+v^2 := by positivity
  constructor
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs u, sq_abs v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  · have hu : |u| ≤ √(u^2+v^2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v))
    have hv : |v| ≤ √(u^2+v^2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u))
    linarith

/-- A divergence-free column with an inverse-side bound has a stream of bounded size
in coarse units. -/
theorem scaled_stream_spec {g : StepGrid} (hg : g.IsLawful) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (u v : Lattice → ℝ) (Y : Lattice)
    (hu : ∀ x, |u x| ≤ M / g.side * Real.exp (-a * (g.centreDist x Y / g.side)))
    (hv : ∀ x, |v x| ≤ M / g.side * Real.exp (-a * (g.centreDist x Y / g.side)))
    (hdiv : ∀ x, u (x-unitStep 0) - u x + v (x-unitStep 1) - v x = 0) :
    (∀ x, stream v x - stream v (x-unitStep 1) = u x) ∧
    (∀ x, stream v (x-unitStep 0) - stream v x = v x) ∧
    ∀ x, |stream v x| ≤ M*(1+2/a)*Real.exp (a/2) *
      Real.exp (-(a/2) * (g.centreDist x Y / g.side)) := by
  let L := (g.side : ℝ)
  let r := a/(2*L)
  have hL : 1 ≤ L := by
    change (1 : ℝ) ≤ g.side
    exact_mod_cast Nat.succ_le_of_lt hg.side_pos
  have hLp : 0 < L := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have he (x : Lattice) : M/L * Real.exp (-a * (g.centreDist x Y/L)) ≤
      M/L * Real.exp (-r * ∑ i, |(x i : ℝ)-g.centre Y i|) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hh := mul_le_mul_of_nonneg_left (centreDist_sum_abs g x Y).2 hr.le
    have heq : r * (2*g.centreDist x Y) = a * (g.centreDist x Y/L) := by
      dsimp [r]; ring
    rw [heq] at hh
    linarith
  obtain ⟨h1,h0,hb⟩ := stream_spec hr (div_nonneg hM hLp.le) (g.centre Y) u v
    (fun x => (hu x).trans (he x)) (fun x => (hv x).trans (he x)) hdiv
  refine ⟨h1,h0,fun x => (hb x).trans ?_⟩
  have hr' : r ≤ a/2 := by
    dsimp [r]
    apply div_le_div_of_nonneg_left ha.le (by norm_num)
    linarith
  have hf : M/L * ((1+r)/r) ≤ M*(1+2/a) := by
    have hh : M/L*((1+r)/r) = M*(1/L+2/a) := by
      dsimp [r]; field_simp; ring
    rw [hh]
    gcongr
    exact (div_le_one hLp).mpr hL
  have hx : Real.exp (-r * ∑ i, |(x i : ℝ)-g.centre Y i|) ≤
      Real.exp (-(a/2)*(g.centreDist x Y/L)) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (centreDist_sum_abs g x Y).1 hr.le
    have heq : r * g.centreDist x Y = (a/2)*(g.centreDist x Y/L) := by dsimp [r]; ring
    rw [heq] at hh
    linarith
  exact mul_le_mul (mul_le_mul ((mul_le_mul_of_nonneg_left (inverse_geometric_le hr)
    (by positivity : 0 ≤ M/L)).trans hf) (Real.exp_le_exp.mpr hr')
    (Real.exp_nonneg _) (by positivity)) hx (Real.exp_nonneg _) (by positivity)

end SigmaModel.ObsEdgeMap
