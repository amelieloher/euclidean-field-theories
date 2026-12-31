module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
public import Phi44.Proofs.Foundations.GPPS.Limit.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The constant exterior and exponential bounds in growing lattice boxes -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private theorem box_mem_iff (r : ℕ) (x : Site) :
    x ∈ box r ↔ ∀ k, -(r : ℤ) ≤ x k ∧ x k ≤ (r : ℤ) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem coordinate_bound (x : Site) (k : Fin 4) :
    -(l1Dist x 0 : ℤ) ≤ x k ∧ x k ≤ (l1Dist x 0 : ℤ) := by
  have hn : (x k).natAbs ≤ l1Dist x 0 := by
    simpa only [l1Dist, Pi.zero_apply, sub_zero] using
      (Finset.single_le_sum (f := fun i : Fin 4 => (x i - 0).natAbs)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ k))
  have hz : (↑(x k).natAbs : ℤ) ≤ l1Dist x 0 := by exact_mod_cast hn
  rw [Int.natCast_natAbs, abs_le] at hz
  exact hz

/-- Each fixed site is eventually interior to the growing boxes. -/
public theorem eventually_mem_box (x : Site) : ∀ᶠ r in atTop, x ∈ box r := by
  filter_upwards [eventually_ge_atTop (l1Dist x 0)] with r hr
  have hr' : (l1Dist x 0 : ℤ) ≤ r := by exact_mod_cast hr
  exact (box_mem_iff r x).2 fun k =>
    ⟨(neg_le_neg hr').trans (coordinate_bound x k).1, (coordinate_bound x k).2.trans hr'⟩

private theorem exterior_dist_lower (r : ℕ) (x : Site) :
    r - l1Dist x 0 ≤ distToExterior (box r) x := by
  classical
  have hnonempty : {n | ∃ z, z ∉ box r ∧ l1Dist x z = n}.Nonempty := by
    let z : Site := fun _ => (r : ℤ) + 1
    refine ⟨l1Dist x z, z, ?_, rfl⟩
    intro hz
    have := ((box_mem_iff r z).1 hz 0).2
    change (r : ℤ) + 1 ≤ (r : ℤ) at this
    omega
  have hd : distToExterior (box r) x ∈ {n | ∃ z, z ∉ box r ∧ l1Dist x z = n} :=
    csInf_mem hnonempty
  obtain ⟨z, hz, he⟩ := hd
  rw [← he]
  by_contra! hsmall
  apply hz
  refine (box_mem_iff r z).2 fun k => ?_
  have hcoord : (x k - z k).natAbs ≤ l1Dist x z :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (x i - z i).natAbs) (Finset.mem_univ k)
  have hc' : (↑(x k - z k).natAbs : ℤ) ≤ l1Dist x z := by exact_mod_cast hcoord
  rw [Int.natCast_natAbs, abs_le] at hc'
  have hx := coordinate_bound x k
  omega

/-- The factor from the exterior spin bound vanishes at each fixed site.
The exponent uses distance to the complement, as in phi44.tex line 2723. -/
public theorem plus_boundary_factor_tendsto (x : Site) :
    Tendsto (fun r : ℕ => plusBoundary r x ^ 2 * (2⁻¹ : ℝ) ^ distToExterior (box r) x)
      atTop (𝓝 0) := by
  let R := l1Dist x 0
  let q : ℝ := 2⁻¹
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hlim : Tendsto (fun r : ℕ => (r : ℝ) * q ^ r * (q ^ R)⁻¹) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_self_mul_const_pow_of_lt_one hq0.le hq1).mul_const (q ^ R)⁻¹
  refine squeeze_zero' (Eventually.of_forall fun r => mul_nonneg (sq_nonneg _) (pow_nonneg hq0.le _))
    ?_ hlim
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop 1] with r hr hr1
  have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hb : (plusBoundary r x) ^ 2 ≤ (r : ℝ) := by
    unfold plusBoundary
    rw [← Real.rpow_natCast ((r : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hr0]
    conv_rhs => rw [← Real.rpow_one (r : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hr1' (by norm_num)
  have hd : (2⁻¹ : ℝ) ^ distToExterior (box r) x ≤ q ^ (r - R) :=
    pow_le_pow_of_le_one hq0.le hq1.le (exterior_dist_lower r x)
  calc
    _ ≤ (r : ℝ) * q ^ (r - R) :=
      mul_le_mul hb hd (pow_nonneg hq0.le _) hr0
    _ = _ := by
      have he : q ^ (r - R) * q ^ R = q ^ r := by rw [← pow_add, Nat.sub_add_cancel hr]
      rw [← he, mul_assoc (r : ℝ), mul_assoc (q ^ (r - R)),
        mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), mul_one]

/-- On each fixed block, every fixed quadratic exponential has a uniform
eventual bound in the growing plus boxes. -/
public theorem plus_box_exponential_moment
    (hm : GibbsMoments.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (N : ℕ) (V : Finset Site) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ r in atTop,
      (∫⁻ φ, ENNReal.ofReal (Real.exp ((N : ℝ) * ∑ x ∈ V, φ x ^ 2))
          ∂specification g lam 0 (box r) (plusBoundary r)) ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC⟩ := local_exponential_moment hm hg lam 0 N
  refine ⟨Real.exp ((N : ℝ) * (C * V.card + 1)), Real.exp_nonneg _, ?_⟩
  have hV : ∀ᶠ r in atTop, V ⊆ box r := by
    exact (Filter.eventually_all_finset V).mpr (fun x _ => eventually_mem_box x)
  have ht := tendsto_finsetSum V fun x _ => plus_boundary_factor_tendsto x
  simp only [Finset.sum_const_zero] at ht
  filter_upwards [hV, ht.eventually (gt_mem_nhds zero_lt_one)] with r hVr hsmall
  let ρ := plusBoundary r 0
  have hρ : ExteriorBoundedBy (box r) (plusBoundary r) ρ := by
    intro z _
    rw [show plusBoundary r z = ρ from rfl,
      abs_of_nonneg (show 0 ≤ ρ from Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  refine (hC (box r) V hVr ρ (plusBoundary r) hρ).trans ?_
  have hsum : ρ ^ 2 * ∑ x ∈ V, (2⁻¹ : ℝ) ^ distToExterior (box r) x < 1 := by
    rw [Finset.mul_sum]
    exact hsmall
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add_right hsum.le _) (Nat.cast_nonneg _)))

end Phi44.Proofs.GPPSLimit
