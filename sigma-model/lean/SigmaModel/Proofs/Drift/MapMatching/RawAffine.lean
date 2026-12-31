module

public import SigmaModel.Proofs.Drift.MapMatching.RawSeries
import SigmaModel.Proofs.Drift.MapMatching.ChartQuadraticMore
import SigmaModel.Proofs.Drift.MapMatching.FamilyAffine
import all SigmaModel.Proofs.Drift.MapMatching.VertexLocality

/-!
# The compensated scalar coefficients, L2304–L2308

The affine coefficient of a single tangent pair is its affine ray test.
Full square averaging gives the displacement scalar product, which the
unit-square compensation cancels.
-/

public section

namespace SigmaModel.DriftMapMatching

noncomputable section

private theorem poly_ray_invariant {d : ℕ} (u : PolySlots 1 → Amb d) (v : Amb d) :
    rayTwo polyVertex (u + fun _ => v) = rayTwo polyVertex u := by
  simp only [rayTwo, poly_vertex_ray_one, Pi.add_apply, add_sub_add_right_eq_sub]

private theorem comp_ray_invariant {d : ℕ} (u : PolySlots 2 → Amb d) (v : Amb d) :
    rayTwo compensatingVertex (u + fun _ => v) = rayTwo compensatingVertex u := by
  simp only [rayTwo, compensating_vertex_ray_two, Pi.add_apply, add_sub_add_right_eq_sub]

private theorem pair_affine_ray {d : ℕ} (v : Amb d) (hv : ‖v‖ = 1)
    (g : Bool × Bool × Bool) (r : Fin 1 → Site 0 0 × Site 0 0) :
    rayTwo polyVertex (fun j => (polyLabels g r j 0 : ℝ) • v) =
      2 * (toLattice (sqMap g (r 0).1) 0 : ℝ) * (toLattice (sqMap g (r 0).2) 0 : ℝ) := by
  simp only [rayTwo, poly_vertex_ray_one, polyLabels, Pi.zero_apply, Int.cast_zero,
    zero_smul, sub_zero, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  ring

private theorem comp_affine_ray {d : ℕ} (v : Amb d) (hv : ‖v‖ = 1) :
    rayTwo compensatingVertex (fun j => (compensationLabels j 0 : ℝ) • v) = 1 := by
  simp [rayTwo, compensating_vertex_ray_two, compensationLabels, Fin.sum_univ_two,
    unitStep, Pi.single_apply, hv]

private theorem pair_average (r s : Site 0 0) :
    (∑ g : Bool × Bool × Bool,
      2 * (toLattice (sqMap g r) 0 : ℝ) * (toLattice (sqMap g s) 0 : ℝ)) =
      8 * dispInner r s := by
  simp [Fintype.sum_prod_type,sqMap,toLattice,dispInner,
    show ∀ z : ZMod 0, coordInt (-z) = -coordInt z from fun _ => rfl]
  ring

private theorem rawPoly_one_moments {d : ℕ} (v : Amb d) (hv : ‖v‖ = 1)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    (k : ℕ) (hk : (k,1) ∈ polyOrders) {h : ℝ} (hh : 0 < h) (hr : 2*h ≤ σ k 1)
    (g : Bool × Bool × Bool) :
    let row (x : Lattice) := rawPoly (m := 1) a (k,1) g ![0,x] (fun _ => v)
    let f (r : Fin 1 → Site 0 0 × Site 0 0) :=
      a k 1 r * (2 * (toLattice (sqMap g (r 0).1) 0 : ℝ) *
        (toLattice (sqMap g (r 0).2) 0 : ℝ))
    (∑' x, row x) = 0 ∧ driftAffine row = (∑' r, f r) ∧
      Summable (fun x => |row x|) ∧ Summable (fun x => |(x 0 : ℝ)^2 * row x|) ∧ Summable f := by
  have hs : Summable (fun r => |a k 1 r| * Real.exp (h * vertexDiameter (polyLabels g r))) := by
    refine (coefficient_length_summable ha hk hr).of_nonneg_of_le (fun _ => by positivity)
      fun r => ?_
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have hd : vertexDiameter (polyLabels g r) ≤ 2*totalLength r :=
      ciSup_le fun i => ciSup_le fun j => polyLabels_distance g r i j
    exact (mul_le_mul_of_nonneg_left hd hh.le).trans_eq (by ring)
  have H := vertex_family_row_affine (a k 1) (polyLabels g) hh hs polyVertex
    (polyVertex_smooth.contDiffAt : ContDiffAt ℝ 2 (polyVertex (d := d) (k := 1)) 0)
    v (fun u => poly_ray_invariant u v)
  simpa only [rawPoly, pair_affine_ray v hv] using H

private theorem rawCompensation_moments {d : ℕ} (v : Amb d) (hv : ‖v‖ = 1)
    (a : PolyCoef) (p : ℕ × ℕ) {h : ℝ} (hh : 0 < h) :
    let row (x : Lattice) := rawCompensation (m := 1) a p ![0,x] (fun _ => v)
    (∑' x, row x) = 0 ∧ driftAffine row = affineSubtractionCoeff a p ∧
      Summable (fun x => |row x|) ∧ Summable (fun x => |(x 0 : ℝ)^2 * row x|) := by
  have H := vertex_family_row_affine (fun _ : Unit => affineSubtractionCoeff a p)
    (fun _ => compensationLabels) hh Summable.of_finite compensatingVertex
    (compensatingVertex_smooth.contDiffAt : ContDiffAt ℝ 2 (compensatingVertex (d := d)) 0)
    v (fun u => comp_ray_invariant u v)
  simpa only [rawCompensation, comp_affine_ray v hv, mul_one, tsum_fintype,
    Fintype.sum_unique] using (And.intro H.1 (And.intro H.2.1 (And.intro H.2.2.1 H.2.2.2.1)))

private theorem rawPoly_average_affine {d : ℕ} (v : Amb d) (hv : ‖v‖ = 1)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    (k : ℕ) (hk : (k,1) ∈ polyOrders) {h : ℝ} (hh : 0 < h) (hr : 2*h ≤ σ k 1) :
    (1/8 : ℝ) * (∑ g : Bool × Bool × Bool,
      driftAffine (fun x => rawPoly (m := 1) a (k,1) g ![0,x] (fun _ => v))) =
      affineSubtractionCoeff a (k,1) := by
  let f (g : Bool × Bool × Bool) (r : Fin 1 → Site 0 0 × Site 0 0) :=
    a k 1 r * (2 * (toLattice (sqMap g (r 0).1) 0 : ℝ) *
      (toLattice (sqMap g (r 0).2) 0 : ℝ))
  have hm (g : Bool × Bool × Bool) := rawPoly_one_moments v hv ha k hk hh hr g
  have hs (g : Bool × Bool × Bool) : Summable (f g) := (hm g).2.2.2.2
  have he (g : Bool × Bool × Bool) :
      driftAffine (fun x => rawPoly (m := 1) a (k,1) g ![0,x] (fun _ => v)) =
        ∑' r, f g r := (hm g).2.1
  simp only [he, ← Summable.tsum_finsetSum (fun g _ => hs g), ← tsum_mul_left]
  unfold affineSubtractionCoeff
  apply tsum_congr
  intro r
  dsimp only [f]
  rw [← Finset.mul_sum, pair_average]
  simp only [ite_true, Fin.sum_univ_one]
  ring

theorem rawPolynomialFamily_one_moments {d : ℕ} (v : Amb d) (hv : ‖v‖ = 1)
    {a : PolyCoef} {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound a σ K)
    (k : ℕ) (hk : (k,1) ∈ polyOrders) {h : ℝ} (hh : 0 < h) (hr : 2*h ≤ σ k 1) :
    let row (x : Lattice) := rawPolynomialFamily (m := 1) a (k,1) ![0,x] (fun _ => v)
    (∑' x, row x) = 0 ∧ driftAffine row = 0 := by
  intro row
  let P (g : Bool × Bool × Bool) (x : Lattice) :=
    rawPoly (m := 1) a (k,1) g ![0,x] (fun _ => v)
  let C (x : Lattice) := rawCompensation (m := 1) a (k,1) ![0,x] (fun _ => v)
  have hm (g : Bool × Bool × Bool) := rawPoly_one_moments v hv ha k hk hh hr g
  have hc := rawCompensation_moments v hv a (k,1) hh
  have he (x : Lattice) : row x = (1/8 : ℝ) * (∑ g, P g x) - C x := by
    simp only [row,rawPolynomialFamily,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.sum_apply,P,C]
    ring
  have hs (g : Bool × Bool × Bool) : Summable (P g) := (hm g).2.2.1.of_abs
  have hs' (g : Bool × Bool × Bool) : Summable (fun x => (x 0 : ℝ)^2 * P g x) :=
    (hm g).2.2.2.1.of_abs
  refine ⟨?_,?_⟩
  · simp_rw [he]
    rw [Summable.tsum_sub ((summable_sum fun g _ => hs g).mul_left _) hc.2.2.1.of_abs,
      tsum_mul_left, Summable.tsum_finsetSum (fun g _ => hs g)]
    have hzero (g : Bool × Bool × Bool) : ∑' x, P g x = 0 := (hm g).1
    simp only [hzero,Finset.sum_const_zero,mul_zero]
    exact sub_eq_zero.mpr hc.1.symm
  · unfold driftAffine
    have hp (x : Lattice) : (x 0 : ℝ)^2 * row x =
        (1/8 : ℝ) * (∑ g, (x 0 : ℝ)^2 * P g x) - (x 0 : ℝ)^2 * C x := by
      rw [he, mul_sub, mul_left_comm _ (1/8 : ℝ), ← Finset.mul_sum]
    simp_rw [hp]
    rw [Summable.tsum_sub ((summable_sum fun g _ => hs' g).mul_left _) hc.2.2.2.of_abs,
      tsum_mul_left, Summable.tsum_finsetSum (fun g _ => hs' g)]
    have hA := rawPoly_average_affine v hv ha k hk hh hr
    change (1/8 : ℝ) * (∑ g, driftAffine (P g)) = affineSubtractionCoeff a (k,1) at hA
    have hC : driftAffine C = affineSubtractionCoeff a (k,1) := hc.2.1
    unfold driftAffine at hA hC
    rw [← Finset.sum_div, Finset.sum_neg_distrib] at hA
    change -((1/8 : ℝ) * (∑ g, ∑' x, (x 0 : ℝ)^2 * P g x) -
      (∑' x, (x 0 : ℝ)^2 * C x))/2 = 0
    linarith

end
end SigmaModel.DriftMapMatching

