module

public import SigmaModel.Proofs.Lift.FlatCost.CostKernel
public import SigmaModel.Proofs.Lift.FlatCost.CostPolynomial
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! Exact one-block cost identity for LiftFlatCost, with the constant normalizer (L3892–L3896). -/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlat

open Bg.ZonalWeighted
open LocDerivative (noiseScale)

noncomputable section

private theorem slice_tangent {I : Type} {n : ℕ} (e : Sph n) {p : Slice I n}
    (he : p.2.1 = (e : Amb n)) (i : I) : height e (sliceInput p i) = 0 := by
  unfold sliceInput sliceOutput tangentRead
  rw [he, height_add, height_smul, height_proj, height_proj, mul_zero, zero_add]

theorem cost_block_expansion {n : ℕ} (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (e v : Sph n) (q : Lattice → Amb n) {b h : ℝ}
    (_hb : 0 < b) (hh : 0 ≤ h) (p : Slice (Option g.block) n) (hp : p ∈ sliceBox (Option g.block) n)
    (ht : p.1 = h ^ 2) (he : p.2.1 = (e : Amb n))
    (hq : ∀ k : g.block, q k =
      graphHeight p.1 (sliceInput p (some k)) • (e : Amb n) + h • sliceInput p (some k))
    (hqn : ∀ k ∈ g.block, ‖q k‖ = 1)
    (hv : (v : Amb n) = graphHeight p.1 (sliceOutput p none) • (e : Amb n) +
      h • sliceOutput p none) :
    -Real.log (g.blockKernel b q v) =
      -Real.log (noiseScale b e) - b +
        (b * h ^ 2) * (‖(blockData g p).u - (blockData g p).m‖ ^ 2 / 2 +
          p.1 * (blockData g p).quartic + p.1 ^ 2 * (blockData g p).remainder) := by
  let P := blockData g p
  have hT : P.t = h ^ 2 := ht
  obtain ⟨hA, hrad⟩ := blockData_bounds g hg hp
  have hM : height e P.m = 0 := by
    change inner ℝ (e : Amb n) (∑ k : g.block, g.weight k • sliceInput p (some k)) = _
    simp only [inner_sum, real_inner_smul_right]
    exact Finset.sum_eq_zero fun k _ => by
      change g.weight k * height e (sliceInput p (some k)) = 0
      rw [slice_tangent e he (some k), mul_zero]
  have hU : height e P.u = 0 := by
    change height e (Bg.spinProj p.2.1 (p.2.2.1 none)) = 0
    rw [he, height_proj]
  have hmean : g.mean q = P.height • (e : Amb n) + h • P.m := by
    unfold StepGrid.mean
    rw [Finset.sum_subtype g.block (fun _ => Iff.rfl) (fun k => g.weight k • q k)]
    simp_rw [hq, smul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [smul_smul, ← Finset.sum_smul]
      rw [blockData_height_eq g hg hp]
    · simp_rw [smul_comm (g.weight _) h, ← Finset.smul_sum]
      rfl
  have hlength : ‖g.mean q‖ = P.length := by
    rw [hmean]
    change ‖P.height • (e : Amb n) + h • P.m‖ = Real.sqrt (P.height ^ 2 + P.t * ‖P.m‖ ^ 2)
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      norm_sq_axis_add e (by rw [height_smul, hM, mul_zero]), norm_smul,
      Real.norm_of_nonneg hh, mul_pow, ← hT]
    exact (Real.sq_sqrt hrad.le).symm
  have hpos : 0 < P.length := Real.sqrt_pos.2 hrad
  have hsum : 0 < P.length + P.height := by change 3 / 4 ≤ P.height at hA; linarith
  have hlen := P.length_eq hsum hrad.le
  have hlarge : 3 / 4 ≤ ‖g.mean q‖ := by
    rw [hlength, hlen]
    have hd : 0 ≤ P.delta := div_nonneg (sq_nonneg _) hsum.le
    have h := mul_nonneg (show 0 ≤ P.t by rw [hT]; positivity) hd
    change 3 / 4 ≤ P.height at hA
    linarith
  have hnrm := LocDerivative.norm_meanDir
    (show g.mean q ≠ 0 from fun h0 => by rw [h0, norm_zero] at hlarge; linarith)
  have hcost : -Real.log (g.blockKernel b q v) = -Real.log (noiseScale b e) - b +
      (b / 2) * ‖(v : Amb n) - LocDerivative.meanDir (g.mean q)‖ ^ 2 := by
    rw [mean_branch_cost hn b q e v hqn hlarge, norm_sub_sq_real, norm_eq_of_mem_sphere, hnrm]
    ring
  have hu : 0 ≤ 1 - P.t * ‖P.u‖ ^ 2 := (radicand_pos (t_abs hp)
    ((sliceOutput_norm hp none).trans (by norm_num))).le
  have hnorm : graphHeight P.t P.u - P.length⁻¹ * P.height =
      P.t * (heightDefect P.t P.u + P.delta / P.length) := by
    rw [height_eq hu]
    field_simp [hpos.ne']
    linear_combination hlen
  have hvec : (v : Amb n) - LocDerivative.meanDir (g.mean q) =
      (P.t * (heightDefect P.t P.u + P.delta / P.length)) • (e : Amb n) +
        h • (P.u - P.length⁻¹ • P.m) := by
    rw [LocDerivative.meanDir, hlength, hmean, hv, smul_add, smul_smul,
      smul_smul, add_sub_add_comm, ← sub_smul, mul_comm P.length⁻¹ h, ← smul_smul, ← smul_sub]
    change (graphHeight P.t P.u - P.length⁻¹ * P.height) • (e : Amb n) + _ = _
    rw [hnorm]
    rfl
  rw [hcost, hvec, norm_sq_axis_add e (by
    rw [height_smul, show height e (P.u - P.length⁻¹ • P.m) = height e P.u -
      height e (P.length⁻¹ • P.m) from map_sub (innerSL ℝ (e : Amb n)) _ _,
      height_smul, hM, hU, mul_zero, sub_zero, mul_zero]),
    norm_smul, Real.norm_of_nonneg hh, mul_pow]
  have hE := P.expansion hpos hsum hrad.le hu (blockData_f g hp)
  change _ = _ + b * h ^ 2 * (‖P.u - P.m‖ ^ 2 / 2 + P.t * P.quartic + P.t ^ 2 * P.remainder)
  rw [← hE, hT]
  ring

end

end SigmaModel.LiftFlat
