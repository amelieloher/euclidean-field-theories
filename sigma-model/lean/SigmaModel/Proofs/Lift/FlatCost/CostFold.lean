module

public import SigmaModel.Proofs.Lift.FlatCost.CostChart
import SigmaModel.Proofs.Lift.FlatCost.CostIdentity
import SigmaModel.Proofs.Obs.Energy.BlockSites
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-! Folding the LiftFlatCost expansion and identifying the anchored constant (L3892–L3896). -/

@[expose] public section

open scoped Matrix RealInnerProductSpace
namespace SigmaModel.LiftFlat

open Bg.ZonalWeighted
open LocDerivative (noiseScale)

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def costBlockError (g : StepGrid) (R : ℝ) (e : Sph n) (Y : Coarse D) (p : D.CommonCoords) : ℝ :=
  (blockData g (costSlice D g R e Y p)).remainder

def costBlockConstant (e : Sph n) (Y : Coarse D) (w : D.OutputCoord → ℝ) : ℝ :=
  -Real.log (noiseScale D.strength e) - D.strength -
    (inner ℝ (e : Amb n) (coordinatesAt w Y)) ^ 2 / 2

theorem cost_block_eq (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (hgrid : D.grid = g)
    (hT : ((liftAux L D.strength).per 0).IsCoarse g ((liftAux L D.strength).per 1))
    (e : Sph n) (Y : Coarse D) (p : D.CommonCoords)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ Real.log D.strength ^ 60) (hs : 0 < Real.log D.strength)
    (hb : 0 < D.strength) (hgR : |spinNoise D.strength| * R ≤ 1 / 64)
    (hw : (n + 1 : ℝ) * ‖p.1‖ ≤ R) (hz : (n + 1 : ℝ) * ‖p.2‖ ≤ R) :
    let q := (D.commonRead e p).1
    let V := (D.commonRead e p).2
    let ξ := D.chart.flatCoords e p.1 p.2
    (-Real.log (g.blockKernel D.strength (fun k => (q (costSite D g Y k) : Amb n)) (V Y))) -
        (∑ i : Fin n, (p.1 (Y, i) - ∑ x, D.chart.avg Y x * ξ (x, i)) ^ 2) / 2 -
        D.strength⁻¹ * D.evalCommon (costQuartic D g e Y) (p.1, ξ) =
      costBlockConstant D e Y p.1 +
        (D.strength⁻¹ ^ 2 * R ^ 6) * costBlockError D g R e Y p := by
  intro q V ξ
  let X := fun k : Option g.block => costSite D g Y (k.elim 0 Subtype.val)
  let B := costSlice D g R e Y p
  let P := blockData g B
  let h := spinNoise D.strength * R
  have hb' : B.1 = h ^ 2 := by simp [B, costSlice, sliceAt, sliceMap_apply, h]
  have he : B.2.1 = (e : Amb n) := by simp [B, costSlice, sliceAt, sliceMap_apply]
  have hB : B ∈ sliceBox (Option g.block) n :=
    sliceAt_mem D R e X (fun _ => Y) p hR hgR hw hz
  have hparent : D.chart.parent ∘ X = fun _ => Y := by
    funext k
    have h0 : 0 ∈ g.block := by
      simpa [hg.lawful.origin] using ObsEnergy.offset_mem hg.lawful (0 : Lattice)
    have hx : k.elim (0 : Lattice) Subtype.val ∈ g.block := by
      cases k with
      | none => exact h0
      | some k => exact k.property
    change ((liftAux L D.strength).per 0).blockOf D.grid _ (X k) = Y
    rw [hgrid]
    exact siteOf_parent hg.lawful hT Y ⟨_, hx⟩
  have hr (k : g.block) := slice_input_read D R e X p (some k) hR hR' hs hb hgR hw hz
  simp only [hparent] at hr
  have ho := slice_output_read D R e X (fun _ => Y) p none hR hgR hw
  have hh : 0 ≤ h := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hR.le
  rw [cost_block_expansion hn hg e (V Y) _ hb hh B hB hb' he
    (fun k => (hr k).1) (fun _ _ => by simp) ho.1]
  obtain ⟨hμ, hu, hpoly⟩ := cost_eval D hg hgrid hT e Y p hR hR' hs hb hgR hw hz
  dsimp only at hμ hu hpoly
  let μ : Amb n := WithLp.toLp 2 (fun i => ∑ x, D.chart.avg Y x * ξ (x, i))
  let w := coordinatesAt p.1 Y
  have hm : height e P.m = 0 := by
    change inner ℝ (e : Amb n) (∑ k : g.block, g.weight k • sliceInput B (some k)) = _
    simp only [inner_sum, real_inner_smul_right]
    refine Finset.sum_eq_zero fun k _ => ?_
    have ht : height e (sliceInput B (some k)) = 0 := by
      unfold sliceInput sliceOutput tangentRead
      rw [he, height_add, height_smul, height_proj, height_proj, mul_zero, zero_add]
    change g.weight k * height e (sliceInput B (some k)) = 0
    rw [ht, mul_zero]
  have hnorm : ‖w - μ‖ ^ 2 = height e w ^ 2 + R ^ 2 * ‖P.u - P.m‖ ^ 2 := by
    have hx : w - μ = height e w • (e : Amb n) + R • (P.u - P.m) := by
      rw [smul_sub, ← hu, ← hμ, ← add_sub_assoc, axis_add_proj]
    have hU : height e P.u = 0 := by
      change height e (sliceOutput B none) = _
      rw [sliceOutput, he, height_proj]
    have htan : height e (R • (P.u - P.m)) = 0 := by
      rw [height_smul, show height e (P.u - P.m) = height e P.u - height e P.m from
        map_sub (innerSL ℝ (e : Amb n)) _ _, hm, hU, sub_zero, mul_zero]
    rw [hx, norm_sq_axis_add e htan, norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
  have hnorm' : (∑ i : Fin n, (p.1 (Y, i) - ∑ x, D.chart.avg Y x * ξ (x, i)) ^ 2) =
      ‖w - μ‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have ht : h ^ 2 = D.strength⁻¹ * R ^ 2 := by
    rw [show h = spinNoise D.strength * R from rfl, mul_pow, spinNoise_sq hb.le]
  have hbR : D.strength * h ^ 2 = R ^ 2 := by
    rw [ht, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  rw [hnorm', hnorm, hpoly, hbR, hb', ht]
  change -Real.log (noiseScale D.strength e) - D.strength +
      R ^ 2 * (‖P.u - P.m‖ ^ 2 / 2 + D.strength⁻¹ * R ^ 2 * P.quartic +
        (D.strength⁻¹ * R ^ 2) ^ 2 * P.remainder) -
      (height e w ^ 2 + R ^ 2 * ‖P.u - P.m‖ ^ 2) / 2 -
      D.strength⁻¹ * (R ^ 4 * P.quartic) = _
  unfold costBlockConstant costBlockError
  change _ = -Real.log (noiseScale D.strength e) - D.strength - height e w ^ 2 / 2 +
    D.strength⁻¹ ^ 2 * R ^ 6 * P.remainder
  ring

theorem cost_fold_eq (hn : 0 < n) {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (hgrid : D.grid = g)
    (hT : ((liftAux L D.strength).per 0).IsCoarse g ((liftAux L D.strength).per 1))
    (e : Sph n) (p : D.CommonCoords)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ Real.log D.strength ^ 60) (hs : 0 < Real.log D.strength)
    (hb : 0 < D.strength) (hgR : |spinNoise D.strength| * R ≤ 1 / 64)
    (hw : (n + 1 : ℝ) * ‖p.1‖ ≤ R) (hz : (n + 1 : ℝ) * ‖p.2‖ ≤ R) :
    let q := (D.commonRead e p).1
    let V := (D.commonRead e p).2
    let ξ := D.chart.flatCoords e p.1 p.2
    D.chart.cost q V - LiftActionPart.quadratic D .cost p.1 ξ -
        D.strength⁻¹ * ∑ Y, D.evalCommon (costQuartic D g e Y) (p.1, ξ) =
      (∑ Y, costBlockConstant D e Y p.1) +
        ∑ Y, (D.strength⁻¹ ^ 2 * R ^ 6) * costBlockError D g R e Y p := by
  intro q V ξ
  have hc : D.chart.cost q V =
      ∑ Y, -Real.log (g.blockKernel D.strength
        (fun k => (q (costSite D g Y k) : Amb n)) (V Y)) := by
    change -Real.log (∏ Y, D.grid.blockKernel D.strength
      (fun k => (q (costSite D D.grid Y k) : Amb n)) (V Y)) = _
    rw [hgrid, Real.log_prod (fun Y _ => (LocDerivative.blockKernel_pos hn hg _ _ _).ne'),
      Finset.sum_neg_distrib]
  rw [hc]
  change _ - ((∑ j : D.OutputCoord, (p.1 j - ∑ x, D.chart.avg j.1 x * ξ (x, j.2)) ^ 2) / 2) -
    _ = _
  rw [Fintype.sum_prod_type (f := fun j : D.OutputCoord =>
    (p.1 j - ∑ x, D.chart.avg j.1 x * ξ (x, j.2)) ^ 2), Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Y _ => cost_block_eq D hn hg hgrid hT e Y p
    hR hR' hs hb hgR hw hz

end

end SigmaModel.LiftFlat
