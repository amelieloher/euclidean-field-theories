module

public import SigmaModel.Statements.Lift.FlatParts
import SigmaModel.Proofs.Lift.FlatCost.CostFold
import SigmaModel.Proofs.Lift.FlatCost.JetSum
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! LiftFlatCost, the normalized block-mean cost in the flat expansion (L3892–L3900). -/

public section

open scoped Topology
open Filter Set MvPolynomial

namespace SigmaModel

open LiftFlat

theorem LiftFlatCost.proof : LiftFlatCost.Stmt := by
  classical
  change LiftFlatPart .cost
  intro n hn φ A F L _ _ σpoly Bpoly d _ _
  let g := ordinaryGrid φ L
  by_cases hg : g.IsRegular A
  · let C := ((n : ℝ) * (n * (n + 2)) + (n + (n : ℝ) * (1 + n) ^ 2) ^ 2 / 8) *
      Real.exp (costRadius g) ^ 4 + 1
    refine ⟨1, C, by norm_num, by dsimp [C]; positivity, 428, ?_⟩
    obtain ⟨b₀, hb₀, hscale⟩ := flat_threshold n
    obtain ⟨J, hJ, hjet⟩ := slice_jet
      (F := fun p : Slice (Option g.block) n => (blockData g p).remainder)
      (fun _ hp => blockData_jet hg hp)
    let M : ℝ := 2 * (n + 1)
    intro Cjet
    refine ⟨8 * M ^ 6 * J, b₀, by positivity, hb₀, ?_⟩
    intro D hbD hD E
    let b := D.strength
    let s := Real.log b
    let R := M * s ^ 58
    have hgrid : D.grid = g := hD.1
    have hT := auxiliary_compatible φ L b
    have hb : 0 < b := (Real.exp_pos 1).trans (hb₀.trans_le hbD)
    obtain ⟨hs, hR, hR', hgR⟩ := hscale b hbD
    have hs' : 0 < s := zero_lt_one.trans_le hs
    have hR₀ : 0 < R := lt_of_lt_of_le (by positivity) hR
    let f (Y : Coarse D) := costSite D g Y 0
    have hf (Y : Coarse D) : D.chart.parent (f Y) = Y := by
      have h0 : 0 ∈ g.block := by
        simpa [hg.lawful.origin] using ObsEnergy.offset_mem hg.lawful (0 : Lattice)
      change ((liftAux L b).per 0).blockOf D.grid _ (f Y) = Y
      rw [hgrid]
      exact siteOf_parent hg.lawful hT Y ⟨0, h0⟩
    have hinj : Function.Injective f := fun Y Z hYZ => by
      rw [← hf Y, ← hf Z, hYZ]
    let U (x : Fine D) := ∑ Y, if x = f Y then costQuartic D g E Y else 0
    refine ⟨U, ?_, ?_⟩
    · intro x
      by_cases h : ∃ Y, x = f Y
      · obtain ⟨Y, rfl⟩ := h
        have hU : U (f Y) = costQuartic D g E Y := by
          simp [U, hinj.eq_iff]
        rw [hU, hf]
        exact ⟨costQuartic_degree D g E Y, (costQuartic_bound D hg hgrid hT E Y).trans
          (by dsimp only [C]; linarith)⟩
      · have hU : U x = 0 := by
          simp [U, show ∀ Y, x ≠ f Y from fun Y hY => h ⟨Y, hY⟩]
        simp [hU, liftPolyNorm, show 0 ≤ C by dsimp [C]; positivity]
    · let Δ := fun p : D.CommonCoords =>
        let v := D.commonRead E p
        let ξ := D.chart.flatCoords E p.1 p.2
        LiftActionPart.value D .cost v.1 v.2 - LiftActionPart.quadratic D .cost p.1 ξ -
          b⁻¹ * ∑ x, D.evalCommon (U x) (p.1, ξ)
      let c := fun w : D.OutputCoord → ℝ => ∑ Y, costBlockConstant D E Y w
      let H := fun p : D.CommonCoords =>
        ∑ Y : Coarse D, (b⁻¹ ^ 2 * R ^ 6) * costBlockError D g R E Y p
      have hΔ (p : D.CommonCoords) (hp : p ∈ commonOpen D) : Δ p = c p.1 + H p := by
        have hsum :
            (∑ x : Fine D, D.evalCommon (U x) (p.1, D.chart.flatCoords E p.1 p.2)) =
              ∑ Y : Coarse D, D.evalCommon (costQuartic D g E Y)
                (p.1, D.chart.flatCoords E p.1 p.2) := by
          simp only [U, LiftStepData.evalCommon, map_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun Y _ => by
            simp [apply_ite, Finset.sum_ite_eq']
        have hscaled := commonOpen_scaled D hp
        change D.chart.cost _ _ - _ - b⁻¹ * _ = _
        rw [hsum]
        exact cost_fold_eq D (by omega) hg hgrid hT E p hR₀ hR' hs' hb hgR
          hscaled.1 hscaled.2
      have hopen := commonBox_subset_open D hs
      have hH := jet_sum (D.commonBox 58) (Finset.univ : Finset (Coarse D))
        (fun Y p => (b⁻¹ ^ 2 * R ^ 6) * costBlockError D g R E Y p)
        (fun _ => (b⁻¹ ^ 2 * R ^ 6) * J)
        (fun Y _ p hp => by
          let X := fun k : Option g.block => costSite D g Y (k.elim 0 Subtype.val)
          have hsc := commonOpen_scaled D (hopen hp)
          have hj := hjet (sliceMap D R X (fun _ => Y)) (sliceMap_bound D R hR _ _)
            (((spinNoise b * R) ^ 2, (E : Amb n), 0, 0) : Slice (Option g.block) n) p
            (sliceAt_mem D R E X (fun _ => Y) p hR₀ hgR hsc.1 hsc.2)
          exact contDiffAt_const.mul hj.1)
        (fun Y _ j hj p hp => by
          let X := fun k : Option g.block => costSite D g Y (k.elim 0 Subtype.val)
          have hsc := commonOpen_scaled D (hopen hp)
          have hloc := hjet (sliceMap D R X (fun _ => Y)) (sliceMap_bound D R hR _ _)
            (((spinNoise b * R) ^ 2, (E : Amb n), 0, 0) : Slice (Option g.block) n) p
            (sliceAt_mem D R E X (fun _ => Y) p hR₀ hgR hsc.1 hsc.2)
          have hj' : (j : WithTop ℕ∞) ≤ 5 := by exact_mod_cast hj
          change ‖iteratedFDeriv ℝ j ((b⁻¹ ^ 2 * R ^ 6) • costBlockError D g R E Y) p‖ ≤ _
          have hl : ContDiffAt ℝ j (costBlockError D g R E Y) p := hloc.1.of_le hj'
          rw [iteratedFDeriv_const_smul_apply hl, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hloc.2 j hj) (by positivity))
      have hC : 0 ≤ ∑ _ : Coarse D, (b⁻¹ ^ 2 * R ^ 6) * J := by positivity
      have hh := jet_anchored (D.commonBox 58) (anchor D) (anchor_le D) (anchor_maps D hs)
        H _ hC hH.1 hH.2
      have heq (p : D.CommonCoords) (hp : p ∈ D.commonBox 58) :
          (fun y => H y - H (anchor D y)) =ᶠ[𝓝 p] fun y => Δ y - Δ (y.1, 0) := by
        filter_upwards [(commonOpen_isOpen D).mem_nhds (hopen hp)] with y hy
        have hy' : (y.1, (0 : D.InputCoord → ℝ)) ∈ commonOpen D := by
          refine ⟨hy.1, ?_⟩
          rw [norm_zero]
          positivity
        change H y - H (y.1, 0) = _
        rw [hΔ y hy, hΔ (y.1, 0) hy']
        ring
      obtain ⟨hd, hJ⟩ := jet_of_eventuallyEq heq hh.1 hh.2
      refine ⟨hd, hJ.1, fun j hj p hp => (hJ.2 j hj p hp).trans ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcount := (auxiliary_card (L := L) hs).2
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcount (by positivity)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
      dsimp only [R]
      ring
  · refine ⟨1, 1, by norm_num, by norm_num, 0, fun _ => ?_⟩
    refine ⟨1, Real.exp 1 + 1, by norm_num, by linarith, ?_⟩
    intro D _ hD
    have hreg := hD.2.1
    rw [hD.1] at hreg
    exact False.elim (hg hreg)

end SigmaModel
