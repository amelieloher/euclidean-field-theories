module

public import SigmaModel.Proofs.Count.TransferCover.AnchorWeight
public import SigmaModel.Proofs.Count.TransferCover.RootDifference
public import SigmaModel.Proofs.Count.TransferCover.QuadraticDifference
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Defs.Step.Over

/-! Absolute quadratic coefficient sums for RestoreFoldSums (L2068–L2079). -/

public section

namespace SigmaModel.FoldSums

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem edge_rows {X : StepData} {Cl : StepClass} {L k : ℕ}
    {σ : ℕ → ℕ → ℝ} {a W Kc P H : ℝ}
    (hCl : Cl.IsValid) (hX : X.IsRegular Cl n L σ a W Kc P H k) :
    ∀ e : EdgeOf Lattice,
      Summable (fun f : EdgeOf Lattice =>
        ‖X.S.edge (X.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2‖) ∧
      (∑' f : EdgeOf Lattice,
        ‖X.S.edge (X.lvl + 1) (toPlane (f.1 - e.1)) e.2 f.2‖) ≤ Cl.B := by
  obtain ⟨ε, κ, C, hS, hO, _⟩ := hX.kernels
  intro e
  simpa [hS, StepGeometry.ofRoots, edgeKer, LocSiteSums.toLattice_toPlane] using
    EdgeCoef.distLe_row hCl.c_pos.le hO.root'.bound e

/-- Two independent edges in a root square are absolutely summable after weighting the
root edge by the anchor weight. -/
theorem root_majorant (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) (Y : Lattice) (B : ℝ)
    (hB : 0 ≤ B) (hr : ∀ e, Summable fun f => ‖K e f‖)
    (hb : ∀ e, (∑' f, ‖K e f‖) ≤ B) :
    Summable fun l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice =>
      2 * coarseEndWeight Periods.plane l.1 Y * (‖K l.1 l.2.1‖ * ‖K l.1 l.2.2‖) := by
  let w (e : EdgeOf Lattice) := 2 * coarseEndWeight Periods.plane e Y
  let a (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) :=
    ‖K e p.1‖ * ‖K e p.2‖
  have hw0 (e : EdgeOf Lattice) : 0 ≤ w e := by
    unfold w coarseEndWeight
    split_ifs <;> norm_num
  have ha0 (e : EdgeOf Lattice) (p : EdgeOf Lattice × EdgeOf Lattice) : 0 ≤ a e p :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha (e : EdgeOf Lattice) : Summable (a e) :=
    (hr e).mul_of_nonneg (hr e) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hab (e : EdgeOf Lattice) : (∑' p, a e p) ≤ B ^ 2 := by
    rw [(ha e).tsum_prod]
    simp only [a, (hr e).tsum_mul_left, (hr e).tsum_mul_right]
    rw [pow_two]
    exact mul_le_mul (hb e) (hb e) (tsum_nonneg fun _ => norm_nonneg _) hB
  have hw : Summable w := (coarseEndWeight_row_bound Periods.plane Y).1.mul_left 2
  exact (tsum_weighted_rows_le w a hw hw0 ha0 ha (B ^ 2) (sq_nonneg _) hab).1

end SigmaModel.FoldSums
