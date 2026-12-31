module

public import SigmaModel.Proofs.Exp.SquareSymmetry.Kernel
public import SigmaModel.Proofs.Step.RestoreExponent.EnergyGeometry

/-! Bond chords and their masks under square symmetries (L1032–L1038, L1752). -/

@[expose] public section

namespace SigmaModel.ExpSquareSymmetry

open StepSymmetry RestoreExponentProof

theorem sign_smul_cancel {V : Type} [AddCommGroup V] [Module ℝ V]
    (h : Code) (e : EdgeOf Lattice) (v : V) :
    sign h e • sign h e • v = v := by rw [smul_smul, sign_sq, one_smul]

theorem coarse_diff {n : ℕ} (h : Code) (q : Config Lattice n) (e : EdgeOf Lattice) :
    Periods.plane.diff q (symEdge h e) =
      sign h e • Periods.plane.diff (fun x => q (symMap h x)) e := by
  have he := diff_move (coarseMove h) q e
  change Periods.plane.diff (fun x => q (symMap h x)) e =
    sign h e • Periods.plane.diff q (symEdge h e) at he
  rw [he,sign_smul_cancel]

theorem fine_diff {n : ℕ} (g : StepGrid) (h : Code) (q : Config Lattice n)
    (e : EdgeOf Lattice) :
    Periods.plane.diff q (g.symBond h e) =
      sign h e • Periods.plane.diff (fun x => q (g.symSite h x)) e := by
  have he := diff_move (fineMove g h) q e
  change Periods.plane.diff (fun x => q (g.symSite h x)) e =
    sign h e • Periods.plane.diff q (g.symBond h e) at he
  rw [he,sign_smul_cancel]

theorem sign_norm (h : Code) (e : EdgeOf Lattice) {n : ℕ} (v : Amb n) :
    ‖sign h e • v‖ = ‖v‖ := by
  unfold sign
  split_ifs <;> simp

theorem stepNorm_sym (h : Code) (x : Lattice) : stepNorm (symMap h x) = stepNorm x := by
  obtain ⟨a,b,c⟩ := h
  cases a <;> cases b <;> cases c <;>
    simp [stepNorm,sym_coord,Int.natAbs_neg,Nat.add_comm]

theorem bondDist_places (e f : EdgeOf Lattice) :
    bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) =
      (stepNorm (edgePlace e - edgePlace f) : ℝ) / 2 := by
  rw [show bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) =
    |((e.1 0 - f.1 0 : ℤ) : ℝ) +
      ((if e.2 = 0 then 1 else 0) - if f.2 = 0 then 1 else 0) / 2| +
    |((e.1 1 - f.1 1 : ℤ) : ℝ) +
      ((if e.2 = 1 then 1 else 0) - if f.2 = 1 then 1 else 0) / 2| from rfl]
  have hn (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    have he := congrArg (fun x : ℤ => (x : ℝ)) (Int.natCast_natAbs z)
    simpa only [Int.cast_natCast,Int.cast_abs] using he
  simp only [stepNorm, Nat.cast_add, hn]
  have hd (i : Fin 2) :
      (((edgePlace e - edgePlace f) i : ℤ) : ℝ) =
        2 * (((e.1 i - f.1 i : ℤ) : ℝ) +
          ((if e.2 = i then 1 else 0) - if f.2 = i then 1 else 0) / 2) := by
    obtain ⟨x,j⟩ := e
    obtain ⟨y,k⟩ := f
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [edgePlace,unitStep] <;> ring
  rw [hd 0,hd 1,abs_mul,abs_mul]
  norm_num
  ring

theorem bondDist_coarse (h : Code) (e f : EdgeOf Lattice) :
    bondDist (planeEdgeEquiv (symEdge h e)) (planeEdgeEquiv (symEdge h f)) =
      bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) := by
  simp only [bondDist_places,edgePlace_sym,← sym_sub,stepNorm_sym]

theorem bondDist_fine (g : StepGrid) (h : Code) (e f : EdgeOf Lattice) :
    bondDist (planeEdgeEquiv (g.symBond h e)) (planeEdgeEquiv (g.symBond h f)) =
      bondDist (planeEdgeEquiv e) (planeEdgeEquiv f) := by
  simp only [bondDist_places,fine_edgePlace_sym,placeMap,add_sub_add_right_eq_sub,
    ← sym_sub,stepNorm_sym]

theorem coarse_mask {n : ℕ} (h : Code) (R u : ℝ) (q : Config Lattice n)
    (e : EdgeOf Lattice) :
    Periods.plane.mask R u q (symEdge h e) =
      Periods.plane.mask R u (fun x => q (symMap h x)) e :=
  (mask_move (coarseMove h) (bondDist_coarse h) R u q e).symm

theorem fine_mask {n : ℕ} (g : StepGrid) (h : Code) (R u : ℝ) (q : Config Lattice n)
    (e : EdgeOf Lattice) :
    Periods.plane.mask R u q (g.symBond h e) =
      Periods.plane.mask R u (fun x => q (g.symSite h x)) e :=
  (mask_move (fineMove g h) (bondDist_fine g h) R u q e).symm

end SigmaModel.ExpSquareSymmetry
