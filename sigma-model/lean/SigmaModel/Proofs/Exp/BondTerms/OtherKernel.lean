module

public import SigmaModel.Proofs.Exp.BondTerms.CutRows
public import SigmaModel.Proofs.Exp.BondTerms.FineGeometry
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-!
# Exponential row and column errors for all cut kernels (L1407)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus ObsFold

@[expose] noncomputable def tailRate (g : StepGrid) (c s : ℝ) : ℝ :=
  Real.exp (-c * (s / g.side - 3))

@[expose] def rowBudget (g : StepGrid) (b : ℝ) : ℝ := b * (g.side + 1)

/-- Common bounds for the finite-range kernels and their transposes. -/
structure OtherCutBounds (O O' : StepOps Lattice Lattice) (R t : ℝ) : Prop where
  root : CutBound O.root O'.root R t
  root' : CutBound O.root' O'.root' R t
  M : CutBound O.isoM O'.isoM R t
  Mt : CutBound (kerT O.isoM) (kerT O'.isoM) R t
  N : CutBound O.isoN O'.isoN R t
  Nt : CutBound (kerT O.isoN) (kerT O'.isoN) R t

private theorem kernel_transpose {I J : Type} {d : I → J → ℝ} {A : I → J → ℝ}
    {c r b : ℝ} (h : KernelLe d c A r b) :
    KernelLe (fun j i => d i j) c (kerT A) b r := ⟨h.2, h.1⟩

theorem other_cut_bounds {g : StepGrid} {O : StepOps Lattice Lattice} {c b s : ℝ}
    (hg : g.IsLawful) (hc : 0 ≤ c) (hb : 0 ≤ b) (hO : O.IsBounded g c b) :
    OtherCutBounds O (O.cut g s) (rowBudget g b) (tailRate g c s) := by
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hl' : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  let R := rowBudget g b
  let t := tailRate g c s
  have ht : 0 ≤ t := by dsimp [t, tailRate]; positivity
  have hR : 0 ≤ R := by dsimp [R, rowBudget]; positivity
  have hRb : b ≤ R := by dsimp [R, rowBudget]; nlinarith
  have hRd : b / g.side ≤ R := (div_le_self hb hl').trans hRb
  have hRoot : CutBound O.root (O.cut g s).root b t :=
    CutBound.of_weighted (s := s) hc hl (fun _ _ => euclNorm_nonneg _) hO.root
      (fineRoot_place_le hg)
  have hRoot' : CutBound O.root' (O.cut g s).root' b t := by
    apply CutBound.of_weighted (s := s) hc hl (fun _ _ => euclNorm_nonneg _) hO.root'
    intro e f
    exact (root_place_le hg e f).trans (by gcongr; norm_num)
  have hN : CutBound O.isoN (O.cut g s).isoN b t := by
    apply CutBound.of_weighted (s := s) hc hl (fun _ _ => euclNorm_nonneg _) hO.isoN
    intro h r
    exact (defect_place_le hg h r).trans (by simp only [defectBase]; gcongr; norm_num)
  have hNt : CutBound (kerT O.isoN) (kerT (O.cut g s).isoN) b t := by
    apply CutBound.of_weighted (s := s) hc hl (fun _ _ => euclNorm_nonneg _)
      (kernel_transpose hO.isoN)
    intro r h
    exact (defect_place_le hg h r).trans (by simp only [defectBase]; gcongr; norm_num)
  have hMf : CutBound (fun h r => O.isoM (Sum.inl h) r)
      (fun h r => (O.cut g s).isoM (Sum.inl h) r) (b / g.side) t :=
    CutBound.of_weighted (s := s) hc hl (fun _ _ => div_nonneg (Real.sqrt_nonneg _) hl.le)
      hO.isoM_fine (fun h r => fineM_place_le hg h.2 r.2)
  have hMc : CutBound (fun h r => O.isoM (Sum.inr h) r)
      (fun h r => (O.cut g s).isoM (Sum.inr h) r) b t :=
    CutBound.of_weighted (s := s) hc hl (fun _ _ => euclNorm_nonneg _)
      hO.isoM_coarse (fun h r => coarseM_place_le hg h r.2)
  have hMft : CutBound (fun r h => O.isoM (Sum.inl h) r)
      (fun r h => (O.cut g s).isoM (Sum.inl h) r) (b * g.side) t :=
    CutBound.of_weighted (s := s) hc hl (fun _ _ => div_nonneg (Real.sqrt_nonneg _) hl.le)
      (kernel_transpose hO.isoM_fine) (fun r h => fineM_place_le hg h.2 r.2)
  have hMct : CutBound (fun r h => O.isoM (Sum.inr h) r)
      (fun r h => (O.cut g s).isoM (Sum.inr h) r) b t :=
    CutBound.of_weighted (s := s) hc hl (fun _ _ => euclNorm_nonneg _)
      (kernel_transpose hO.isoM_coarse) (fun r h => coarseM_place_le hg h r.2)
  have hM : CutBound O.isoM (O.cut g s).isoM R t :=
    CutBound.sum_left (hMf.mono hRd le_rfl ht hR) (hMc.mono hRb le_rfl ht hR)
  have hMt : CutBound (kerT O.isoM) (kerT (O.cut g s).isoM) (b * g.side + b) t :=
    CutBound.sum_right hMft hMct
  have he : b * g.side + b = R := by dsimp [R, rowBudget]; ring
  rw [he] at hMt
  exact ⟨hRoot.mono hRb le_rfl ht hR, hRoot'.mono hRb le_rfl ht hR,
    hM, hMt, hN.mono hRb le_rfl ht hR, hNt.mono hRb le_rfl ht hR⟩

theorem abs_isoM {g : StepGrid} {O : StepOps Lattice Lattice} {c b : ℝ}
    (_hg : g.IsLawful) (hc : 0 ≤ c) (hO : O.IsBounded g c b) : AbsBound O.isoM :=
  abs_sum_rows
    (AbsBound.of_weighted hc (fun _ _ => div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
      hO.isoM_fine)
    (AbsBound.of_weighted hc (fun _ _ => euclNorm_nonneg _) hO.isoM_coarse)

end SigmaModel.BondTerms
