module

public import SigmaModel.Statements.Pred.MatrixFacts
public import SigmaModel.Proofs.Pred.Matrices.ColumnFibres

/-! CutReferenceColumnSum, P2:L3238. -/

public section

namespace SigmaModel

open Compact SigmaModel.Pred PredMatrices

private theorem column_sum {L : ℕ} [NeZero L] (P : Lattice → Lattice → ℝ)
    (hc : ∀ x Y (z : Lattice), P (x + L • z) (Y + z) = P x Y)
    (hr : ∀ x, HasSum (P x) 1) (Y : Lattice) :
    HasSum (fun x => P x Y) ((L : ℝ)^2) := by
  let T := Periods.square L L
  have hf (r : Site L L) :
      HasSum (fun x : {x : Lattice // T.proj x = r} => P x.val Y) 1 := by
    let e := squareFibre L (T.lift r) r (T.proj_lift r)
    apply e.hasSum_iff.mp
    have he (z : Lattice) : P (e z).val Y = P (T.lift r) (Y - z) := by
      rw [show (e z).val = T.lift r + L • z from squareFibre_val _ _ _ _ _]
      have h := hc (T.lift r) (Y - z) z
      rwa [sub_add_cancel] at h
    have hrow : HasSum (fun z : Lattice => P (T.lift r) (Y - z)) 1 := by
      let e' : Lattice ≃ Lattice := (Equiv.subRight Y).trans (Equiv.neg Lattice)
      simpa [Function.comp_def, e', neg_sub] using e'.hasSum_iff.mpr (hr (T.lift r))
    simpa only [Function.comp_def, he] using hrow
  have h := hasSum_of_finite_fibres T.proj (fun x => P x Y) (fun _ => 1) hf
  simpa [Site, Fintype.card_prod, ZMod.card, pow_two] using h

private theorem folded_column_sum {L R M : ℕ} [NeZero R] [NeZero M]
    (hR : R = L * M) (P : Lattice → Lattice → ℝ)
    (hc : ∀ x Y (z : Lattice), P (x + L • z) (Y + z) = P x Y)
    (hcol : ∀ Y, HasSum (fun x => P x Y) ((L : ℝ)^2))
    (Y : Site M M) :
    ∑ x : Site R R, foldKernel (Periods.square R R).lift
      (Periods.square M M).proj P x Y = (L : ℝ)^2 := by
  let T := Periods.square R R
  let U := Periods.square M M
  let y := U.lift Y
  have he (x : Site R R) :
      foldKernel T.lift U.proj P x Y =
        ∑' v : {v : Lattice // T.proj v = x}, P v.val y := by
    let e := squareFibre M y Y (U.proj_lift Y)
    let f := squareFibre R (T.lift x) x (T.proj_lift x)
    unfold foldKernel
    rw [← e.tsum_eq, ← f.tsum_eq]
    have h (z : Lattice) :
        P (T.lift x) (e z).val = P (f (-z)).val y := by
      simp only [e, f, squareFibre_val]
      have hh := hc (T.lift x + R • (-z)) y (M • z)
      rw [smul_smul, ← hR, smul_neg] at hh
      rw [show T.lift x + -(R • z) + R • z = T.lift x by abel] at hh
      simpa only [smul_neg] using hh
    simp only [h]
    exact (Equiv.neg Lattice).tsum_eq (fun z => P (f z).val y)
  change ∑ x : Site R R, foldKernel T.lift U.proj P x Y = _
  simp only [he]
  have h := (hcol y).tsum_fiberwise T.proj
  have hsum : (∑ x : Site R R, ∑' v : ↑(T.proj ⁻¹' {x}), P v.val y) =
      (L : ℝ)^2 := by simpa only [tsum_fintype] using h.tsum_eq
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro x _
  let e : {v : Lattice // T.proj v = x} ≃ ↑(T.proj ⁻¹' {x}) :=
    { toFun := fun v => ⟨v.val, by simpa only [Set.mem_preimage, Set.mem_singleton_iff]
          using v.property⟩
      invFun := fun v => ⟨v.val, by simpa only [Set.mem_preimage, Set.mem_singleton_iff]
          using v.property⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun v => Subtype.ext rfl }
  exact e.tsum_eq (fun v => P v.val y)

theorem CutReferenceColumnSum.proof : CutReferenceColumnSum.Stmt := by
  intro g hg hrem φ G a B _ _ hc _ hr
  have hL : 0 < g.L := by have := hg.2.1; omega
  let : NeZero g.L := ⟨hL.ne'⟩
  have hR : g.fine = g.L * g.coarse := by
    have h := hg.2.2.1
    unfold Grid.remainder at hrem
    omega
  have hcol := column_sum (L := g.L) (g.liftP φ G) hc hr
  exact ⟨hcol, folded_column_sum hR (g.liftP φ G) hc hcol⟩

end SigmaModel
