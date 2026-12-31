module

public import SigmaModel.Proofs.Drift.FoldedJets.AnchorSum
public import SigmaModel.Proofs.Drift.FiniteJoint.Phase
import all SigmaModel.Proofs.Drift.FoldedJets.PolynomialRealization

/-!
# Old polynomial energies on the sampled graph, L2219–2224.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    {n : ℕ} (I : SigmaModel.FormalInput X Y) (φ : Leg X Y → Amb n)

omit [Fintype X] [Fintype Y] in
theorem poly_path_eq (q : Config X n) (g : ℝ)
    (hq : ∀ x, pathFineSpin I φ x g = (q x : Amb n))
    (o : X) {m : ℕ} (r : Fin m → Site 0 0 × Site 0 0) :
    polyPath I φ o r g =
      polyTermOn I.sym r (toPlane (I.fine.lift o)) (I.fine.extend q) := by
  have hbase : I.fine.proj (toLattice (toPlane (I.fine.lift o))) = o := by
    rw [LocSiteSums.toLattice_toPlane, I.fine.proj_lift]
  have hsite (a : Site 0 0) :
      I.fine.proj (toLattice (toPlane (I.fine.lift o) + a)) =
        o + I.fine.proj (toLattice a) := by
    rw [LocSiteSums.toLattice_add, map_add, hbase]
  have hrel (a : Site 0 0) :
      siteRelative I φ o (o + I.fine.proj (toLattice a)) g =
        tangAt (I.fine.extend q) (toPlane (I.fine.lift o))
          (toPlane (I.fine.lift o) + a) := by
    simp only [siteRelative, hq, tangAt, Periods.extend, hbase, hsite]
  have hunit : squarePath I φ o g =
      unitSquare (I.fine.extend q) (toPlane (I.fine.lift o)) := by
    unfold squarePath unitSquare siteGram
    simp only [sub_eq_add_neg, hrel, real_inner_self_eq_norm_sq, smul_eq_mul]
    ring
  unfold polyPath polyTermOn monomialPath projected siteGram
  simp only [hrel, hunit, DriftFiniteSide.affineSubtraction, smul_eq_mul]
  split_ifs <;> ring

theorem old_path_energy (q : Config X n) (g : ℝ)
    (hq : ∀ x, pathFineSpin I φ x g = (q x : Amb n)) :
    (∑ y, oldPath I φ y g) =
      ∑ p ∈ polyOrders, (g^2) ^ (1+p.1-p.2) *
        ∑ o, ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
          I.poly p.1 p.2 r * polyTermOn I.sym r (toPlane (I.fine.lift o)) (I.fine.extend q) := by
  rw [old_path_total]
  apply Finset.sum_congr rfl
  intro p hp
  have he : 2*(1+p.1-p.2) = 2+2*p.1-2*p.2 := by
    rcases p with ⟨j,l⟩
    simp [polyOrders, Prod.mk.injEq] at hp ⊢
    omega
  simp_rw [poly_path_eq I φ q g hq, smul_eq_mul, ← pow_mul, he]

end

end SigmaModel.DriftFoldedJets
