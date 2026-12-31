module

public import SigmaModel.Proofs.Drift.FoldedJets.EnergySplit
public import SigmaModel.Proofs.Drift.FoldedJets.AnchorSum

/-!
# The total kinetic and observation square in the Step exponent, L2219–2224.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux LowExpansionAux.FormalInput

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
  {n : ℕ} (I : SigmaModel.FormalInput X Y) (φ : Leg X Y → Amb n)

def finePhysical (g : ℝ) : RowOf X ⊕ Y → Amb n :=
  Sum.elim (fun r => pathApply I.rows (pathFineSpin I φ) r g)
    (fun y => pathOut φ y g - pathBlockDir I φ y g)

theorem physical_energy_split (g : ℝ) :
    (∑ r, ‖finePhysical I φ g r‖^2)/2 =
      (∑ r, ‖pathDual I φ r g‖^2)/2 +
      (∑ r, ‖pathPhysical I φ r g‖^2)/2 +
      (∑ f, (pathCross I φ f g + pathDefect I φ f g)) +
      (∑ h, pathNormal I φ h g) := by
  let a := finePhysical I φ g
  let z := fun r => pathDual I φ r g
  let M := I.ops.isoM
  let N := I.ops.isoN
  have ha : (fun r => pathPhysical I φ r g) = a - fieldApply M z := by
    funext r
    unfold pathPhysical pathPhysicalAt
    dsimp only [a, finePhysical]
    cases r <;> simp only [Pi.sub_apply, Sum.elim_inl, Sum.elim_inr, pathCarry,
      pathApply, tsum_fintype, M, z, fieldApply]
  have hc : (∑ f, pathCross I φ f g) =
      fieldInner z (fieldApply (kerT M) a - z) := by
    unfold pathCross fieldInner
    apply Finset.sum_congr rfl
    intro f _
    congr 1
    change pathApply (kerT M) _ f g - z f = fieldApply (kerT M) a f - z f
    congr 1
    unfold pathApply fieldApply
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    cases r <;> rfl
  have hz : (∑ f, pathDefect I φ f g) =
      fieldInner z (z - fieldApply (kerT M) (fieldApply M z) -
        fieldApply (kerT N) (fieldApply N z))/2 := by
    unfold pathDefect fieldInner
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f _
    simp only [smul_eq_mul, Pi.sub_apply, pathCarry, pathApply, tsum_fintype, M, N, z,
      fieldApply]
    ring
  have hn : (∑ h, pathNormal I φ h g) =
      fieldInner (fieldApply N z) (fieldApply N z)/2 := by
    unfold pathNormal fieldInner
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    simp only [pathApply, tsum_fintype, smul_eq_mul, N, z, fieldApply]
    ring
  rw [Finset.sum_add_distrib, hc, hz, hn]
  have h := energy_split M N z a
  dsimp only at h
  rw [← ha] at h
  simp only [fieldInner, real_inner_self_eq_norm_sq] at h
  dsimp only [a, z, fieldInner] at h ⊢
  simp only [real_inner_self_eq_norm_sq] at ⊢
  linarith

end

end SigmaModel.DriftFoldedJets
