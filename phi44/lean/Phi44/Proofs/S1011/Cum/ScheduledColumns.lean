module

public import Phi44.Proofs.S1011.Cum.ScheduledMean
public import Phi44.Defs.S1011.TwoTori
public import Phi44.Statements.S7.GaussianReference
import Phi44.Proofs.S1011.Cum.ColumnMass
import Phi44.Proofs.S1011.Cum.ProfileRow
import Phi44.Proofs.S1011.Cum.Transport
import Phi44.Proofs.S1011.Cum.Tensor

/-!
# Rows and column masses on the scheduled torus

These estimates evaluate the first term and bound the later terms of
the telescope in Lemma 11.7, paper lines 3742–3748.
-/

public section

open scoped Matrix BigOperators

namespace Phi44.Proofs.Cum

/-- The absolute row bound on the actual side at the fine level. -/
theorem scheduled_row_bound (hRef : GaussianReference.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b Q M i j : ℕ) [NeZero b] [NeZero Q], 3 ≤ b → Odd b → Even Q →
      ∀ (hij : i ≤ j) (hj : j ≤ M) (ν θ : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
      schedAt b M θ j ∈ Set.Ioc (0 : ℝ) 1 → ∀ x : TorusSite (levelSide Q b M i),
      (∑ y, |scheduledMean b Q M i j hij hj ν θ x y|) ≤ B * ((b : ℝ) ^ (j - i))⁻¹ := by
  obtain ⟨B, hB, h⟩ := reference_profile_row_bound hRef
  refine ⟨B, hB, fun b Q M i j _ _ hb ho hQ hij hj ν θ hν ht x => ?_⟩
  exact h b (levelSide Q b M j) hb ho (hQ.mul_right _) i j hij ν hν (schedAt b M θ j) ht
    (siteCast (level_side_split b Q M i j hij hj).symm x)

/-- Changing the presentation of the level-zero side preserves the
quartic column mass, including the column used in (e.Am). -/
theorem scheduled_column_eq (b Q M j : ℕ) [NeZero b] [NeZero Q] (hj : j ≤ M) (ν θ : ℝ)
    (y : TorusSite (levelSide Q b M j)) :
    (∑ x, ((scheduledMean b Q M 0 j (Nat.zero_le j) hj ν θ *
      refCov b j (levelSide Q b M j) ν (schedAt b M θ j)) x y) ^ 4) =
    ∑ x, ((condMean b 0 j (levelSide Q b M j) ν (schedAt b M θ j) *
      refCov b j (levelSide Q b M j) ν (schedAt b M θ j)) x y) ^ 4 := by
  let e := level_side_split b Q M 0 j (Nat.zero_le j) hj
  rw [← (siteCast e).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold scheduledMean
  change ((∑ z, condMean b 0 j (levelSide Q b M j) ν (schedAt b M θ j)
    (siteCast e.symm (siteCast e x)) z * refCov b j (levelSide Q b M j) ν (schedAt b M θ j) z y) ^ 4) = _
  have he : siteCast e.symm (siteCast e x) = x := by
    have hh {X Y : ℕ} (e' : X = Y) (z : TorusSite X) : siteCast e'.symm (siteCast e' z) = z := by
      subst Y
      rfl
    exact hh e x
  rw [he]
  rfl

theorem scheduled_column_mass (hRef : GaussianReference.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b Q M j : ℕ) [NeZero b] [NeZero Q], 3 ≤ b → Odd b → Even Q →
    ∀ (hj : j ≤ M) (ν θ : ℝ), ν ∈ Set.Icc (1 / 2 : ℝ) 2 →
    schedAt b M θ j ∈ Set.Ioc (0 : ℝ) 1 →
    1 ≤ schedAt b M θ j * (levelSide Q b M j : ℝ) ^ 2 →
    ∀ y : TorusSite (levelSide Q b M j),
      (∑ x, ((scheduledMean b Q M 0 j (Nat.zero_le j) hj ν θ *
        refCov b j (levelSide Q b M j) ν (schedAt b M θ j)) x y) ^ 4) ≤ B := by
  obtain ⟨B, hB, h⟩ := reference_column_fourth_mass hRef
  refine ⟨B, hB, fun b Q M j _ _ hb ho hQ hj ν θ hν ht hs y => ?_⟩
  rw [scheduled_column_eq]
  exact h b (levelSide Q b M j) hb ho (hQ.mul_right _) j ν (schedAt b M θ j) hν ht hs y

/-- The transported column mass at a later level is bounded by the
fourth power of the row mass times the uniform reference column bound. -/
theorem scheduled_transported_column_mass (hComp : ReferenceChain.compose.Stmt)
    (b Q M m j : ℕ) [NeZero b] [NeZero Q] (ho : Odd b)
    (hmj : m ≤ j) (hj : j ≤ M) {ν θ : ℝ} (hν : 0 < ν) (hθ : 0 < θ)
    (hC : (refCov b j (levelSide Q b M j) ν (schedAt b M θ j))ᵀ =
      refCov b j (levelSide Q b M j) ν (schedAt b M θ j))
    {U : ℝ} (hU : ∀ y : TorusSite (levelSide Q b M j),
      (∑ x, ((scheduledMean b Q M 0 j (Nat.zero_le j) hj ν θ *
        refCov b j (levelSide Q b M j) ν (schedAt b M θ j)) x y) ^ 4) ≤ U)
    (x : TorusSite (levelSide Q b M m)) :
    let J := scheduledMean b Q M m j hmj hj ν θ
    let B := scheduledMean b Q M 0 m (Nat.zero_le m) (hmj.trans hj) ν θ
    let C := refCov b j (levelSide Q b M j) ν (schedAt b M θ j)
    (∑ u, (((J * C * Jᵀ) * Bᵀ) x u) ^ 4) ≤ (∑ y, |J x y|) ^ 4 * U := by
  intro J B C
  have he : B * J = scheduledMean b Q M 0 j (Nat.zero_le j) hj ν θ :=
    (scheduledMean_compose hComp b Q M 0 m j ho (Nat.zero_le m) hmj hj hν hθ).symm
  rw [transported_column J C B, show Cᵀ = C from hC, he]
  exact row_mul_column_mass (fun y => J x y) (fun y u =>
    (scheduledMean b Q M 0 j (Nat.zero_le j) hj ν θ * C) u y) U hU

end Phi44.Proofs.Cum
