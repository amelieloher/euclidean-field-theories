module

public import SigmaModel.Statements.Join.PathCalculus
public import SigmaModel.Proofs.Join.PathCalculus.BoxBounds

/-!
# JoinAnnulusTransfer (L4, P2:L4070–4074, L4156–4160, L4370–4372)
Transfer paths through a common exterior with identical local energy increments.
-/

public section

namespace SigmaModel

open Compact JoinPathCalculus

theorem JoinAnnulusTransfer.proof : JoinAnnulusTransfer.Stmt := by
  classical
  intro l a b p hla _ _ o Q _ q q' v L δ hqq h
  obtain ⟨hL, f, f0, f1, fs, fa, fE⟩ := h
  let P := joinAnnulus o a b
  have hout (x : Site p p) (hx : x ∈ P) : x ∉ ball o a :=
    (Finset.mem_sdiff.mp hx).2
  have hPl : ∀ x ∈ P, x ∉ ball o l := by
    intro x hx hl
    exact hout x hx (ball_neighbours o hla hl 0).1
  have hPn : ∀ x i, (x ∈ P → x + step p p i ∉ ball o l) ∧
      (x + step p p i ∈ P → x ∉ ball o l) := by
    intro x i
    constructor
    · intro hx hl
      have := (ball_neighbours o hla hl i).2.2
      rw [add_sub_cancel_right] at this
      exact hout x hx this
    · intro hx hl
      exact hout _ hx (ball_neighbours o hla hl i).2.1
  let G : Config (Site p p) 3 → Config (Site p p) 3 := fun u x => if x ∈ P then u x else q' x
  have inc : ∀ u : Config (Site p p) 3, (∀ x ∉ P, u x = q x) →
      energyOn 1 Q (G u) - energyOn 1 Q q' = energyOn 1 Q u - energyOn 1 Q q := by
    intro u hu
    unfold energyOn
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ P ∨ x + step p p i ∈ P
    · have e1 : q x = q' x := hqq x (hx.elim (hPl x) (hPn x i).2)
      have e2 : q (x + step p p i) = q' (x + step p p i) :=
        hqq _ (hx.elim (hPn x i).1 (hPl _))
      have g : ∀ y, q y = q' y → G u y = u y := fun y hy => by
        by_cases h : y ∈ P
        · simp [G, h]
        · simp [G, h, hu y h, hy]
      simp only [bondEnergy]
      rw [g x e1, g _ e2, e1, e2]
    · rw [not_or] at hx
      simp only [bondEnergy, G, hx.1, hx.2, ite_false]
      rw [hu x hx.1, hu _ hx.2]; ring
  have hvs : ∀ x ∉ P, v x = q x := fun x hx => by rw [← f1]; exact fs L ⟨hL, le_rfl⟩ x hx
  refine ⟨G v, ⟨hL, fun t => G (f t), ?_, by simp only [f1], ?_, ?_, ?_⟩, ?_, inc v hvs⟩
  · funext x
    by_cases hx : x ∈ P
    · simp only [G, hx, ite_true, f0]; exact hqq x (hPl x hx)
    · simp [G, hx]
  · intro t _ x hx
    have hx' : x ∉ P := hx
    simp only [G, hx', ite_false]
  · intro s hs t ht x
    by_cases hx : x ∈ P
    · simp only [G, hx, ite_true]; exact fa s hs t ht x
    · simp only [G, hx, ite_false]
      rw [InnerProductGeometry.angle_self]
      · exact abs_nonneg _
      · intro h; have : ‖(q' x : Amb 3)‖ = 1 := by simp
        simp [h] at this
  · intro t ht
    linarith [inc (f t) (fs t ht), fE t ht]
  · intro x hx
    by_cases hxP : x ∈ P
    · simp [G, hxP]
    · simp only [G, hxP, ite_false]; rw [hvs x hxP, hqq x hx]

end SigmaModel

