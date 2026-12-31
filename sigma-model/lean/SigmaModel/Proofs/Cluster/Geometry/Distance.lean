module

public import SigmaModel.Statements.Cluster.Geometry
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths

/-!
# Contracted distance

`ScreenDistance` formalizes the contraction in L5773 and the distance to a
source set used in L5786–L5797.

-/

public section

open scoped ENat

namespace SigmaModel

theorem ScreenDistance.proof : ScreenDistance.Stmt := by
  classical
  intro t w _ _ P D x y z
  have paths := Bg.TorusPaths.proof t w x y
  have dist_triangle := paths.2.2.2.2.1
  have dist_zero_iff := paths.2.2.2.2.2.1
  have dist_comm := paths.2.2.2.2.2.2.1
  have hatt : ∀ x y : Site t w, screenDist P x y = siteDist x y ∨
      ∃ p ∈ P, ∃ q ∈ P, screenDist P x y = siteDist x p + siteDist q y := fun x y => by
    have h := Nat.sInf_mem (s := {siteDist x y} ∪ {d | ∃ p ∈ P, ∃ q ∈ P,
      d = siteDist x p + siteDist q y}) ⟨_, Or.inl rfl⟩
    exact h
  have hle : ∀ x y : Site t w, screenDist P x y ≤ siteDist x y := fun x y =>
    Nat.sInf_le (Or.inl rfl)
  have hle' : ∀ x y : Site t w, ∀ p ∈ P, ∀ q ∈ P,
      screenDist P x y ≤ siteDist x p + siteDist q y := fun x y p hp q hq =>
    Nat.sInf_le (Or.inr ⟨p, hp, q, hq, rfl⟩)
  have hself : ∀ x : Site t w, siteDist x x = 0 := fun x => (dist_zero_iff x x).mpr rfl
  have h0 : ∀ x, screenDist P x x = 0 := fun x => Nat.le_zero.mp ((hle x x).trans (hself x).le)
  have hsymm : ∀ x y, screenDist P x y ≤ screenDist P y x := fun x y => by
    rcases hatt y x with h | ⟨p, hp, q, hq, h⟩
    · rw [h, dist_comm y x]
      exact hle x y
    · rw [h]
      simpa only [dist_comm x q, dist_comm p y, add_comm] using hle' x y q hq p hp
  have htri : ∀ x y z, screenDist P x z ≤ screenDist P x y + screenDist P y z := fun x y z => by
    rcases hatt x y with h | ⟨p, hp, q, hq, h⟩ <;>
      rcases hatt y z with h' | ⟨p', hp', q', hq', h'⟩ <;> rw [h, h']
    · exact (hle x z).trans (dist_triangle x y z)
    · have := hle' x z p' hp' q' hq'
      have := dist_triangle x y p'
      omega
    · have := hle' x z p hp q hq
      have := dist_triangle q y z
      omega
    · have := hle' x z p hp q' hq'
      omega
  refine ⟨h0 x, le_antisymm (hsymm x y) (hsymm y x), htri x y z, hle x y, ⟨fun h => ?_, ?_⟩,
    fun hx => ?_, fun hD => ?_, ?_⟩
  · rcases hatt x y with h' | ⟨p, hp, q, hq, h'⟩
    · exact Or.inl ((dist_zero_iff x y).mp (h' ▸ h))
    · have h1 : siteDist x p = 0 := by omega
      have h2 : siteDist q y = 0 := by omega
      rw [dist_zero_iff] at h1 h2
      exact Or.inr ⟨h1 ▸ hp, h2 ▸ hq⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · exact h0 x
    · have := hle' x y x hx y hy
      rw [hself, hself] at this
      omega
  · refine le_antisymm ((iInf_le _ (⟨x, hx⟩ : D)).trans ?_) bot_le
    simp [h0 x]
  · subst hD
    simp [screenDistSet]
  · unfold screenDistSet
    rw [ENat.add_iInf]
    refine le_iInf fun d => (iInf_le _ d).trans ?_
    exact_mod_cast htri x y d

end SigmaModel
