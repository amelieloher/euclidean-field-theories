module

public import SigmaModel.Statements.Join.PathCalculus
public import SigmaModel.Proofs.Join.PathCalculus.SphereArc
public import SigmaModel.Proofs.Join.PathCalculus.BondBounds

/-!
# JoinShortArcs (L2–L4, P2:L4088–4089, L4370–4372)
Simultaneous angular arcs on the support, with a uniform local energy bound.
-/

public section

namespace SigmaModel

open InnerProductGeometry JoinPathCalculus

theorem JoinShortArcs.proof : JoinShortArcs.Stmt := by
  classical
  intro p Q P _ hP q q' d hd hfix hangle
  have hdim : 1 < Module.finrank ℝ (Amb 3) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    decide
  have hex (x : Site p p) :
      ∃ f : ℝ → Sph 3, f 0 = q x ∧ f d = q' x ∧
        (x ∉ P → ∀ t, f t = q x) ∧
        ∀ s ∈ Set.Icc 0 d, ∀ t ∈ Set.Icc 0 d,
          angle (f s : Amb 3) (f t : Amb 3) ≤ |s - t| := by
    by_cases hx : x ∈ P
    · obtain ⟨f, f0, f1, ha⟩ := exists_sphere_arc hdim (q x) (q' x) d (hangle x hx)
      exact ⟨f, f0, f1, fun h => False.elim (h hx), ha⟩
    · refine ⟨fun _ => q x, rfl, hfix x hx, fun _ _ => rfl, ?_⟩
      intro s _ t _
      rw [angle_self]
      · exact abs_nonneg _
      · intro e
        have h : ‖(q x : Amb 3)‖ = 1 := by simp
        simp [e] at h
  choose f f0 f1 hf ha using hex
  let F : ℝ → Config (Site p p) 3 := fun t x => f x t
  refine ⟨hd, F, funext f0, funext f1, ?_, ?_, ?_⟩
  · intro t _ x hx
    exact hf x hx t
  · intro s hs t ht x
    exact ha x s hs t ht
  · intro t ht
    apply energyOn_increment_le hP q (F t) hd (fun x hx => hf x hx t)
    intro x
    have hq : ‖(q x : Amb 3)‖ = 1 := by simp
    have hF : ‖(F t x : Amb 3)‖ = 1 := by simp
    refine (unit_chord_le_angle hq hF).trans ?_
    have h := ha x 0 ⟨le_rfl, hd⟩ t ht
    rw [f0 x, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
    exact h.trans ht.2

end SigmaModel
