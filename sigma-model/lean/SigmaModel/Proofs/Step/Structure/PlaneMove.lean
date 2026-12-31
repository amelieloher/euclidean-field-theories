module

public import SigmaModel.Proofs.Step.Structure.SmallTransport
public import SigmaModel.Proofs.Exp.SquareSymmetry.Region
public import SigmaModel.Proofs.Step.RestoreExponent.EnergyGeometry

/-! Plane isometries preserve restoration balls, edges and connected supports (L2097–L2137). -/

public section

namespace SigmaModel.StepRestoration

open Classical StepSymmetry ExpSquareSymmetry ExpTranslation

/-- The edge action of a square symmetry. -/
@[expose] def squareEdgeMove (γ : Bool × Bool × Bool) : EdgeMove Periods.plane (coarseSite γ) where
  edge := coarseBond γ
  reversed e := reversed γ e.2
  base e := by
    change (symEdge γ e).1 = _
    rw [sym_edge_formula]
    rfl
  tip e := by
    change Periods.plane.tip (symEdge γ e) = _
    rw [sym_edge_formula]
    by_cases hr : reversed γ e.2 = true
    · simp only [hr, ite_true]
      change symMap γ (e.1 + unitStep e.2) + unitStep (direction γ e.2) = symMap γ e.1
      rw [sym_add, sym_step, ite_eq_left hr]
      abel
    · simp only [hr]
      change symMap γ e.1 + unitStep (direction γ e.2) = symMap γ (e.1 + unitStep e.2)
      rw [sym_add, sym_step, ite_eq_right hr]

variable {f : Lattice ≃ Lattice} (E : EdgeMove Periods.plane f)

theorem endpoints (e : EdgeOf Lattice) :
    ((E.edge e).1 = f e.1 ∧ Periods.plane.tip (E.edge e) = f (Periods.plane.tip e)) ∨
    ((E.edge e).1 = f (Periods.plane.tip e) ∧ Periods.plane.tip (E.edge e) = f e.1) := by
  rw [E.base, E.tip]
  cases E.reversed e <;> simp

theorem move_ball_translate (a Y : Lattice) (M : ℕ) :
    Periods.plane.ball M (Y+a) = (Periods.plane.ball M Y).image (Equiv.addRight a) := by
  rw [plane_ball_eq, plane_ball_eq]
  exact planeBall_shift a Y M

theorem move_ball_square (γ : Bool × Bool × Bool) (Y : Lattice) (M : ℕ) :
    Periods.plane.ball M (symMap γ Y) = (Periods.plane.ball M Y).image (coarseSite γ) := by
  rw [plane_ball_eq, plane_ball_eq]
  exact coarse_ball γ Y M

theorem move_bonds (P : Finset Lattice) :
    Periods.plane.bondsIn (P.image f) = (Periods.plane.bondsIn P).image E.edge := by
  simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using
    bondsIn_map (endpoints E) P

private theorem adj_endpoints (x y : Lattice) :
    Periods.plane.Adj x y ↔ ∃ e : EdgeOf Lattice,
      (x = e.1 ∧ y = Periods.plane.tip e) ∨ (x = Periods.plane.tip e ∧ y = e.1) := by
  constructor
  · rintro ⟨μ, h | h⟩
    · exact ⟨(x, μ), Or.inl ⟨rfl, h⟩⟩
    · exact ⟨(y, μ), Or.inr ⟨h, rfl⟩⟩
  · rintro ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact ⟨e.2, Or.inl rfl⟩
    · exact ⟨e.2, Or.inr rfl⟩

include E in
theorem adj_move (x y : Lattice) :
    Periods.plane.Adj (f x) (f y) ↔ Periods.plane.Adj x y := by
  simp only [adj_endpoints]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨a, rfl⟩ := E.edge.surjective e
    refine ⟨a, ?_⟩
    rcases endpoints E a with h | h <;>
      rw [h.1,h.2] at he <;> simp only [f.injective.eq_iff] at he <;> tauto
  · rintro ⟨e, he⟩
    refine ⟨E.edge e, ?_⟩
    rcases endpoints E e with h | h <;> rw [h.1,h.2] <;>
      simp only [f.injective.eq_iff] <;> tauto

include E in
theorem connected_move (P : Finset Lattice) :
    Periods.plane.Connected (P.image f) ↔ Periods.plane.Connected P := by
  have hm (x : Lattice) : f x ∈ P.image f ↔ x ∈ P := by
    simp [Finset.mem_image, f.injective.eq_iff]
  constructor
  · intro h x hx y hy
    have hpath := h (f x) ((hm x).mpr hx) (f y) ((hm y).mpr hy)
    have H := Relation.ReflTransGen.lift
      (p := fun a b => b ∈ P ∧ Periods.plane.Adj a b) f.symm (fun a b hab => by
        have he₁ : f.symm b ∈ P := by
          apply (hm _).mp
          simpa using hab.1
        have he₂ : Periods.plane.Adj (f.symm a) (f.symm b) := by
          apply (adj_move E _ _).mp
          simpa using hab.2
        exact ⟨he₁, he₂⟩) _ _ hpath
    simpa only [Function.onFun, Equiv.symm_apply_apply] using H
  · intro h x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact Relation.ReflTransGen.lift
      (p := fun a b => b ∈ P.image f ∧ Periods.plane.Adj a b) f
      (fun _ _ hab => ⟨(hm _).mpr hab.1, (adj_move E _ _).mpr hab.2⟩) _ _ (h a ha b hb)

theorem short_move {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (u : ℝ)
    (J : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    Periods.plane.short (𝕜 := 𝕜) u (J.image E.edge) V =
      Periods.plane.short u J (fun x => V (f x)) := by
  have hd (e : EdgeOf Lattice) :
      ‖Periods.plane.diff V (E.edge e)‖ = ‖Periods.plane.diff (fun x => V (f x)) e‖ := by
    rcases endpoints E e with h | h
    · simp only [Periods.diff, h.1, h.2]
    · simp only [Periods.diff, h.1, h.2, norm_sub_rev]
  unfold Periods.short
  apply if_congr
  · simp only [Periods.Short, Finset.forall_mem_image, hd]
  · rfl
  · rfl

end SigmaModel.StepRestoration
