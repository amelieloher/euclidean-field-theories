module

public import SigmaModel.Defs.Compact.Grid
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Cluster.Routing.RelativeArc

/-!
# Bonds of the torus as unordered nearest-neighbour pairs (P2:L1186, L1726)

With both periods at least three, the bonds `(x, μ)` are in bijection with the unordered
pairs of sites at distance one.
-/

public section

namespace SigmaModel.CompactPenaltyRegularity

variable {R : ℕ}

/-- The two ends of `e` are `x` and `y`, in one of the two orders. -/
@[expose] def Joins (e : Bond R) (x y : Site R R) : Prop :=
  (e.1 = x ∧ e.tip = y) ∨ (e.1 = y ∧ e.tip = x)

theorem Joins.symm {e : Bond R} {x y : Site R R} (h : Joins e x y) : Joins e y x :=
  Or.symm h

theorem siteDist_tip [NeZero R] (hR : 3 ≤ R) (e : Bond R) : siteDist e.1 e.tip = 1 := by
  have : Fact (1 < R) := ⟨by omega⟩
  have hle : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
  have hne : e.1 ≠ e.tip := by
    intro h
    have h0 : step R R e.2 = 0 := by
      have h' : e.1 + 0 = e.1 + step R R e.2 := by rw [add_zero]; exact h
      exact (add_left_cancel h').symm
    obtain ⟨x, i⟩ := e
    fin_cases i <;> simp [step, Prod.ext_iff] at h0
  have h0 : siteDist e.1 e.tip ≠ 0 := fun h => hne ((Bg.PathGeometry.dist_zero_iff _ _).mp h)
  omega

theorem exists_joins [NeZero R] {x y : Site R R} (h : siteDist x y = 1) :
    ∃ e : Bond R, Joins e x y := by
  rcases ScreenRouting.unit_bond h with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨(x, i), Or.inl ⟨rfl, hi.symm⟩⟩
  · exact ⟨(y, i), Or.inr ⟨rfl, hi.symm⟩⟩

private theorem step_inj (hR : 3 ≤ R) {i j : Fin 2} (h : step R R i = step R R j) : i = j := by
  have : Fact (1 < R) := ⟨by omega⟩
  fin_cases i <;> fin_cases j <;> simp [step, Prod.ext_iff] at h ⊢

private theorem step_add_ne_zero (hR : 3 ≤ R) (i j : Fin 2) : step R R i + step R R j ≠ 0 := by
  have : Fact (1 < R) := ⟨by omega⟩
  have h2 : (1 : ZMod R) + 1 ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod R) = 0 := by rw [Nat.cast_two, ← one_add_one_eq_two]; exact h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 R).mp h')
    omega
  fin_cases i <;> fin_cases j <;> simp [step, Prod.ext_iff, h2]

/-- A bond is determined by its ends. -/
theorem joins_unique (hR : 3 ≤ R) {e e' : Bond R} {x y : Site R R} (h : Joins e x y)
    (h' : Joins e' x y) : e = e' := by
  have same : e.1 = e'.1 → e.tip = e'.tip → e = e' := by
    intro h₁ h₂
    refine Prod.ext h₁ (step_inj hR (add_left_cancel (a := e.1) ?_))
    change e.tip = e.1 + step R R e'.2
    rw [h₂, h₁]
    rfl
  have crossed : e.1 = e'.tip → e.tip = e'.1 → False := by
    intro h₁ h₂
    refine step_add_ne_zero hR e.2 e'.2 (add_left_cancel (a := e.1) ?_)
    rw [add_zero, ← add_assoc]
    change e.tip + step R R e'.2 = e.1
    rw [h₂, h₁]
    rfl
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact same (h₁.trans h₃.symm) (h₂.trans h₄.symm)
  · exact (crossed (h₁.trans h₄.symm) (h₂.trans h₃.symm)).elim
  · exact (crossed (h₁.trans h₄.symm) (h₂.trans h₃.symm)).elim
  · exact same (h₁.trans h₃.symm) (h₂.trans h₄.symm)

/-- At most four bonds end at a given site. -/
theorem card_bonds_at_le [NeZero R] (x : Site R R) :
    (Finset.univ.filter fun e : Bond R => e.1 = x ∨ e.tip = x).card ≤ 4 := by
  have hsub : (Finset.univ.filter fun e : Bond R => e.1 = x ∨ e.tip = x) ⊆
      (Finset.univ.image fun μ : Fin 2 => ((x, μ) : Bond R)) ∪
      (Finset.univ.image fun μ : Fin 2 => ((x - step R R μ, μ) : Bond R)) := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases he.2 with h | h
    · exact Or.inl ⟨e.2, Finset.mem_univ _, Prod.ext h.symm rfl⟩
    · refine Or.inr ⟨e.2, Finset.mem_univ _, Prod.ext ?_ rfl⟩
      change x - step R R e.2 = e.1
      rw [← h]
      exact add_sub_cancel_right _ _
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 : (Finset.univ : Finset (Fin 2)).card = 2 := Finset.card_fin 2
  exact Nat.add_le_add (Finset.card_image_le.trans h2.le) (Finset.card_image_le.trans h2.le)

end SigmaModel.CompactPenaltyRegularity
