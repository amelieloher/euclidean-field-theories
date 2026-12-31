module

public import YMFlow.M1.Proofs.SiteRP.Refl
public import YMFlow.M1.Proofs.SiteRP.Rho

/-!
# The reflection of the plaquettes and the holonomy of `U^Θ` (helper of SiteRP)
-/

@[expose] public section

namespace YMFlow.M1.SiteRP

open YMFlow

variable (L : ℕ+) (i : Dir) (k : ℤ)

/-- The reflected plaquette: base point `Θx - e_i` if `i` is one of its directions. -/
def qp (p : Plaq (Torus L)) : Plaq (Torus L) :=
  (refl L i k p.1 - (if p.2.1.1 = i ∨ p.2.1.2 = i then unit i else 0), p.2)

variable {L i k}

theorem pull_link_ne {G : Type} [Group G] (U : Link (Torus L) → G) (e : Link (Torus L))
    (h : e.2 ≠ i) : pullAbs (tau L i k) (sg L i k) U e = U (refl L i k e.1, e.2) := by
  rw [pullAbs_apply, tau_def, sg_def]
  simp [h, sgn]

theorem pull_link_eq {G : Type} [Group G] (U : Link (Torus L) → G) (e : Link (Torus L))
    (h : e.2 = i) :
    pullAbs (tau L i k) (sg L i k) U e = (U (refl L i k e.1 - unit i, i))⁻¹ := by
  rw [pullAbs_apply, tau_def, sg_def]
  simp [h, sgn]

theorem qp_qp (p : Plaq (Torus L)) : qp L i k (qp L i k p) = p := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  by_cases h : a = i ∨ b = i
  · simp only [qp, h, if_true]
    ext1
    · simp [refl_sub_unit, refl_refl]
    · rfl
  · simp only [qp, h, if_false]
    ext1
    · simp [refl_refl]
    · rfl

theorem rho_hol_pull {N : ℕ} (U : Field (Torus L) (SU N)) (p : Plaq (Torus L)) :
    rho (hol (pullAbs (tau L i k) (sg L i k) U) p) = rho (hol U (qp L i k p)) := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  have hab' : a < b := hab
  by_cases ha : a = i
  · have hb : b ≠ i := by rintro rfl; exact absurd hab' (by rw [ha]; exact lt_irrefl _)
    have e1 : refl L i k x = (refl L i k x - unit i) + unit a := by rw [ha]; abel
    have e2 : refl L i k (x + unit a) = refl L i k x - unit i := by rw [ha, refl_add_unit]
    have e3 : refl L i k (x + unit b) - unit i = (refl L i k x - unit i) + unit b := by
      rw [refl_add_unit_ne L i k x hb]; abel
    simp only [hol, qp]
    rw [if_pos (Or.inl ha)]
    rw [pull_link_eq _ _ ha, pull_link_ne _ _ hb, pull_link_eq _ _ ha, pull_link_ne _ _ hb]
    simp only [e2, e3, ← e1]
    subst ha
    exact rho_aux1 _ _ _ _
  · by_cases hb : b = i
    · have e1 : refl L i k x = (refl L i k x - unit i) + unit b := by rw [hb]; abel
      have e2 : refl L i k (x + unit b) = refl L i k x - unit i := by rw [hb, refl_add_unit]
      have e3 : refl L i k (x + unit a) - unit i = (refl L i k x - unit i) + unit a := by
        rw [refl_add_unit_ne L i k x ha]; abel
      simp only [hol, qp]
      rw [if_pos (Or.inr hb)]
      rw [pull_link_ne _ _ ha, pull_link_eq _ _ hb, pull_link_ne _ _ ha, pull_link_eq _ _ hb]
      simp only [e2, e3, ← e1]
      subst hb
      exact rho_aux2 _ _ _ _
    · simp only [hol, qp, ha, hb, or_self, if_false, sub_zero]
      rw [pull_link_ne _ _ ha, pull_link_ne _ _ hb, pull_link_ne _ _ ha, pull_link_ne _ _ hb]
      simp only [refl_add_unit_ne L i k x ha, refl_add_unit_ne L i k x hb]

end YMFlow.M1.SiteRP
