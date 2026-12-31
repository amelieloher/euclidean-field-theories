module

public import YMFlow.M1.Proofs.SiteRP.Plaq
public import YMFlow.M1.Proofs.SiteRP.Half

/-!
# The links of the reflected plaquette (helper of SiteRP)
-/

@[expose] public section

namespace YMFlow.M1.SiteRP

open YMFlow

variable {L : ℕ+} {i : Dir} {k : ℤ}

/-- The links of `qp p` are the reflections of the links of `p`. -/
theorem tau_links_qp (p : Plaq (Torus L)) (j : Fin 4) :
    ∃ j' : Fin 4, tau L i k ((qp L i k p).links j) = p.links j' := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  have hab' : a < b := hab
  by_cases ha : a = i
  · have hb : b ≠ i := by rintro rfl; exact absurd hab' (by rw [ha]; exact lt_irrefl _)
    simp only [qp, Plaq.links]
    rw [if_pos (Or.inl ha)]
    fin_cases j
    · refine ⟨0, ?_⟩
      simp only [ha, sub_add_cancel, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, tau_def, ↓reduceIte, refl_sub_unit, refl_refl, add_sub_cancel_right]
    · refine ⟨3, ?_⟩
      simp only [ha, sub_add_cancel, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, tau_def, hb, ↓reduceIte, refl_refl, Matrix.cons_val]
    · refine ⟨2, ?_⟩
      simp only [ha, sub_add_cancel, Fin.reduceFinMk, Matrix.cons_val, tau_def, ↓reduceIte, refl_add_unit_ne L i k _ hb, refl_sub_unit, refl_refl, Fin.isValue, Prod.mk.injEq, and_true]
      try abel
    · refine ⟨1, ?_⟩
      simp only [ha, sub_add_cancel, Fin.reduceFinMk, Matrix.cons_val, tau_def, hb, ↓reduceIte, refl_sub_unit, refl_refl, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
  · by_cases hb : b = i
    · simp only [qp, Plaq.links]
      rw [if_pos (Or.inr hb)]
      fin_cases j
      · refine ⟨2, ?_⟩
        simp only [hb, sub_add_cancel, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, tau_def, ha, ↓reduceIte, refl_sub_unit, refl_refl, Matrix.cons_val]
      · refine ⟨1, ?_⟩
        simp only [hb, sub_add_cancel, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, tau_def, ↓reduceIte, refl_add_unit_ne L i k _ ha, refl_sub_unit, refl_refl, Prod.mk.injEq, and_true]
        try abel
      · refine ⟨0, ?_⟩
        simp only [hb, sub_add_cancel, Fin.reduceFinMk, Matrix.cons_val, tau_def, ha, ↓reduceIte, refl_refl, Fin.isValue, Matrix.cons_val_zero]
      · refine ⟨3, ?_⟩
        simp only [hb, sub_add_cancel, Fin.reduceFinMk, Matrix.cons_val, tau_def, ↓reduceIte, refl_sub_unit, refl_refl, add_sub_cancel_right, Fin.isValue]
    · simp only [qp, Plaq.links]
      rw [if_neg (by tauto), sub_zero]
      fin_cases j
      · refine ⟨0, ?_⟩
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, tau_def, ha, ↓reduceIte, refl_refl]
      · refine ⟨1, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, tau_def, hb, ↓reduceIte, refl_add_unit_ne L i k _ ha, refl_refl]
      · refine ⟨2, ?_⟩
        simp only [Fin.reduceFinMk, Matrix.cons_val, tau_def, ha, ↓reduceIte, refl_add_unit_ne L i k _ hb, refl_refl, Fin.isValue]
      · refine ⟨3, ?_⟩
        simp only [Fin.reduceFinMk, Matrix.cons_val, tau_def, hb, ↓reduceIte, refl_refl, Fin.isValue]

variable (i k) in
/-- All four links of `p` lie in `Λ_+`. -/
def Pp (p : Plaq (Torus L)) : Prop := ∀ j : Fin 4, p.links j ∈ halfLinks L i k

variable (i k) in
/-- All four reflected links of `p` lie in `Λ_+`. -/
def Pm (p : Plaq (Torus L)) : Prop := ∀ j : Fin 4, tau L i k (p.links j) ∈ halfLinks L i k

theorem forall_fin_four (P : Fin 4 → Prop) : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j => by fin_cases j <;> assumption⟩

theorem Pm_qp_iff (p : Plaq (Torus L)) : Pm i k (qp L i k p) ↔ Pp i k p := by
  constructor
  · intro hm j
    obtain ⟨j', hj'⟩ := tau_links_qp (i := i) (k := k) (qp L i k p) j
    rw [qp_qp] at hj'
    have := hm j'
    rw [← hj', tau_tau] at this
    exact this
  · intro hp j
    obtain ⟨j', hj'⟩ := tau_links_qp (i := i) (k := k) p j
    rw [hj']
    exact hp j'

theorem Pp_or_Pm (h4 : 4 ≤ (L : ℕ)) (hpar : (L : ℕ) % 2 = 0) (p : Plaq (Torus L)) :
    Pp i k p ∨ Pm i k p := by
  haveI : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  have hab' : a < b := hab
  have c1 : ∀ c, (x + (unit c : Pt (Torus L))) i - (k : Torus L) =
      (x i - (k : Torus L)) + if c = i then 1 else 0 := by
    intro c
    simp [unit_apply, eq_comm]
    ring
  have hz := ZMod.val_lt (x i - (k : Torus L))
  simp only [Pp, Pm, forall_fin_four, Plaq.links, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  simp only [mem_halfLinks_tau_iff i k h4 hpar]
  simp only [mem_halfLinks_iff i k h4, c1]
  by_cases ha : a = i
  · have hb : b ≠ i := by rintro rfl; exact absurd hab' (by rw [ha]; exact lt_irrefl _)
    simp only [ha, hb, if_true, if_false, add_zero]
    rw [val_add_one']
    split_ifs <;> omega
  · by_cases hb : b = i
    · simp only [ha, hb, if_true, if_false, add_zero]
      rw [val_add_one']
      split_ifs <;> omega
    · simp only [ha, hb, if_false, add_zero]
      omega

end YMFlow.M1.SiteRP
