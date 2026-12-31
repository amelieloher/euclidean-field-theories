module

public import YMFlow.M2.Proofs.ContractionStep.WL
public import YMFlow.Lib.Misc.Misc13

/-!
# p.contraction: the remainder of a flow as a weakly local action

The terms of `𝓡_m` (Paper `Flow.remTerm`) come in translation orbits: `RemIdx m q ≃ TIdx × ℤ⁴`
(`remEquiv`; for the terms of `S̄_m` the position is `σ y`, by `translate_pull`, copied from M2
`Proofs/Remainder/TM/NM/{Sym,Torus,Curl}.lean`). With the group functions `g_i` of `Remainder.Terms`
(x.remainder) and the construction of `WL`, the remainder is a weakly local action whose derivatives are
the sums of the termwise derivatives.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ContractionStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-! ## Point symmetries (copied from M2 `Proofs/Remainder/TM/NM`) -/

theorem ap_inv_ap (σ : PointSym) (x : Pt ℤ) : Lib.Misc.papp σ (Lib.Misc.papp (inversePointSym σ) x) = x := by
  funext k
  simp only [Lib.Misc.papp_apply, inversePointSym, Equiv.symm_symm, Equiv.apply_symm_apply]
  split_ifs <;> ring

theorem applyLink_gen (σ : PointSym) (x : Pt ℤ) (i : Dir) :
    (σ.toSym : Sym ℤ).applyLink (x, i) =
      if σ.2 (σ.1 i) then ((Lib.Misc.papp σ x - unit (σ.1 i), σ.1 i), false) else ((Lib.Misc.papp σ x, σ.1 i), true) := by
  simp only [Sym.applyLink, Lib.Misc.papp, PointSym.toSym]

theorem translate_pull {G : Type} [Group G] (σ : PointSym) (z : Pt ℤ) (V : Field ℤ G) :
    (σ.toSym : Sym ℤ).pull (translate (Lib.Misc.papp σ z) V) = translate z ((σ.toSym : Sym ℤ).pull V) := by
  funext ⟨y, i⟩
  simp only [Sym.pull, applyLink_gen, translate, Lib.Misc.papp_add]
  by_cases h : σ.2 (σ.1 i) = true
  · simp only [h, if_true, Bool.false_eq_true, if_false]
    rw [sub_add_eq_add_sub]
  · simp [h]

/-! ## The translation orbits of the terms -/

/-- The orbits: the sets `Y` of the terms of `β_m W̃`, the triples `(σ, X, e₀)` of `S̄_m`, the pairs
`(h, Y)` of the actions. -/
abbrev TIdx (F : Flow K) (m q : ℕ) : Type :=
  Finset (Link ℤ) ⊕ ((PointSym × {X : Finset (Link (Torus (F.side m))) // F.Retained m X}) ×
    Link (Torus (F.side m))) ⊕ (Fin (q + 1) × Finset (Link ℤ))

/-- A term is an orbit and a position. -/
def remEquiv (F : Flow K) (m q : ℕ) : F.RemIdx m q ≃ TIdx F m q × Pt ℤ where
  toFun
    | Sum.inl t => (Sum.inl t.2, t.1)
    | Sum.inr (Sum.inl ⟨⟨σ, X⟩, e₀, y⟩) => (Sum.inr (Sum.inl ⟨⟨σ, X⟩, e₀⟩), Lib.Misc.papp σ y)
    | Sum.inr (Sum.inr ⟨h, t⟩) => (Sum.inr (Sum.inr ⟨h, t.2⟩), t.1)
  invFun
    | (Sum.inl Y, x) => Sum.inl (x, Y)
    | (Sum.inr (Sum.inl ⟨⟨σ, X⟩, e₀⟩), z) => Sum.inr (Sum.inl ⟨⟨σ, X⟩, e₀, Lib.Misc.papp (inversePointSym σ) z⟩)
    | (Sum.inr (Sum.inr ⟨h, Y⟩), x) => Sum.inr (Sum.inr ⟨h, (x, Y)⟩)
  left_inv := by
    rintro (⟨x, Y⟩ | ⟨⟨σ, X⟩, e₀, y⟩ | ⟨h, x, Y⟩)
    · rfl
    · simp only [Lib.Misc.papp_inv]
    · rfl
  right_inv := by
    rintro ⟨Y | ⟨⟨σ, X⟩, e₀⟩ | ⟨h, Y⟩, x⟩
    · rfl
    · simp only [ap_inv_ap]
    · rfl

theorem remTerm_translate (F : Flow K) (m : ℕ) (hm : F.Def m) {q : ℕ} {c' : ℝ} {Cj' : ℕ → ℝ}
    (W : Fin (q + 1) → LocalAction N c' Cj') (p : TIdx F m q × Pt ℤ) (A : Field ℤ (Lie N)) :
    F.remTerm m hm q W ((remEquiv F m q).symm p) A =
      F.remTerm m hm q W ((remEquiv F m q).symm (p.1, 0)) (translate p.2 A) := by
  obtain ⟨Y | ⟨⟨σ, X⟩, e₀⟩ | ⟨h, Y⟩, z⟩ := p
  · show F.βs m * F.Wterm m hm Y (translate z (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))) =
      F.βs m * F.Wterm m hm Y (translate 0 (expField (F.βs m ^ (-(1 : ℝ) / 2) • translate z A)))
    rw [expField_smul_translate, translate_zero']
  · show (if e₀ ∈ X.1 then _ * (F.adm m hm).E X.1 (Flow.pullTorus e₀ (translate (Lib.Misc.papp (inversePointSym σ) z)
        ((σ.toSym : Sym ℤ).pull (expField (F.βs m ^ (-(1 : ℝ) / 2) • A))))) else 0) =
      (if e₀ ∈ X.1 then _ * (F.adm m hm).E X.1 (Flow.pullTorus e₀ (translate (Lib.Misc.papp (inversePointSym σ) 0)
        ((σ.toSym : Sym ℤ).pull (expField (F.βs m ^ (-(1 : ℝ) / 2) • translate z A))))) else 0)
    rw [expField_smul_translate, Lib.Misc.papp_zero, translate_zero', ← translate_pull, ap_inv_ap]
  · show -(F.βs m ^ ((1 : ℝ) - (h : ℕ)) *
        (W h).a Y (translate z (expField (F.βs m ^ (-(1 : ℝ) / 2) • A)))) =
      -(F.βs m ^ ((1 : ℝ) - (h : ℕ)) *
        (W h).a Y (translate 0 (expField (F.βs m ^ (-(1 : ℝ) / 2) • translate z A))))
    rw [expField_smul_translate, translate_zero']

end YMFlow.M2.Proofs.ContractionStep
