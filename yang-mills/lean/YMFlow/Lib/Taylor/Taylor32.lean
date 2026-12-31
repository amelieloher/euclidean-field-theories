module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import YMFlow.M1.Defs.Common
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep04
public import YMFlow.Lib.OneStep.OneStep06
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Taylor.Taylor32

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Normal.Hess`
- `YMFlow.M1.Proofs.PerRule.Shift`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open YMFlow YMFlow.LocalTerms
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem hessian_eq_coverForm (W : LocalTerms N c Cj) (e e' : Link ℤ) (X' Y' : Lie N) :
    W.hessian e e' X' Y' = coverForm W.a 2 one_le_two ![e, e'] ![X', Y'] := by
  rw [YMFlow.Lib.OneStep.coverForm_eq, YMFlow.Lib.LatticeSym.tsum_cml_apply (YMFlow.Lib.OneStep.summable_sm W 2 one_le_two _)]
  unfold LocalTerms.hessian
  let S : Set (Pt ℤ × Finset (Link ℤ)) :=
    {t | (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2}
  have hm : ∀ (t : Pt ℤ × Finset (Link ℤ)) (f : Link ℤ),
      f ∈ shiftLinks t.1 t.2 ↔ ((f.1 - t.1, f.2)) ∈ t.2 := by
    intro t f
    have := YMFlow.Lib.Misc.mem_shiftLinks t.1 t.2 (f.1 - t.1, f.2)
    simp only [YMFlow.Lib.Misc.tl, sub_add_cancel] at this
    exact this
  have hS : ∀ t, t ∈ S ↔ ∀ i, ![e, e'] i ∈ shiftLinks t.1 t.2 := by
    intro t
    constructor
    · rintro ⟨h1, h2⟩ i
      fin_cases i
      · exact (hm t e).2 h1
      · exact (hm t e').2 h2
    · intro h
      exact ⟨(hm t e).1 (h 0), (hm t e').1 (h 1)⟩
  have hsupp : Function.support (fun t => (YMFlow.Lib.OneStep.sm W.a 2 ![e, e'] t) ![X', Y']) ⊆ S := by
    intro t ht
    rw [hS]
    by_contra h
    apply ht
    simp only [YMFlow.Lib.OneStep.sm_eq_zero h]
    rfl
  change ∑' t : S, W.hessTerm e e' X' Y' t = _
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun t => ?_
  obtain ⟨⟨x, X⟩, h1, h2⟩ := t
  have hmem : ∀ i, (![(e.1 - x, e.2), (e'.1 - x, e'.2)] : Fin 2 → Link ℤ) i ∈ X := by
    intro i; fin_cases i
    · exact h1
    · exact h2
  have hes : (![e, e'] : Fin 2 → Link ℤ) = fun i => YMFlow.Lib.Misc.tl x ((![(e.1 - x, e.2), (e'.1 - x, e'.2)] : Fin 2 → Link ℤ) i) := by
    funext i; fin_cases i <;> simp [YMFlow.Lib.Misc.tl]
  show _ = (YMFlow.Lib.OneStep.sm W.a 2 ![e, e'] (x, X)) ![X', Y']
  have key : YMFlow.Lib.OneStep.sm W.a 2 (fun i => YMFlow.Lib.Misc.tl x ((![(e.1 - x, e.2), (e'.1 - x, e'.2)] : Fin 2 → Link ℤ) i))
      (x, X) = derivForm (W.a X) X 2 ![(e.1 - x, e.2), (e'.1 - x, e'.2)] :=
    YMFlow.Lib.OneStep.sm_eq W.a W.dep 2 _ (x, X)
  rw [hes, key, derivForm_apply_mem _ _ _ _ hmem]
  unfold LocalTerms.hessTerm
  congr 1
  funext i
  fin_cases i <;> rfl

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem translate_atLink_PerRule (x : Pt ℤ) (ch : Link ℤ) (X : Lie N) :
    translate x (atLink ch X) = atLink (ch.1 - x, ch.2) X := by
  funext e
  simp only [translate, atLink, Pi.single_apply]
  simp only [YMFlow.Lib.Torus.shift_eq_iff]

theorem mixedDeriv_shift (G : Field ℤ (SU N) → ℝ) (x : Pt ℤ) {l : ℕ} (ch : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) (V : Field ℤ (SU N)) :
    mixedDeriv (fun V => G (translate x V)) (fun i => atLink (ch i) (Xs i)) V =
      mixedDeriv G (fun i => atLink ((ch i).1 - x, (ch i).2) (Xs i)) (translate x V) := by
  rw [mixedDeriv_translate]
  simp only [YMFlow.Lib.Taylor.translate_atLink_PerRule]

end YMFlow.Lib.Taylor
