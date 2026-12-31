module

public import YMFlow.M2.Proofs.GaussAverage.Smooth
public import YMFlow.M2.Proofs.GaussAverage.Every
public import YMFlow.Lib.Taylor.Taylor13

/-!
# l.gaussaverage, helper: the terms of the remainder

From x.remainder (terms): every term `𝓡_i(A) = g_i(exp(β^{-1/2} A))` with `g_i` a `C⁶` function of the
links of a finite set; so `𝓡_i` depends on finitely many links, and its coordinate derivatives and the size of
their sum over the terms are measurable functions of the field.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem rem_repr (hT : Remainder.Terms N ε K) (q : ℕ) {c' : ℝ} {Cj' : ℕ → ℝ} (F : Flow K) (m : ℕ)
    (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) :
    ∃ (g : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)), IsCk 3 g X ∧
      ∀ A, F.remTerm m hm q W i A = Lib.Taylor.gX g X (projX (F.βs m) X A) := by
  obtain ⟨g, hg, -, hX, -⟩ := hT q c' Cj' F m hm W
  obtain ⟨X, hdep, hck⟩ := hX i
  refine ⟨g i, X, fun U => (hck U).of_le (by norm_num), fun A => ?_⟩
  rw [hg i A, eq_gX hdep]

theorem rem_dep (hT : Remainder.Terms N ε K) (q : ℕ) {c' : ℝ} {Cj' : ℕ → ℝ} (F : Flow K) (m : ℕ)
    (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) :
    ∃ S : Finset (Link ℤ), ∀ B B' : Field ℤ (Lie N), (∀ e ∈ S, B e = B' e) →
      F.remTerm m hm q W i B = F.remTerm m hm q W i B' := by
  obtain ⟨g, X, -, hr⟩ := rem_repr hT q F m hm W i
  refine ⟨X, fun B B' h => ?_⟩
  rw [hr, hr]
  congr 1
  funext l
  simp only [projX, h l.1 l.2]

theorem rem_meas (hT : Remainder.Terms N ε K) (q : ℕ) {c' : ℝ} {Cj' : ℕ → ℝ} (F : Flow K) (m : ℕ)
    (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj') (i : F.RemIdx m q) {j : ℕ} (hj : j ≤ 3)
    (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) :
    Measurable fun B => dirDeriv (F.remTerm m hm q W i) B es Xs := by
  obtain ⟨g, X, hg, hr⟩ := rem_repr hT q F m hm W i
  exact measurable_dirDeriv_gX hg hr hj es Xs

instance (F : Flow K) (m q : ℕ) : Countable (F.RemIdx m q) := by
  unfold Flow.RemIdx; infer_instance

theorem rem_cdm_meas (hT : Remainder.Terms N ε K) (q : ℕ) {c' : ℝ} {Cj' : ℕ → ℝ} (F : Flow K) (m : ℕ)
    (hm : F.Def m) (W : Fin (q + 1) → LocalAction N c' Cj') {j : ℕ} (hj : j ≤ 3)
    (es : Fin j → Link ℤ) :
    Measurable fun B => coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q W i) B es Xs) := by
  unfold coordDerivMax
  refine Measurable.iSup fun as => ?_
  have hm' : Measurable fun B => ∑' i, dirDeriv (F.remTerm m hm q W i) B es
      (fun k => lieBasis N (as k)) :=
    Measurable.tsum fun i => rem_meas hT q F m hm W i hj _ _
  exact hm'.nnnorm.coe_nnreal_ennreal

end YMFlow.M2.Proofs.GaussAverage
