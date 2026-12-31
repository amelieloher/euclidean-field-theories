module

public import YMFlow.M1.Proofs.Sbar.Lift
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import YMFlow.Defs.Symmetry
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Taylor.Taylor09

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

theorem norm_restrictL_le {R : Type} [DecidableEq R] {X Y : Finset (Link R)} (h : X ⊆ Y)
    (a : Y → Lie N) : ‖Lib.Resolvent.restrictL h a‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun e => ?_
  exact norm_le_pi_norm a ⟨e.1, h e.2⟩

section
variable {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
  (d : AdmissibleData N c C Cj L α H)

/-- The derivative of one term of the omitted sum. -/
theorem term_le (Θ : Sym (Torus L)) (X : Finset (Link (Torus L))) (i : ℕ) (hi : 1 ≤ i) (hi6 : i ≤ 6)
    {j : ℕ} (es : Fin j → Link (Torus L))
    (At : Fin i → (↥(Finset.univ : Finset (Link (Torus L))) → Lie N))
    (hAt1 : ∀ l e, ‖At l e‖ ≤ 1)
    (hAt0 : ∀ l (e : ↥(Finset.univ : Finset (Link (Torus L)))), (e : Link (Torus L)) ∉ Set.range es → At l e = 0)
    (U : Field (Torus L) (SU N)) :
    (‖derivX (fun V => d.E X (Θ.pull V)) Finset.univ U i At‖₊ : ℝ≥0∞) ≤
      if (∃ e ∈ X, Lib.Taylor.lkS Θ e ∈ Set.range es) then supDeriv (d.E X) X i else 0 := by
  have hdep := d.E_dep X
  have hX' := Lib.Taylor.dependsOn_pull' Θ hdep
  have hck := Lib.Taylor.isCk_pull' Θ hdep (d.E_smooth X)
  have hcd : ContDiffAt ℝ i (chart (fun V => d.E X (Θ.pull V)) (X.image (Lib.Taylor.lkS Θ)) U) 0 :=
    Lib.Taylor.contDiffAt_nat_of_isCk (k := 6) hck U hi6
  rw [Lib.Resolvent.derivX_restrict (Finset.subset_univ _) hX' U i hcd At,
    Lib.Taylor.derivX_pull_apply Θ hdep U i (fun l => Lib.Resolvent.restrictL (Finset.subset_univ _) (At l))]
  by_cases hc : ∃ e ∈ X, Lib.Taylor.lkS Θ e ∈ Set.range es
  · rw [if_pos hc]
    refine le_trans ?_ (Lib.Taylor.le_supDeriv (d.E X) X (Θ.pull U) i)
    have hn : ∀ l : Fin i, ‖Lib.Taylor.pullL Θ X U (Lib.Resolvent.restrictL (Finset.subset_univ _) (At l))‖ ≤ 1 := by
      intro l
      rw [LinearIsometryEquiv.norm_map]
      refine (norm_restrictL_le _ _).trans ?_
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (hAt1 l)
    have h1 := ContinuousMultilinearMap.le_opNorm (derivX (d.E X) X (Θ.pull U) i)
      (fun l => Lib.Taylor.pullL Θ X U (Lib.Resolvent.restrictL (Finset.subset_univ _) (At l)))
    have h2 : ∏ l : Fin i, ‖Lib.Taylor.pullL Θ X U (Lib.Resolvent.restrictL (Finset.subset_univ _) (At l))‖ ≤ 1 :=
      Finset.prod_le_one (fun l _ => norm_nonneg _) (fun l _ => hn l)
    have h3 : ‖derivX (d.E X) X (Θ.pull U) i
        (fun l => Lib.Taylor.pullL Θ X U (Lib.Resolvent.restrictL (Finset.subset_univ _) (At l)))‖ ≤
        ‖derivX (d.E X) X (Θ.pull U) i‖ := by
      refine h1.trans ?_
      calc _ ≤ ‖derivX (d.E X) X (Θ.pull U) i‖ * 1 := by gcongr
        _ = _ := mul_one _
    exact ENNReal.coe_le_coe.2 (by exact_mod_cast h3)
  · rw [if_neg hc]
    have hz : ∀ l : Fin i, Lib.Taylor.pullL Θ X U (Lib.Resolvent.restrictL (Finset.subset_univ _) (At l)) = 0 := by
      intro l
      have : Lib.Resolvent.restrictL (Finset.subset_univ (X.image (Lib.Taylor.lkS Θ))) (At l) = 0 := by
        funext e'
        obtain ⟨e', he'⟩ := e'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
        refine hAt0 l ⟨_, Finset.mem_univ _⟩ ?_
        rintro ⟨k, hk⟩
        exact hc ⟨e, he, ⟨k, hk⟩⟩
      rw [this, map_zero]
    rw [ContinuousMultilinearMap.map_coord_zero _ (⟨0, by omega⟩ : Fin i) (hz _)]
    simp

end

end YMFlow.M1.Sbar
