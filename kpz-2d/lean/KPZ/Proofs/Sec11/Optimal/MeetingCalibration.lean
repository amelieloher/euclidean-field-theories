module

import KPZ.Proofs.Common.FiniteSums
public import KPZ.Statements.Sec11.Optimal
import Mathlib.Tactic.Linarith

/-! # Additivity and restriction of an optimal path -/

namespace KPZ

private theorem optimal_three {L : Landscape} {X : Path} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (h : IsOptimalPath L a c (hab.trans hbc) X) :
    landscapeValue L a c (hab.trans hbc) (X a) (X c) =
      landscapeValue L a b hab (X a) (X b) + landscapeValue L b c hbc (X b) (X c) := by
  let times : Fin 3 → ℝ := ![a, b, c]
  have mono : StrictMono times := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab
    · exact hbc
  calc
    _ = ∑ i : Fin 2, landscapeValue L (times i.castSucc) (times i.succ)
        (mono Fin.castSucc_lt_succ) (X (times i.castSucc)) (X (times i.succ)) :=
      h 1 times mono rfl rfl
    _ = _ := by rw [Fin.sum_univ_two]; rfl

private theorem optimal_four {L : Landscape} {X : Path} {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (h : IsOptimalPath L a d (hab.trans (hbc.trans hcd)) X) :
    landscapeValue L a d (hab.trans (hbc.trans hcd)) (X a) (X d) =
      landscapeValue L a b hab (X a) (X b) +
        (landscapeValue L b c hbc (X b) (X c) + landscapeValue L c d hcd (X c) (X d)) := by
  let times : Fin 4 → ℝ := ![a, b, c, d]
  have mono : StrictMono times := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
  calc
    _ = ∑ i : Fin 3, landscapeValue L (times i.castSucc) (times i.succ)
        (mono Fin.castSucc_lt_succ) (X (times i.castSucc)) (X (times i.succ)) :=
      h 2 times mono rfl rfl
    _ = _ := by rw [Fin.sum_univ_three, add_assoc]; rfl

public theorem optimal_path_calibration {L : Landscape} {X : Path} {s t : ℝ} {hst : s < t}
    (hX : IsOptimalPath L s t hst X) :
    ∃ V : ℝ → ℝ, ∀ u v (huv : u < v), s ≤ u → v ≤ t →
      landscapeValue L u v huv (X u) (X v) = V v - V u := by
  classical
  refine ⟨fun u => if h : s < u then landscapeValue L s u h (X s) (X u) else 0, ?_⟩
  intro u v huv hsu hvt
  rcases hsu.eq_or_lt with rfl | hsu
  · simp only [dite_eq_left huv, lt_irrefl, dite_false, sub_zero]
  · simp only [dite_eq_left hsu, dite_eq_left (hsu.trans huv)]
    have h₁ := optimal_three hsu (huv.trans_le hvt) hX
    rcases hvt.lt_or_eq with hvt | rfl
    · have h₂ := optimal_three (hsu.trans huv) hvt hX
      have h₃ := optimal_four hsu huv hvt hX
      linarith only [h₂, h₃]
    · linarith only [h₁]

public theorem optimal_of_calibration {L : Landscape} {X : Path} {s t : ℝ} (hst : s < t) (V : ℝ → ℝ)
    (hV : ∀ u v (huv : u < v), s ≤ u → v ≤ t →
      landscapeValue L u v huv (X u) (X v) = V v - V u) : IsOptimalPath L s t hst X := by
  intro n u hu hfirst hlast
  rw [hV s t hst le_rfl le_rfl]
  calc
    _ = ∑ i : Fin (n + 1), (V (u i.succ) - V (u i.castSucc)) := by
      rw [KPZ.sum_fin_succ_sub (n + 1) (fun i => V (u i)), hfirst, hlast]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hV _ _ _ (hfirst ▸ hu.monotone (Fin.zero_le _))
        (hlast ▸ hu.monotone (Fin.le_last _))).symm

end KPZ
