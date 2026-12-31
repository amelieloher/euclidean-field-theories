module

public import KPZ.Proofs.Sec09a.Room.ProfileLaw
import KPZ.Proofs.Sec09a.Room.Fields
import KPZ.Proofs.Foundations.TwoEnded

/-!
# Shear comparison of neighbour medians

The free-term comparison in Step 2 of the proof of Lemma 9.15.
The same countable dense family is translated with the terminal square.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Room

private theorem abs_lowerMedian_sub_le_of_pointwise {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G)
    {r : ℝ} (h : ∀ ω, |F ω - G ω| ≤ r) :
    |lowerMedian P F - lowerMedian P G| ≤ r := by
  rw [abs_le]
  have h₁ := lowerMedian_mono_ae P hF (hG.add_const r) (ae_of_all _ fun ω => by
    change F ω ≤ G ω + r
    linarith only [(abs_le.mp (h ω)).2])
  have h₂ := lowerMedian_mono_ae P hG (hF.add_const r) (ae_of_all _ fun ω => by
    change G ω ≤ F ω + r
    linarith only [(abs_le.mp (h ω)).1])
  rw [lowerMedian_add_const P hG] at h₁
  rw [lowerMedian_add_const P hF] at h₂
  exact ⟨by linarith, by linarith⟩

private theorem profile_sup_diff {ι : Type} [Nonempty ι] {F G : ι → ℝ}
    (hF : BddAbove (range F)) (hG : BddAbove (range G)) {r : ℝ}
    (h : ∀ i, |F i - G i| ≤ r) :
    |(⨆ i, F i) - ⨆ i, G i| ≤ r := by
  have h₁ : (⨆ i, F i) ≤ (⨆ i, G i) + r := ciSup_le fun i => by
    linarith only [(abs_le.mp (h i)).2, le_ciSup hG i]
  have h₂ : (⨆ i, G i) ≤ (⨆ i, F i) + r := ciSup_le fun i => by
    linarith only [(abs_le.mp (h i)).1, le_ciSup hF i]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If the free terms of two profiles differ by at most `r`, their
lower medians differ by at most `r` under shear. -/
public theorem profile_shear_median {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsWhiteNoise ⊤ ξ P)
    {t : ℝ} (ht : 2 ≤ t) (u : ℝ) (rev : Bool) (e : Plane)
    (x y : ℕ → Plane) (α β : ℕ → ℝ) {r : ℝ} (hαβ : ∀ i, |α i - β i| ≤ r) :
    let F (i : ℕ) (ω : Ω) : ℝ := twoEndedHeight η d v ξ 0 t (x i) (y i) ω
    let H (z w : Plane) (ω : Ω) : ℝ := if rev then twoEndedHeight η d v ξ u (u + t) w z ω
      else twoEndedHeight η d v ξ u (u + t) z w ω
    (∀ ω, BddAbove (range fun i => F i ω + α i)) →
    (∀ ω, BddAbove (range fun i => F i ω + β i)) →
    (∀ ω, BddAbove (range fun i => H (x i) (y i) ω + α i)) →
    (∀ ω, BddAbove (range fun i => H (x i) (y i + e) ω + β i)) →
      |lowerMedian P (fun ω => ⨆ i, H (x i) (y i) ω + α i) -
        lowerMedian P (fun ω => ⨆ i, H (x i) (y i + e) ω + β i)| ≤ r := by
  intro F H hFα hFβ hHα hHβ
  have hFm (i : ℕ) : Measurable (F i) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ 0 t (by linarith)).2.1 (x i) (y i)
  have hHm (z w : Plane) : Measurable (H z w) := by
    have hc := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ u (u + t) (by linarith)).2.1
    cases rev
    · exact hc z w
    · exact hc w z
  have hlaw (e' : Plane) (q : ℕ → ℝ)
      (hHb : ∀ ω, BddAbove (range fun i => H (x i) (y i + e') ω + q i))
      (hFb : ∀ ω, BddAbove (range fun i => F i ω + q i)) :
      IdentDistrib (fun ω => ⨆ i, H (x i) (y i + e') ω + q i)
        (fun ω => ⨆ i, F i ω + q i) P P := by
    apply iSup_identDistrib_of_finite (fun i => (hHm _ _).add_const _) (fun i => (hFm i).add_const _)
      hHb hFb
    intro n
    cases rev
    · exact finite_profile_identDistrib
        (height_family_shear (η := η) hξ hd hv ht u e' (fun j : Fin (n + 1) => x j) (fun j => y j))
        (fun j => q j)
    · exact finite_profile_identDistrib
        (height_family_reverse_shear (η := η) hξ hd hv ht u e'
          (fun j : Fin (n + 1) => x j) (fun j => y j)) (fun j => q j)
  have he := lowerMedian_eq_of_identDistrib (hlaw e β hHβ hFβ)
  have h₀ := lowerMedian_eq_of_identDistrib (hlaw 0 α (by simpa only [add_zero] using hHα) hFα)
  simp only [add_zero] at h₀
  rw [he, h₀]
  apply abs_lowerMedian_sub_le_of_pointwise P (Measurable.iSup fun i => (hFm i).add_const _)
    (Measurable.iSup fun i => (hFm i).add_const _)
  intro ω
  exact profile_sup_diff (hFα ω) (hFβ ω) fun i => by
    simpa only [add_sub_add_left_eq_sub] using hαβ i

end KPZ.Room
