module

public import YMFlow.M3.Proofs.Annulus.SmallCubic
public import YMFlow.M3.Proofs.Annulus.SmallGhost
public import YMFlow.M3.Proofs.Annulus.CoreSplit

/-!
# l.annulus, helper: the cubic graphs for `2 ≤ R ≤ 32`

The first cubic graph of (e.reduction) (`small_cubic_main`) and the varied cubic graphs (`small_vb`) are bounded
for `2 ≤ R ≤ 32`, by `cubic_bdd` with the growth and support of their lines.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart

variable {N : ℕ} {χ : ℝ → ℝ} {c' : ℝ} {Cj' : ℕ → ℝ}

lemma abs_tsum_le_of {ι : Type*} {f : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : Summable f → |∑' p, f p| ≤ B) :
    |∑' p, f p| ≤ B := by
  by_cases hs : Summable f
  · exact h hs
  · rw [tsum_eq_zero_of_not_summable hs, abs_zero]; exact hB

/-- **The first cubic graph is bounded for `2 ≤ R ≤ 32`.** -/
theorem small_cubic_main (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) {W0 : LocalTerms N c' Cj'} {X : Lie N}
    {c A : ℝ} (hc : 0 < c) (hW : WgtFacts W0 X c A) {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → R ≤ 32 → |∑' p, xSummand W0 X (psi1 χ R) (fun _ _ => G R) 2 p| ≤ C := by
  obtain ⟨Kψ, hKψ⟩ := psi1_bound hχ
  have hKψ0 : 0 ≤ Kψ := (abs_nonneg _).trans (hKψ 1 one_pos 0)
  obtain ⟨Kg, hKg0, m, hKg⟩ := lineGrowth_main hF
  obtain ⟨D, hD0, hD⟩ := cubic_bdd hLF hc hW m (κ := 2048) (by norm_num)
  refine ⟨D * (Kψ * (Kg * 33) ^ 3) * 33 ^ (3 * (m + 4) + 4), by positivity, fun R hR hR' => ?_⟩
  have hR0 : 0 < R := by linarith
  refine abs_tsum_le_of (by positivity) fun hs => ?_
  refine (hD R Kψ (Kg * (1 + R) ^ 1) (psi1 χ R) (fun _ _ => G R) hR0.le (by positivity)
    ⟨fun x => hKψ R hR0 x, hKg R hR, fun q r n w hL => (supp_main hχ (G R) hR0 q r n w hL).1⟩
    (fun _ _ => (comm_GS hF hR).2) hs).trans ?_
  have h1 : 1 + R ≤ 33 := by linarith
  rw [pow_one]
  gcongr

/-- **The varied cubic graphs are bounded for `2 ≤ R ≤ 32`.** -/
theorem small_vb (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) {W0 : LocalTerms N c' Cj'} {X : Lie N}
    {c A : ℝ} (hc : 0 < c) (hW : WgtFacts W0 X c A) {G : ℝ → TKer N (Link ℤ) (Link ℤ)}
    {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) {FI : FGIns N} {Cd : ℕ → ℝ} (hb : InsBd FI Cd) :
    ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → R ≤ 32 → InsAgree χ X FI R → InsSupp χ X R → ∀ b, |Vb W0 χ G X R b| ≤ C := by
  have key : ∀ b : Fin 3, ∃ C, 0 ≤ C ∧ ∀ R, 2 ≤ R → R ≤ 32 → InsAgree χ X FI R → InsSupp χ X R →
      |Vb W0 χ G X R b| ≤ C := by
    intro b
    obtain ⟨Kg, hKg0, m, hKg⟩ := lineGrowth_var hχ hF hb b
    obtain ⟨D, hD0, hD⟩ := cubic_bdd hLF hc hW m (κ := 2048) (by norm_num)
    refine ⟨D * (1 * (Kg * 33 ^ 2) ^ 3) * 33 ^ (3 * (m + 4) + 4), by positivity, fun R hR hR' hI hA => ?_⟩
    have hR0 : 0 < R := by linarith
    refine abs_tsum_le_of (by positivity) fun hs => ?_
    refine (hD R 1 (Kg * (1 + R) ^ 2) (fun _ => 1) (fun x => lst b (Vk χ X R x) (G R)) hR0.le (by positivity)
      ⟨fun x => by simp, hKg R hR hI hA, fun q r n w hL => (supp_var hχ hR hA b (G R) q r n w hL).1⟩
      (fun x c => commColourX_lst χ X R b (comm_GS hF hR).2 x c) hs).trans ?_
    have h1 : 1 + R ≤ 33 := by linarith
    gcongr
  obtain ⟨C, hC0, hC⟩ := unif (ι := Fin 3) (P := fun b C => ∀ R, 2 ≤ R → R ≤ 32 → InsAgree χ X FI R →
      InsSupp χ X R → |Vb W0 χ G X R b| ≤ C) key
    (fun b C C' h hP R hR hR' hI hA => (hP R hR hR' hI hA).trans h)
  exact ⟨C, hC0, fun R hR hR' hI hA b => hC b R hR hR' hI hA⟩

end YMFlow.M3.Proofs.Annulus
