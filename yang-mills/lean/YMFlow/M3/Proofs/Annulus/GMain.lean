module

public import YMFlow.M3.Proofs.Annulus.GIdent
public import YMFlow.M3.Proofs.Annulus.VarComm

/-!
# l.annulus, helper: the main ghost graph (B:939-944, B:976-986)

`ghost_main`: `|½·ghostGraph(ψ₁, 𝒩_R, 𝒩_R, 𝒢_R) - ∫ψ₁𝔑_x(N̊*_R, G̊_R, N̊_R)| ≤ C R⁻¹` for `R ≥ 32`, given the absolute
convergence of the ghost graph (l.reduction, `PsiAbsConv`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart MeasureTheory
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ} {χ : ℝ → ℝ}

lemma ghostF_cd (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) {R : ℝ} (hR : 32 ≤ R) :
    ContDiff ℝ 3 (ghostF χ X a d R) ∧ HasCompactSupport (ghostF χ X a d R) := by
  obtain ⟨C, -, hC⟩ := bdR_ghostF hχ X a d
  have hR0 : 0 < R := by linarith
  have hts : tsupport (ghostF χ X a d R) ⊆ OA (1 / 8) 8 R := by
    refine (closure_minimal (fun y hy => ghostF_supp hχ X a d hR0 hy) (isClosed_ann R (2 * R))).trans ?_
    intro y hy; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨((hC R hR).global (by positivity) hts).1, HasCompactSupport.intro (isCompact_closedBall 0 (2 * R))
    fun y hy => ?_⟩
  by_contra h
  have := (ghostF_supp hχ X a d hR0 h).2
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  linarith [YMFlow.Lib.Poly.norm_le_enorm4 y]

lemma ghostF_int (hχ : IsCutoff χ) (X : Lie N) (a d : Dir) {R : ℝ} (hR : 32 ≤ R) :
    Integrable (ghostF χ X a d R) :=
  (ghostF_cd hχ X a d hR).1.continuous.integrable_of_hasCompactSupport (ghostF_cd hχ X a d hR).2

/-- **The integral of the main ghost graph** as the sum of the integrals of the loops. -/
lemma ghost_int_eq (hχ : IsCutoff χ) (X : Lie N) {R : ℝ} (hR : 32 ≤ R) :
    ∫ y, psi1 χ R y * Ngraph y (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R) =
      (1 / 2 : ℝ) * ∑ s : Dir × Dir × Bool × Bool, ∫ y, ghostF χ X s.1 s.2.1 R y := by
  have e1 : (fun y => psi1 χ R y * Ngraph y (fun t => NcircStar X t R) (fun t => Gcirc X t R)
      (fun t => Ncirc X t R)) = fun y => 2 * ∑ a, ∑ d, ghostF χ X a d R y := by
    funext y
    rw [← gCont_ident]
    simp only [ghostF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [e1, integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun d _ =>
    ghostF_int hχ X a d hR]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun d _ => ghostF_int hχ X a d hR, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  push_cast
  ring

/-- **The main ghost graph.** -/
theorem ghost_main (hχ : IsCutoff χ) {c' : ℝ} {Cj' : ℕ → ℝ} (W0 : LocalTerms N c' Cj') (X : Lie N)
    (G : ℝ → TKer N (Link ℤ) (Link ℤ)) (S : ℝ → TKer N (Pt ℤ) (Pt ℤ)) (hF : IsFundSol W0 X G S) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R →
      Summable (fun p => |(oneLatticeG X).ghostSummand (psi1 χ R) (M3.nOf X (S R)).labGF
        (M3.nOf X (S R)).labGF (G R).labFF 2 p|) →
      |(1 / 2 : ℝ) * (oneLatticeG X).ghostGraph (psi1 χ R) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF
          (G R).labFF 2 -
        ∫ y, psi1 χ R y * Ngraph y (fun t => NcircStar X t R) (fun t => Gcirc X t R) (fun t => Ncirc X t R)| ≤
        C * R⁻¹ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := ghost_v hχ W0 X G S hF
  obtain ⟨C₂, hC₂0, hC₂⟩ := unif (ι := Dir × Dir) (P := fun ad C => ∀ R, 32 ≤ R →
      |∑' v : Pt ℤ, ghostF χ X ad.1 ad.2 R (midpt ((0 : Pt ℤ), ad.1) - midpt (v, ad.2)) -
        ∫ y, ghostF χ X ad.1 ad.2 R y| ≤ C * R⁻¹) (fun ad => ghost_lat_v hχ X ad.1 ad.2)
    (fun _ C C' h hP R hR => (hP R hR).trans (mul_le_mul_of_nonneg_right h (by
      have : 0 < R := by linarith
      positivity)))
  refine ⟨32 * (C₁ + C₂), by positivity, fun R hR hs => ?_⟩
  have hR2 : (2 : ℝ) ≤ R := by linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hCG, hCS, -⟩ := hF.1 R hR2
  have hN : (M3.nOf X (S R)).CommColourX X :=
    commColourX_mul_gen (YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCS) (commColourX_adj X)
  have hG : (G R).CommColourX X := YMFlow.Lib.SUChart.commColourX_of_commCentraliser hCG
  obtain ⟨-, hsplit⟩ := ghost_split X (psi1 χ R) (M3.nOf X (S R)) (M3.nOf X (S R)) (G R) hN hG 2 hs
  have eG : (oneLatticeG X).ghostGraph (psi1 χ R) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF (G R).labFF 2 =
      ∑' p, (oneLatticeG X).ghostSummand (psi1 χ R) (M3.nOf X (S R)).labGF (M3.nOf X (S R)).labGF
        (G R).labFF 2 p := rfl
  rw [eG, hsplit, ghost_int_eq hχ X hR, ← mul_sub, ← Finset.sum_sub_distrib]
  have hb : ∀ s : Dir × Dir × Bool × Bool,
      |∑' v : Pt ℤ, psi1 χ R (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) *
          tT (gLoop X (M3.nOf X (S R)) (M3.nOf X (S R)) (G R) s.1 s.2.1 s.2.2.1 s.2.2.2 v) 2 -
        ∫ y, ghostF χ X s.1 s.2.1 R y| ≤ (C₁ + C₂) * R⁻¹ := fun s => by
    have h1 := hC₁ R hR s.1 s.2.1 s.2.2.1 s.2.2.2
    have h2 := hC₂ (s.1, s.2.1) R hR
    have := abs_sub_le (∑' v : Pt ℤ, psi1 χ R (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)) *
          tT (gLoop X (M3.nOf X (S R)) (M3.nOf X (S R)) (G R) s.1 s.2.1 s.2.2.1 s.2.2.2 v) 2)
      (∑' v : Pt ℤ, ghostF χ X s.1 s.2.1 R (midpt ((0 : Pt ℤ), s.1) - midpt (v, s.2.1)))
      (∫ y, ghostF χ X s.1 s.2.1 R y)
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc (1 / 2 : ℝ) * |∑ s : Dir × Dir × Bool × Bool, _| ≤
        (1 / 2 : ℝ) * ∑ _s : Dir × Dir × Bool × Bool, (C₁ + C₂) * R⁻¹ :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => hb s))
          (by norm_num)
    _ = 32 * (C₁ + C₂) * R⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        rw [show Fintype.card Dir = 4 from rfl]
        push_cast
        ring

end YMFlow.M3.Proofs.Annulus
