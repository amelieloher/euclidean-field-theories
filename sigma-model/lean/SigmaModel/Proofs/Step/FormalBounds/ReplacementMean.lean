module

public import SigmaModel.Proofs.Step.FormalBounds.ReplacementExponent
public import SigmaModel.Proofs.Step.FormalBounds.WickCurve
public import SigmaModel.Proofs.Step.Evaluation.DegreeBounds

/-!
# Polynomial curves for averaged and connected retained coefficients (L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

open StepEvaluation

variable {X X' : Type}

theorem gramMean_curve {D E : ℕ} {F : ℝ → Gram X X'} (hF : GramCurve D F)
    (n : ℕ) (C H : X → X → ℝ) (hd : ∀ t, LetterDegree E (F t))
    (hs : ∀ t, (F t).HasMean n (fun x y => C x y + t * H x y)) :
    GramCurve (D + E) (fun t => gramMean n (fun x y => C x y + t * H x y) (F t)) := by
  unfold gramMean
  apply gramCurve_gramSum _ hs
  intro m k
  simp only [MvPowerSeries.coeff_smul]
  by_cases hm : m.sum (fun _ i => i) ≤ E
  · exact curve_mul (hF m) (polyMean_coeff_curve n C H (MvPolynomial.monomial m 1) E
      ((MvPolynomial.totalDegree_monomial_le _ _).trans hm) k)
  · have hzero (t : ℝ) : MvPowerSeries.coeff m (F t) = 0 :=
      hd t m (lt_of_not_ge hm)
    simp only [hzero, zero_mul]
    exact curve_const 0 _

theorem gramCov_curve {D E : ℕ} {F G : ℝ → Gram X X'}
    (hF : GramCurve D F) (hG : GramCurve D G) (n : ℕ) (C H : X → X → ℝ)
    (hd : ∀ t, LetterDegree E (F t)) (he : ∀ t, LetterDegree E (G t))
    (hs : ∀ t, (F t).HasCov n (fun x y => C x y + t * H x y) (G t)) :
    GramCurve ((D + E) + (D + E)) (fun t =>
      gramCov n (fun x y => C x y + t * H x y) (F t) (G t)) := by
  have h₁ := gramMean_curve (gramCurve_mul hF hG) n C H
    (fun t => (hd t).mul (he t)) (fun t => (hs t).2.2)
  have h₂ := gramCurve_mul (gramMean_curve hF n C H hd (fun t => (hs t).1))
    (gramMean_curve hG n C H he (fun t => (hs t).2.1))
  exact gramCurve_sub (gramCurve_mono h₁ (by omega)) h₂

namespace ReplacementLine

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {I : FormalInput G G'} {c : ℝ} {σ : ℕ × ℕ → ℝ} (L : ReplacementLine I c σ)
variable {C H : G → G → ℝ}
variable (hC : ∀ t x y, (L.ops t).cov x y = C x y + t * H x y)
variable (hs : ∀ t, (L.input t).HasPairSums)

theorem term_curve (Y : G') (j : ℕ) (hj : j ≤ 5) :
    GramCurve 433 (fun t => (L.input t).term j Y) :=
  L.exponent_curve Y (j + 2) (by omega)

include hC hs

theorem termMean_curve (Y : G') (j : ℕ) (hj : j ≤ 5) :
    GramCurve 3433 (fun t => (L.input t).avgNoise ((L.input t).term j Y)) := by
  have h (t : ℝ) : (L.ops t).cov = fun x y => C x y + t * H x y := by
    funext x y
    exact hC t x y
  have hm (t : ℝ) : ((L.input t).term j Y).HasMean I.n (fun x y => C x y + t * H x y) := by
    rw [← h t]
    exact (hs t Y).1 j hj
  have he : (fun t => (L.input t).avgNoise ((L.input t).term j Y)) =
      (fun t => gramMean I.n (fun x y => C x y + t * H x y) ((L.input t).term j Y)) := by
    funext t
    change gramMean I.n (L.ops t).cov ((L.input t).term j Y) = _
    rw [h t]
  rw [he]
  exact gramMean_curve (L.term_curve Y j hj) I.n C H
    (fun t => exponent_degree (L.input t) Y (j + 2)) hm

theorem termCov_curve (Y Z : G') (i j : ℕ) (hi : i ≤ 5) (hj : j ≤ 5) :
    GramCurve 6866 (fun t =>
      gramCov I.n (L.ops t).cov ((L.input t).term i Y) ((L.input t).term j Z)) := by
  have h (t : ℝ) : (L.ops t).cov = fun x y => C x y + t * H x y := by
    funext x y
    exact hC t x y
  have hm (t : ℝ) : ((L.input t).term i Y).HasCov I.n (fun x y => C x y + t * H x y)
      ((L.input t).term j Z) := by
    rw [← h t]
    exact ((hs t Y).2 i hi j hj).1 Z
  rw [show (fun t => gramCov I.n (L.ops t).cov ((L.input t).term i Y) ((L.input t).term j Z)) =
      (fun t => gramCov I.n (fun x y => C x y + t * H x y)
        ((L.input t).term i Y) ((L.input t).term j Z)) by funext t; rw [h t]]
  exact gramCov_curve (L.term_curve Y i hi) (L.term_curve Z j hj) I.n C H
    (fun t => exponent_degree (L.input t) Y (i + 2))
    (fun t => exponent_degree (L.input t) Z (j + 2)) hm

theorem second_curve (Y : G') :
    GramCurve 6866 (fun t => (L.input t).second Y) :=
  gramCurve_mono (gramCurve_neg (L.termMean_curve hC hs Y 2 (by decide))) (by decide)

theorem fourth_curve (Y : G') :
    GramCurve 6866 (fun t => (L.input t).fourth Y) := by
  have hc := gramCurve_gramSum
    (fun Z => L.termCov_curve hC hs Y Z 2 2 (by decide) (by decide))
    (fun t => ((hs t Y).2 2 (by decide) 2 (by decide)).2)
  exact gramCurve_sub
    (gramCurve_mono (gramCurve_neg (L.termMean_curve hC hs Y 4 (by decide))) (by decide))
    (gramCurve_smul (curve_const (1 / 2) 0) hc)

theorem lowCoef_curve (Y : G') (j : ℕ) (hj : j ≤ 5) :
    GramCurve 6866 (fun t => (L.input t).lowCoef j Y) := by
  have hc : GramCurve 6866 (fun t => gramSum fun Z => ∑ p ∈ Finset.antidiagonal j,
      gramCov I.n (L.ops t).cov ((L.input t).term p.1 Y) ((L.input t).term p.2 Z)) := by
    apply gramCurve_gramSum
    · intro Z
      apply gramCurve_sum
      intro p hp
      have he := Finset.mem_antidiagonal.mp hp
      exact L.termCov_curve hC hs Y Z p.1 p.2 (by omega) (by omega)
    · intro t m
      simp only [map_sum]
      apply Summable.of_nonneg_of_le (f := fun Z => ∑ p ∈ Finset.antidiagonal j,
        |MvPowerSeries.coeff m
          (gramCov I.n (L.ops t).cov ((L.input t).term p.1 Y) ((L.input t).term p.2 Z))|)
        (fun _ => abs_nonneg _) (fun _ => Finset.abs_sum_le_sum_abs _ _)
      apply summable_sum
      intro p hp
      have he := Finset.mem_antidiagonal.mp hp
      exact ((hs t Y).2 p.1 (by omega) p.2 (by omega)).2 m
  exact gramCurve_sub
    (gramCurve_mono (gramCurve_neg (L.termMean_curve hC hs Y j hj)) (by decide))
    (gramCurve_smul (curve_const (1 / 2) 0) hc)

end ReplacementLine

end SigmaModel.FormalBoundsEstimates
