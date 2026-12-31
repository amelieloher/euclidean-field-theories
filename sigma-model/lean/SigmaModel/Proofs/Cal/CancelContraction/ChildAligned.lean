module

public import SigmaModel.Proofs.Cal.CancelContraction.ChildDerivative
public import SigmaModel.Proofs.Cal.CancelContraction.PredictionBonds
public import SigmaModel.Proofs.Cal.CancelAnalytic.Patch

/-!
# Alignment coefficient for a single averaged child, P2:L4939–4942
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Stiff Cal Bg Grad MeasureTheory

variable {d L R mesh : ℕ} {H β D₀ : ℝ}
local notation "sch" => Schedule.mk (d+1) L H β D₀ R mesh
variable {l m : ℕ}

/-- At an aligned coarse input the child cutoff expectation differs from its
alignment tensor by the summed first moment of the spin deviations. -/
theorem child_aligned (hs : Schedule.Valid sch) (i : Fin (Schedule.J sch)) :
    let s := sch
    let g := s.grid hs true i
    ∀ {S : SmoothTests s l} {χ : PassProfile 1 2} {x : g.X} {W : ConditionalData g d}
    {T η A K b a C CH c₀ : ℝ}
    (_hready : ReadyLaw W T η A K) (_hC : 1 ≤ C) (_ha : 0 ≤ a) (_hCH : 0 ≤ CH)
    (_hH : ∀ e q : Sph (d+1), ‖harmonic l (e : Amb (d+1)) - harmonic l q‖ ≤
      CH * ‖(e : Amb (d+1)) - q‖)
    (_hc : |S.coeff i.castSucc x| ≤ c₀)
    (_hf : FineTest hs S χ i.castSucc x m (b^(-(1/4 : ℝ))) a C)
    (_hb : 1 ≤ b) (_hbW : b/T ≤ W.b) (_hsmall : 100*m*b^(-(1/4 : ℝ)) ≤ 1)
    (_hτ : 0 < W.tests.τ) (e : Sph (d+1)),
    ‖(∫ q, S.cutoff hs χ i.castSucc x m (b^(-(1/4 : ℝ))) q
      ∂compactResidual W (fun _ => e)) - S.coeff i.castSucc x • harmonic l (e : Amb (d+1))‖ ≤
      (2*C*a+c₀*CH) * ((ball x m).card*(K*b^(-(1/2 : ℝ)))) := by
  intro s g S χ x W T η A K b a C CH c₀ hready hC ha hCH hH hc hf hb hbW hsmall hτ e
  let ε := b^(-(1/4 : ℝ))
  let U : Config g.Y (d+1) := fun _ => e
  let F := S.cutoff hs χ i.castSucc x m ε
  let E₀ := S.coeff i.castSucc x • harmonic l (e : Amb (d+1))
  have hε : 0 ≤ ε := Real.rpow_nonneg (zero_le_one.trans hb) _
  have hshort : ∀ e', chord U e' ≤ 3*ε := by
    intro e'
    simpa [chord, U] using (show 0 ≤ 3*ε by positivity)
  have hU : U ∈ chart W.tests.τ := fun e' => by simpa [chord, U] using hτ
  obtain ⟨E, u, ν, B', c', α', hν, _, hmoment⟩ :=
    hready.lift b hb hbW U hU hshort 0 (by simp [Tangent]) 0 le_rfl (by simp)
  have : IsProbabilityMeasure ν := hν.1
  have := s.levelNeZero hs true i.castSucc
  let read (z : EuclidCoords g.X d × Grad.SpinVelocity g d) := z.2.1
  have hread : Measurable read := measurable_fst.comp measurable_snd
  have hF : Continuous F := normalized_continuous_restriction hf.cutoff_smooth
  obtain ⟨J, hJ⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hint : Integrable (fun z => F (read z)) ν :=
    Integrable.of_bound (hF.measurable.comp hread).aestronglyMeasurable J
      (ae_of_all _ fun z => hJ (read z) (Set.mem_univ _))
  have hmap : ν.map read = compactResidual W U := hν.2.2.1
  have heq : (∫ q, F q ∂compactResidual W U) - E₀ = ∫ z, F (read z) - E₀ ∂ν := by
    rw [← hmap, integral_map hread.aemeasurable hF.aestronglyMeasurable,
      integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
  change ‖(∫ q, F q ∂compactResidual W U) - E₀‖ ≤ _
  rw [heq]
  have hc₀ : 0 ≤ c₀ := (abs_nonneg _).trans hc
  have hmem : x ∈ ball x m := Replace.centre_mem_ball x m
  have hG (q : Config g.X (d+1)) :
      ‖clippedRemainder hs S χ i.castSucc x m ε q‖ ≤
        2*(C*a) * ∑ z ∈ ball x m, ‖(q z : Amb (d+1)) - e‖ := by
    refine value_at_alignment_le (ball x m) _ (by positivity) e q (hf.aligned e)
      hf.locality (fun v => (hf.size v).trans ?_)
      (fun v => (hf.smooth v).differentiableAt one_ne_zero) hf.derivative
    exact mul_le_mul_of_nonneg_right (by linarith) ha
  have htest (z : EuclidCoords g.X d × Grad.SpinVelocity g d) :
      ‖F (read z) - E₀‖ ≤ (2*C*a+c₀*CH)*∑ y ∈ ball x m, ‖(read z y : Amb (d+1)) - e‖ := by
    have h := hH (read z x) e
    have h₁ : ‖(read z x : Amb (d+1)) - e‖ ≤ ∑ y ∈ ball x m, ‖(read z y : Amb (d+1)) - e‖ :=
      Finset.single_le_sum (f := fun y => ‖(read z y : Amb (d+1)) - e‖)
        (fun _ _ => norm_nonneg _) hmem
    rw [show F (read z) - E₀ =
      S.coeff i.castSucc x • (harmonic l (read z x : Amb (d+1)) - harmonic l (e : Amb (d+1))) +
        clippedRemainder hs S χ i.castSucc x m ε (read z) by
          calc
            _ = (S.coeff i.castSucc x • harmonic l (read z x : Amb (d+1)) +
                  clippedRemainder hs S χ i.castSucc x m ε (read z)) - E₀ :=
              congrArg (fun t : Tensor s.n l => t - E₀)
                (cutoff_eq_clipped_add (hs := hs) S χ i.castSucc x m ε (read z))
            _ = _ := by dsimp only [E₀]; rw [smul_sub]; abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hm := mul_le_mul hc (h.trans (mul_le_mul_of_nonneg_left h₁ hCH))
      (norm_nonneg _) hc₀
    nlinarith only [hm, hG (read z)]
  have hi : Integrable (fun z => F (read z) - E₀) ν := hint.sub (integrable_const E₀)
  have hP (y : g.X) := prediction_aligned W hready.row e y
  have hh (y : g.X) : (∫ z, ‖(read z y : Amb (d+1)) - e‖ ∂ν) ≤ K*b^(-(1/2 : ℝ)) := by
    have hh := (hmoment y).1
    change (∫ z, ‖(read z y : Amb (d+1)) - W.pred U y‖ ∂ν) ≤ _ at hh
    have hy : W.pred U y = (e : Amb (d+1)) := hP y
    rw [hy] at hh
    exact hh
  simpa only [zero_add, zero_mul, add_zero] using
    norm_integral_le_local_errors hi (ball x m) (fun y z => ‖(read z y : Amb (d+1)) - e‖)
      (fun _ _ => 0) (fun y _ => spin_error_integrable read hread (fun _ => e) y)
      (fun _ _ => integrable_zero _ _ _) (D := 0) (C₂ := 0) (V := 0) (by positivity) le_rfl
      (fun y _ => hh y) (by simp) (ae_of_all _ fun z => by simpa using htest z)

end SigmaModel.CalCancelContraction




