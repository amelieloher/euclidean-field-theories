module

public import Phi44Eps.Statements.Foundations.FndA.GeneralSpin
import Phi44Eps.Proofs.Foundations.FKG.FourFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The inequality FKG for a log-supermodular weight

The target is `productFKG` (`paper/phi44eps.tex`, line 917). For nonnegative functions it is the four functions theorem. A constant is added to bounded functions, and
functions with the four integrals are truncated at `±n`, with dominated convergence as `n → ∞`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

variable {X : Type} [Fintype X] (ρ : X → Measure ℝ) [∀ x, SigmaFinite (ρ x)] {w F G : (X → ℝ) → ℝ}

private theorem fkg_nonneg (hw : Measurable w) (hw₀ : ∀ φ, 0 ≤ w φ) (hws : ∀ φ ψ, w φ * w ψ ≤ w (φ ⊓ ψ) * w (φ ⊔ ψ))
    (hF : Measurable F) (hG : Measurable G) (hFm : Monotone F) (hGm : Monotone G) (hF₀ : ∀ φ, 0 ≤ F φ) (hG₀ : ∀ φ, 0 ≤ G φ)
    (iw : Integrable w (Measure.pi ρ)) (iF : Integrable (fun φ => F φ * w φ) (Measure.pi ρ))
    (iG : Integrable (fun φ => G φ * w φ) (Measure.pi ρ)) (iFG : Integrable (fun φ => F φ * G φ * w φ) (Measure.pi ρ)) :
    (∫ φ, F φ * w φ ∂Measure.pi ρ) * ∫ φ, G φ * w φ ∂Measure.pi ρ ≤
      (∫ φ, w φ ∂Measure.pi ρ) * ∫ φ, F φ * G φ * w φ ∂Measure.pi ρ := by
  have pF (φ) : 0 ≤ F φ * w φ := mul_nonneg (hF₀ φ) (hw₀ φ)
  have pG (φ) : 0 ≤ G φ * w φ := mul_nonneg (hG₀ φ) (hw₀ φ)
  have pFG (φ) : 0 ≤ F φ * G φ * w φ := mul_nonneg (mul_nonneg (hF₀ φ) (hG₀ φ)) (hw₀ φ)
  have key := productFourFunctions X ρ (fun φ => ENNReal.ofReal (F φ * w φ)) (fun φ => ENNReal.ofReal (G φ * w φ))
    (fun φ => ENNReal.ofReal (w φ)) (fun φ => ENNReal.ofReal (F φ * G φ * w φ))
    (hF.mul hw).ennreal_ofReal (hG.mul hw).ennreal_ofReal hw.ennreal_ofReal ((hF.mul hG).mul hw).ennreal_ofReal (by
      intro φ ψ
      rw [← ENNReal.ofReal_mul (pF φ), ← ENNReal.ofReal_mul (hw₀ _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        F φ * w φ * (G ψ * w ψ) = (F φ * G ψ) * (w φ * w ψ) := by ring
        _ ≤ (F (φ ⊔ ψ) * G (φ ⊔ ψ)) * (w (φ ⊓ ψ) * w (φ ⊔ ψ)) :=
          mul_le_mul (mul_le_mul (hFm le_sup_left) (hGm le_sup_right) (hG₀ ψ) (hF₀ _)) (hws φ ψ)
            (mul_nonneg (hw₀ φ) (hw₀ ψ)) (mul_nonneg (hF₀ _) (hG₀ _))
        _ = w (φ ⊓ ψ) * (F (φ ⊔ ψ) * G (φ ⊔ ψ) * w (φ ⊔ ψ)) := by ring)
  rw [← ofReal_integral_eq_lintegral_ofReal iF (ae_of_all _ pF), ← ofReal_integral_eq_lintegral_ofReal iG (ae_of_all _ pG),
    ← ofReal_integral_eq_lintegral_ofReal iw (ae_of_all _ hw₀), ← ofReal_integral_eq_lintegral_ofReal iFG (ae_of_all _ pFG),
    ← ENNReal.ofReal_mul (integral_nonneg pF), ← ENNReal.ofReal_mul (integral_nonneg hw₀)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg hw₀) (integral_nonneg pFG))).mp key

private theorem fkg_bounded (hw : Measurable w) (hw₀ : ∀ φ, 0 ≤ w φ) (hws : ∀ φ ψ, w φ * w ψ ≤ w (φ ⊓ ψ) * w (φ ⊔ ψ))
    (hF : Measurable F) (hG : Measurable G) (hFm : Monotone F) (hGm : Monotone G) (K : ℝ) (hF₀ : ∀ φ, -K ≤ F φ) (hG₀ : ∀ φ, -K ≤ G φ)
    (iw : Integrable w (Measure.pi ρ)) (iF : Integrable (fun φ => F φ * w φ) (Measure.pi ρ))
    (iG : Integrable (fun φ => G φ * w φ) (Measure.pi ρ)) (iFG : Integrable (fun φ => F φ * G φ * w φ) (Measure.pi ρ)) :
    (∫ φ, F φ * w φ ∂Measure.pi ρ) * ∫ φ, G φ * w φ ∂Measure.pi ρ ≤
      (∫ φ, w φ ∂Measure.pi ρ) * ∫ φ, F φ * G φ * w φ ∂Measure.pi ρ := by
  have eF : (fun φ => (F φ + K) * w φ) = fun φ => F φ * w φ + K * w φ := by funext φ; ring
  have eG : (fun φ => (G φ + K) * w φ) = fun φ => G φ * w φ + K * w φ := by funext φ; ring
  have eFG : (fun φ => (F φ + K) * (G φ + K) * w φ) =
      fun φ => F φ * G φ * w φ + (K * (F φ * w φ) + (K * (G φ * w φ) + K * (K * w φ))) := by funext φ; ring
  have i1 := iw.const_mul K
  have i2 : Integrable (fun φ => K * (G φ * w φ) + K * (K * w φ)) (Measure.pi ρ) := (iG.const_mul K).add (i1.const_mul K)
  have i3 : Integrable (fun φ => K * (F φ * w φ) + (K * (G φ * w φ) + K * (K * w φ))) (Measure.pi ρ) := (iF.const_mul K).add i2
  have key := fkg_nonneg ρ hw hw₀ hws (hF.add_const K) (hG.add_const K) (hFm.add_const K) (hGm.add_const K)
    (fun φ => by linarith only [hF₀ φ]) (fun φ => by linarith only [hG₀ φ]) iw
    (by rw [eF]; exact iF.add i1) (by rw [eG]; exact iG.add i1) (by rw [eFG]; exact iFG.add i3)
  rw [eF, eG, eFG, integral_add iF i1, integral_add iG i1, integral_add iFG i3, integral_add (iF.const_mul K) i2,
    integral_add (iG.const_mul K) (i1.const_mul K)] at key
  simp only [integral_const_mul] at key
  linarith only [key]

private def fkgTrunc (n : ℕ) (t : ℝ) : ℝ := max (-(n : ℝ)) (min t n)

private theorem fkgTrunc_mono (n : ℕ) : Monotone (fkgTrunc n) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

private theorem fkgTrunc_measurable (n : ℕ) : Measurable (fkgTrunc n) :=
  measurable_const.max (measurable_id.min measurable_const)

private theorem abs_fkgTrunc_le (n : ℕ) (t : ℝ) : |fkgTrunc n t| ≤ |t| := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  refine abs_le.mpr ⟨le_max_of_le_right (le_min (neg_abs_le t) ?_), max_le ?_ ((min_le_left _ _).trans (le_abs_self t))⟩
  · linarith only [abs_nonneg t, hn]
  · linarith only [abs_nonneg t, hn]

private theorem fkgTrunc_eventually (t : ℝ) : ∀ᶠ n : ℕ in atTop, fkgTrunc n t = t := by
  obtain ⟨N, hN⟩ := exists_nat_ge |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := abs_le.mp (hN.trans (Nat.cast_le.mpr hn))
  rw [fkgTrunc, min_eq_left h.2, max_eq_right h.1]

/-- **The inequality FKG** for a log-supermodular weight on `ℝ^X`. -/
theorem productFKG : ProductFKG.Stmt := by
  intro X _ ρ _ w F G hw hw₀ hws hF hG hFm hGm iw iF iG iFG
  have mF (n : ℕ) : Measurable fun φ => fkgTrunc n (F φ) := (fkgTrunc_measurable n).comp hF
  have mG (n : ℕ) : Measurable fun φ => fkgTrunc n (G φ) := (fkgTrunc_measurable n).comp hG
  have bF (n : ℕ) (φ) : ‖fkgTrunc n (F φ) * w φ‖ ≤ ‖F φ * w φ‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (abs_fkgTrunc_le n _) (norm_nonneg _)
  have bG (n : ℕ) (φ) : ‖fkgTrunc n (G φ) * w φ‖ ≤ ‖G φ * w φ‖ := by
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (abs_fkgTrunc_le n _) (norm_nonneg _)
  have bFG (n : ℕ) (φ) : ‖fkgTrunc n (F φ) * fkgTrunc n (G φ) * w φ‖ ≤ ‖F φ * G φ * w φ‖ := by
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_fkgTrunc_le n _) (abs_fkgTrunc_le n _) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)
  have sF (n : ℕ) : AEStronglyMeasurable (fun φ => fkgTrunc n (F φ) * w φ) (Measure.pi ρ) := ((mF n).mul hw).aestronglyMeasurable
  have sG (n : ℕ) : AEStronglyMeasurable (fun φ => fkgTrunc n (G φ) * w φ) (Measure.pi ρ) := ((mG n).mul hw).aestronglyMeasurable
  have sFG (n : ℕ) : AEStronglyMeasurable (fun φ => fkgTrunc n (F φ) * fkgTrunc n (G φ) * w φ) (Measure.pi ρ) :=
    (((mF n).mul (mG n)).mul hw).aestronglyMeasurable
  have tF : Tendsto (fun n : ℕ => ∫ φ, fkgTrunc n (F φ) * w φ ∂Measure.pi ρ) atTop (𝓝 (∫ φ, F φ * w φ ∂Measure.pi ρ)) :=
    tendsto_integral_of_dominated_convergence _ sF iF.norm (fun n => ae_of_all _ (bF n))
    (ae_of_all _ fun φ => tendsto_const_nhds.congr' ((fkgTrunc_eventually (F φ)).mono fun n h => by simp only [h]))
  have tG : Tendsto (fun n : ℕ => ∫ φ, fkgTrunc n (G φ) * w φ ∂Measure.pi ρ) atTop (𝓝 (∫ φ, G φ * w φ ∂Measure.pi ρ)) :=
    tendsto_integral_of_dominated_convergence _ sG iG.norm (fun n => ae_of_all _ (bG n))
    (ae_of_all _ fun φ => tendsto_const_nhds.congr' ((fkgTrunc_eventually (G φ)).mono fun n h => by simp only [h]))
  have tFG : Tendsto (fun n : ℕ => ∫ φ, fkgTrunc n (F φ) * fkgTrunc n (G φ) * w φ ∂Measure.pi ρ) atTop (𝓝 (∫ φ, F φ * G φ * w φ ∂Measure.pi ρ)) :=
    tendsto_integral_of_dominated_convergence _ sFG iFG.norm (fun n => ae_of_all _ (bFG n))
    (ae_of_all _ fun φ => tendsto_const_nhds.congr'
      (((fkgTrunc_eventually (F φ)).and (fkgTrunc_eventually (G φ))).mono fun n h => by simp only [h.1, h.2]))
  refine le_of_tendsto_of_tendsto (tF.mul tG) (tFG.const_mul _) (Eventually.of_forall fun n => ?_)
  exact fkg_bounded ρ hw hw₀ hws (mF n) (mG n) ((fkgTrunc_mono n).comp hFm) ((fkgTrunc_mono n).comp hGm) n
    (fun φ => le_max_left _ _) (fun φ => le_max_left _ _) iw (iF.mono (sF n) (ae_of_all _ (bF n)))
    (iG.mono (sG n) (ae_of_all _ (bG n))) (iFG.mono (sFG n) (ae_of_all _ (bFG n)))

end Phi44Eps.Proofs
