module

public import SigmaModel.Proofs.Spin.Prediction.LinearMoments
public import SigmaModel.Proofs.Spin.Grouped.Projection

/-!
# Projected derivative of the selected harmonic (L3570–L3575)

On the selector plateau the derivative is perpendicular to the selected harmonic.
The derivative bound against a fixed harmonic is proportional to the chord.
-/

public section

namespace SigmaModel.SpinErrorFieldsBounds

open Bg SpinLinearBounds SpinPredictionBounds
open scoped RealInnerProductSpace ENNReal

private theorem selected_eq_harmonic {n l : ℕ} (e : Sph n) :
    selectedHarmonic l (e : Amb n) = harmonic l e := by
  norm_num [selectedHarmonic, selector]

private theorem selected_unit {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l)
    (v : Amb n) (hv : 3 / 4 ≤ ‖v‖) :
    ‖selectedHarmonic l v‖ = 1 := by
  unfold selectedHarmonic
  rw [SelectorFlatDeriv.proof.2.2.2.1 _ hv, one_smul]
  exact harmonic_unit_nonzero hn hl v (norm_ne_zero_iff.mp (by linarith))

private theorem selected_orthogonal {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l)
    (v u : Amb n) (hv : 3 / 4 < ‖v‖) :
    inner ℝ (selectedHarmonic l v) (fderiv ℝ (selectedHarmonic l) v u) = 0 := by
  have hunit : ∀ᶠ z in nhds v, ‖selectedHarmonic l z‖ = 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with z hz
    exact selected_unit hn hl z (le_of_lt hz)
  have he : (fun _ : Amb n => (1 : ℝ)) =ᶠ[nhds v]
      fun z => ‖selectedHarmonic l z‖ ^ 2 :=
    hunit.mono fun z h => by simp [h]
  have hz := (((selected_smooth (n := n) l (by omega)).differentiable
    one_ne_zero v).hasFDerivAt.norm_sq.congr_of_eventuallyEq he).unique
      (hasFDerivAt_const (1 : ℝ) v)
  have h := congrArg (fun L : Amb n →L[ℝ] ℝ => L u) hz
  simp only [two_nsmul, add_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, zero_apply] at h
  linarith

/-- Projected differential of the selected harmonic at a bounded vector. -/
theorem selected_projected_derivative {n l : ℕ} (hn : 3 ≤ n) (hl : 1 ≤ l)
    (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e : Sph n) (v u : Amb n), ‖v‖ ≤ R →
      |inner ℝ (fderiv ℝ (selectedHarmonic l) v u) (harmonic l e)| ≤
        C * ‖v - e‖ * ‖u‖ := by
  obtain ⟨K,hK,hD⟩ := selected_deriv_bound (n := n) l (by omega) R
  refine ⟨K ^ 2 + 4 * K, by positivity, ?_⟩
  intro e v u hv
  let H := selectedHarmonic (n := n) l
  have hnorm : ‖(e : Amb n)‖ = 1 := by simp
  have hE : ‖harmonic l (e : Amb n)‖ = 1 := (HarmonicNorm.proof n l (by omega) hl e).2
  have hder : ‖fderiv ℝ H v u‖ ≤ K * ‖u‖ :=
    ((fderiv ℝ H v).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hD v hv) (norm_nonneg _))
  by_cases hnear : 3 / 4 < ‖v‖
  · have hch := (convex_closedBall (0 : Amb n) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (selected_smooth (n := n) l (by omega)).differentiable one_ne_zero z)
      (fun z hz => hD z (by simpa [Metric.mem_closedBall] using hz))
      (x := (e : Amb n)) (y := v)
      (by simpa [Metric.mem_closedBall, hnorm] using hR)
      (by simpa [Metric.mem_closedBall] using hv)
    rw [selected_eq_harmonic] at hch
    have hort := selected_orthogonal hn hl v u hnear
    change inner ℝ (H v) (fderiv ℝ H v u) = 0 at hort
    have he : inner ℝ (fderiv ℝ H v u) (harmonic l e) =
        inner ℝ (fderiv ℝ H v u) (harmonic l e - H v) := by
      rw [inner_sub_right]
      have ho : inner ℝ (fderiv ℝ H v u) (H v) = 0 := by
        simpa only [real_inner_comm] using hort
      rw [ho, sub_zero]
    change |inner ℝ (fderiv ℝ H v u) (harmonic l e)| ≤ _
    rw [he]
    calc
      _ ≤ ‖fderiv ℝ H v u‖ * ‖harmonic l e - H v‖ := abs_real_inner_le_norm _ _
      _ ≤ (K * ‖u‖) * (K * ‖v - e‖) := by
        rw [norm_sub_rev (harmonic l (e : Amb n)) (H v)]
        exact mul_le_mul hder hch (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [show K * ‖u‖ * (K * ‖v - e‖) = K^2 * ‖v - e‖ * ‖u‖ by ring]
        gcongr
        linarith
  · have hd : 1 / 4 ≤ ‖v - (e : Amb n)‖ := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (e : Amb n) v 0
      rw [sub_zero, sub_zero, hnorm, norm_sub_rev (e : Amb n)] at hh
      linarith
    calc
      _ ≤ ‖fderiv ℝ H v u‖ * ‖harmonic l e‖ := abs_real_inner_le_norm _ _
      _ ≤ K * ‖u‖ := by rwa [hE, mul_one]
      _ ≤ _ := by
        have h : K ≤ (K^2 + 4*K) * ‖v - (e : Amb n)‖ := by
          calc
            _ = 4*K*(1/4) := by ring
            _ ≤ (K^2 + 4*K) * ‖v - (e : Amb n)‖ := by gcongr; linarith [sq_nonneg K]
        exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- The projected site derivative of a test with a selected linear companion. -/
theorem projected_site_bound {G : Type} [Fintype G] [DecidableEq G] {n l : ℕ}
    {R C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (e : Sph n) (v u : Amb n), ‖v‖ ≤ R →
      |inner ℝ (fderiv ℝ (selectedHarmonic l) v u) (harmonic l e)| ≤
        C * ‖v - e‖ * ‖u‖)
    (hn : 3 ≤ n) (hl : 1 ≤ l) (a : G → ℝ)
    (ha : ∑ y, |a y| ≤ R) (hmass : ∑ y, a y = 1)
    (F : (G → Amb n) → Tensor n l) (hF : SpinCOne F)
    (q : Config G n) (e : Sph n) (y : G) (δ : ℝ) (hδ : 0 ≤ δ)
    (hrem : spinSiteDeriv (F - spinLinear l a) q y ≤ ENNReal.ofReal δ) :
    spinSiteDeriv (fun v => inner ℝ (F v) (harmonic l e)) q y ≤
      ENNReal.ofReal (δ + C * |a y| * ∑ x, |a x| * ‖(q x : Amb n) - e‖) := by
  let L : (G → Amb n) →L[ℝ] Amb n := ∑ x, a x • ContinuousLinearMap.proj x
  let G₀ := spinLinear (n := n) l a
  let Q := ambientConfig q
  let H := selectedHarmonic (n := n) l
  have hL (v : G → Amb n) : L v = ∑ x, a x • v x := by
    simp [L, sum_apply]
  have hG : G₀ = H ∘ L := by
    funext v
    simp [G₀, H, spinLinear, selectedHarmonic, hL]
  have hdG : DifferentiableAt ℝ G₀ Q :=
    hG ▸ ((selected_smooth (n := n) l (by omega)).differentiable one_ne_zero _).comp
      _ L.differentiableAt
  have hdF := SpinGrouped.cOne_diff hF q
  have hmean : ‖L Q‖ ≤ R := by
    rw [hL]
    exact (norm_sum_le _ _).trans
      (by simpa [Q, ambientConfig, norm_smul, Real.norm_eq_abs] using ha)
  have hch : ‖L Q - (e : Amb n)‖ ≤ ∑ x, |a x| * ‖(q x : Amb n) - e‖ := by
    have he : L Q - (e : Amb n) = ∑ x, a x • ((q x : Amb n) - e) := by
      rw [hL]
      simp [Q, ambientConfig, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hmass]
    rw [he]
    exact (norm_sum_le _ _).trans (by simp [norm_smul, Real.norm_eq_abs])
  have hE : ‖harmonic l (e : Amb n)‖ = 1 := (HarmonicNorm.proof n l (by omega) hl e).2
  unfold spinSiteDeriv
  refine iSup_le fun v => iSup_le fun hv => iSup_le fun ht => ENNReal.ofReal_le_ofReal ?_
  have hproj := SpinGrouped.project_derivative_apply F hF q 0 (harmonic l e) (Pi.single y v)
  simp only [sub_zero] at hproj
  rw [hproj]
  have hf : fderiv ℝ F Q (Pi.single y v) =
      fderiv ℝ (F - G₀) Q (Pi.single y v) + fderiv ℝ G₀ Q (Pi.single y v) := by
    rw [fderiv_sub hdF hdG, sub_apply]
    abel
  have hv' : L (Pi.single y v) = a y • v := by
    rw [hL, Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [Pi.single_eq_of_ne hx]
    · simp
  have hd : fderiv ℝ G₀ Q (Pi.single y v) = fderiv ℝ H (L Q) (a y • v) := by
    rw [hG, fderiv_comp Q ((selected_smooth (n := n) l (by omega)).differentiable
      one_ne_zero _) L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply, hv']
  have hr : ‖fderiv ℝ (F - G₀) Q (Pi.single y v)‖ ≤ δ := by
    exact (SpinGrouped.site_value_le (F - G₀) q y v hv ht).trans
      (by simpa [ENNReal.toReal_ofReal hδ] using (ENNReal.toReal_mono
        ENNReal.ofReal_ne_top hrem))
  rw [show ambientConfig q = Q from rfl, hf, inner_add_left, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans (by rwa [hE, mul_one])
  · rw [hd]
    refine (h e (L Q) (a y • v) hmean).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ C * (∑ x, |a x| * ‖(q x : Amb n) - e‖) * (|a y| * 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hch hC)
          (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) (by positivity) (by positivity)
      _ = _ := by ring

end SigmaModel.SpinErrorFieldsBounds

