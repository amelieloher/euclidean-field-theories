module

public import Phi44Eps.Proofs.S1112.Point.RieszDisc
public import Phi44Eps.Proofs.S1112.Point.Lattice
import Phi44Eps.Proofs.S1112.Point.Average
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The six integrals

Paper `paper/phi44eps.tex`, lines 4197–4203: "So the same argument, with integrals in place of sums, gives" the value `𝒢(x̂)` of the form of `𝒢` at `q` and `q' = q(· - x̂)`, up to `averageBound C n M δ` if `2⁻ⁿ ≤ δ`
(`rieszForm_sub_le`).
-/

public section

open MeasureTheory

namespace Phi44Eps.Proofs.PointRate

private theorem norm_near {e : Space} (he : ‖e‖ = 1) {k l : Fin 3 → ℝ} (hk : ∀ i, |k i| ≤ 1 / 200) (hl : ∀ i, |l i| ≤ 1 / 200) : 9 / 10 ≤ ‖e - blend k + blend l‖ := by
  have h1 : ‖blend l - blend k‖ ≤ 1 / 10 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    have h2 (a : Fin 3) : ‖(blend l - blend k) a‖ ^ 2 ≤ (6 / 200) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [PiLp.sub_apply]
      refine (norm_sub_le _ _).trans ((add_le_add (abs_blend_le hl a) (abs_blend_le hk a)).trans (by norm_num))
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    linarith [h2 0, h2 1, h2 2]
  have h3 : ‖e‖ ≤ ‖e - blend k + blend l‖ + ‖blend l - blend k‖ := by
    have := norm_sub_le (e - blend k + blend l) (blend l - blend k)
    rwa [show e - blend k + blend l - (blend l - blend k) = e by abel] at this
  linarith

theorem measurable_rieszKernel (ε : ℝ) : Measurable (rieszKernel ε) := by
  unfold rieszKernel
  fun_prop

theorem continuum_average_sub_le {ε M C δ : ℝ} {n : ℕ} (hw : IsWeight C n)
    (hdisc : ∀ u : Space, 9 / 10 ≤ ‖u‖ → ∀ i, ∃ F : ℂ → ℂ, IsDisc M F ∧ ∀ t : ℝ, |t| < 1 / 20 → (F t).re = rieszKernel ε (u + t • siteToSpace (dir i)))
    {e : Space} (he : ‖e‖ = 1) (hn : (1 / 2) ^ n ≤ δ) :
    |(∫ k : Fin 3 → ℝ, (∏ i, weight n (k i)) * ∫ l : Fin 3 → ℝ, (∏ i, weight n (l i)) * rieszKernel ε (e - blend k + blend l)) - rieszKernel ε e| ≤ averageBound C n M δ := by
  have hC := hw.one_le
  have hnn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hδ : 0 ≤ δ := le_trans (by positivity) hn
  let K : Set ℝ := {t | |t| < 1 / 200}
  have hK : ∀ t ∉ K, weight n t = 0 := fun t ht => hw.zero t (not_lt.1 ht)
  have h0K : (0 : ℝ) ∈ K := by simp [K]
  have hup {k : Fin 3 → ℝ} (hk : ∀ i, k i ∈ K) (i : Fin 3) : ∀ a, Function.update k i 0 a ∈ K := by
    intro a
    by_cases h : a = i
    · subst h; simpa using h0K
    · simpa [h] using hk a
  let H : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun k l => rieszKernel ε (e - blend k + blend l)
  have hH : Measurable (Function.uncurry H) := (measurable_rieszKernel ε).comp
    ((measurable_const.sub (continuous_blend.measurable.comp measurable_fst)).add (continuous_blend.measurable.comp measurable_snd))
  have hgood {k l : Fin 3 → ℝ} (hk : ∀ i, k i ∈ K) (hl : ∀ i, l i ∈ K) : 9 / 10 ≤ ‖e - blend k + blend l‖ := norm_near he (fun i => le_of_lt (hk i)) fun i => le_of_lt (hl i)
  have hM0 : 0 ≤ M := by
    obtain ⟨F, hF, -⟩ := hdisc _ (hgood (k := fun _ => 0) (l := fun _ => 0) (fun _ => h0K) fun _ => h0K) 0
    exact hF.nonneg
  have hA : ∫ t, |weight n t| ≤ 4 * (C * (1 + n)) := by
    have : 0 ≤ C * (1 + n) := by positivity
    linarith [hw.integral_abs_le]
  -- one variable
  have hone {F : ℂ → ℂ} (hF : IsDisc M F) {f : ℝ → ℝ} (hf : ∀ t : ℝ, |t| < 1 / 20 → (F t).re = f t) : |(∫ t, weight n t * f t) - f 0| ≤ 165 * (C * (1 + n) ^ 2 * M) * δ := by
    have e1 : ∫ t, weight n t * f t = ∫ t : ℝ, weight n t * (F t).re := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      by_cases ht : t ∈ K
      · have h2 : |t| < 1 / 200 := ht
        simp only [hf t (h2.trans (by norm_num))]
      · simp only [hK t ht, zero_mul]
    have e2 : f 0 = (F 0).re := by
      rw [← hf 0 (by simp)]
      simp
    rw [e1, e2]
    refine (hF.integral_weight_sub_le hw).trans ?_
    have h4 : C * (1 + n) * M * (1 / 2) ^ n ≤ C * (1 + n) ^ 2 * M * δ := by gcongr; nlinarith
    have h5 : 0 ≤ C * (1 + n) ^ 2 * M * δ := by positivity
    linarith
  have h := abs_double_average_sub_le (μ := (volume : Measure ℝ)) (H := H) hw.integrable hK (A := 4 * (C * (1 + n))) (by nlinarith) hA h0K (M := M) (η := 165 * (C * (1 + n) ^ 2 * M) * δ)
    (by positivity) hH (fun k l hk hl => ?_) (fun k l hk hl i => ?_) fun k hk i => ?_
  · have e : H (fun _ => 0) (fun _ => 0) = rieszKernel ε e := by simp only [H, blend_zero, sub_zero, add_zero]
    rw [e] at h
    exact h
  · obtain ⟨F, hF, hF'⟩ := hdisc _ (hgood hk hl) 0
    have h2 := hF' 0 (by simp)
    rw [zero_smul, add_zero] at h2
    simp only [H]
    rw [← h2]
    exact hF.abs_re_le (by simp)
  · obtain ⟨F, hF, hF'⟩ := hdisc _ (hgood hk (hup hl i)) i
    exact hone hF (f := fun t => H k (Function.update l i t)) fun t ht => by
      rw [hF' t ht]
      simp only [H]
      rw [blend_update l i t, add_assoc]
  · obtain ⟨F, hF, hF'⟩ := hdisc _ (hgood (hup hk i) (l := fun _ => 0) fun _ => h0K) i
    exact hone hF.comp_neg (f := fun t => H (Function.update k i t) fun _ => 0) fun t ht => by
      have h3 := hF' (-t) (by rwa [abs_neg])
      rw [Complex.ofReal_neg] at h3
      simp only [h3, H]
      rw [blend_update k i t]
      congr 1
      rw [neg_smul]
      abel

/-- The form of `𝒢` in the coordinates of the basis (line 4197). -/
theorem rieszForm_test {ε : ℝ} {n : ℕ} {e : Space} (hi : Integrable (fun z : Space × Space => test n z.1 * rieszKernel ε (z.1 - z.2) * test n (z.2 - e))) :
    rieszForm ε (test n) (fun y => test n (y - e)) =
      ∫ k : Fin 3 → ℝ, (∏ i, weight n (k i)) * ∫ l : Fin 3 → ℝ, (∏ i, weight n (l i)) * rieszKernel ε (e - blend k + blend l) := by
  have h1 : rieszForm ε (test n) (fun y => test n (y - e)) = ∫ y, ∫ z, test n y * rieszKernel ε (y - z) * test n (z - e) := integral_prod _ hi
  have h2 (y : Space) : ∫ z, test n y * rieszKernel ε (y - z) * test n (z - e) = test n y * ∫ l : Fin 3 → ℝ, (∏ i, weight n (l i)) * rieszKernel ε (e - y + blend l) := by
    rw [← integral_add_right_eq_self _ e, integral_blend, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun l => ?_)
    have h3 : rieszKernel ε (y - (blend l + e)) = rieszKernel ε (e - y + blend l) := by
      rw [rieszKernel, rieszKernel, ← norm_neg, show -(y - (blend l + e)) = e - y + blend l by abel]
    simp only [add_sub_cancel_right, h3, test_blend]
    ring
  rw [h1, integral_congr_ae (ae_of_all _ h2), integral_blend]
  simp only [test_blend]

end Phi44Eps.Proofs.PointRate
