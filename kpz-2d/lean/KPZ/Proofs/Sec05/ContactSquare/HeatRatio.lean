module

public import KPZ.Statements.Sec05.Free
import KPZ.Proofs.Sec05.Free
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Variation of the free heat factor

The mean-value bounds used in Step 2 of the proof of Proposition 5.13 come from Lemma 5.12
and the fact that torus distance to the lattice is Lipschitz.
-/

open Filter Metric Set
open scoped ENNReal

namespace KPZ.ContactSquare

private theorem abs_log_heat_sub_le {l : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C)
    (hfree : ∀ σ : ℝ, 1 ≤ σ → (σ ≤ 4 ∨ l = 1) →
      ContDiff ℝ 1 (periodize l (heatKernel σ)) ∧ ∀ x : Plane,
        0 < periodize l (heatKernel σ) x ∧
        DifferentiableAt ℝ (fun σ' => Real.log (periodize l (heatKernel σ') x)) σ ∧
        ‖fderiv ℝ (fun y => Real.log (periodize l (heatKernel σ) y)) x‖ ≤ C * (1 + torusNorm l x) ∧
        |deriv (fun σ' => Real.log (periodize l (heatKernel σ') x)) σ| ≤ C * (1 + torusNorm l x ^ 2))
    {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ 4 ∨ l = 1)
    {x y : Plane} {R ε : ℝ} (hR : 0 ≤ R) (hy : torusNorm l y ≤ R) (hxy : ‖x - y‖ ≤ ε) :
    |Real.log (periodize l (heatKernel t) x) - Real.log (periodize l (heatKernel s) y)| ≤
      C * ((1 + R + ε) * ε + (1 + R ^ 2) * (t - s)) := by
  let p := fun u z => Real.log (periodize l (heatKernel u) z)
  have hε := (norm_nonneg _).trans hxy
  have ht₁ := hs.trans hst
  have hspace : |p t x - p t y| ≤ C * (1 + R + ε) * ε := by
    have hc := (hfree t ht₁ ht).1
    have hd (z : Plane) : DifferentiableAt ℝ (p t) z :=
      (hc.differentiable (by norm_num) z).log ((hfree t ht₁ ht).2 z).1.ne'
    have hb (z : Plane) (hz : z ∈ closedBall y ε) :
        ‖fderiv ℝ (p t) z‖ ≤ C * (1 + R + ε) := by
      have hh := Metric.infDist_le_infDist_add_dist (s := lattice l) (x := z) (y := y)
      have hd' := Metric.mem_closedBall.mp hz
      exact ((hfree t ht₁ ht).2 z).2.2.1.trans
        (mul_le_mul_of_nonneg_left (by
          change torusNorm l z ≤ torusNorm l y + dist z y at hh
          linarith) hC)
    have H := (convex_closedBall y ε).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) hb (mem_closedBall_self hε) (by rwa [mem_closedBall, dist_eq_norm])
    rw [Real.norm_eq_abs] at H
    exact H.trans (mul_le_mul_of_nonneg_left hxy (by positivity))
  have htime : |p t y - p s y| ≤ C * (1 + R ^ 2) * (t - s) := by
    have hdata (u : ℝ) (hu : u ∈ Icc s t) : 1 ≤ u ∧ (u ≤ 4 ∨ l = 1) :=
      ⟨hs.trans hu.1, ht.imp (hu.2.trans) id⟩
    have hd (u : ℝ) (hu : u ∈ Icc s t) : DifferentiableAt ℝ (fun u' => p u' y) u :=
      ((hfree u (hdata u hu).1 (hdata u hu).2).2 y).2.1
    have hb (u : ℝ) (hu : u ∈ Icc s t) :
        ‖deriv (fun u' => p u' y) u‖ ≤ C * (1 + R ^ 2) := by
      rw [Real.norm_eq_abs]
      exact ((hfree u (hdata u hu).1 (hdata u hu).2).2 y).2.2.2.trans
        (mul_le_mul_of_nonneg_left
          (add_le_add_right (pow_le_pow_left₀ Metric.infDist_nonneg hy 2) 1) hC)
    have H := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le hd hb
      (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using H
  change |p t x - p s y| ≤ _
  calc
    _ ≤ |p t x - p t y| + |p t y - p s y| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hspace htime
    _ = _ := by ring

/-- Uniform heat-ratio variation for a product of positions, including large times
on the unit torus. This form records both the displacement and the time increment. -/
public theorem abs_log_torusHeat_ratio_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ →
    ∀ {s t : ℝ}, 1 ≤ s → s ≤ t → (t ≤ 4 ∨ l = 1) → ∀ {R ε : ℝ}, 0 ≤ R →
    ∀ x y : Fin n → Plane, (∀ i, torusNorm l (y i) ≤ R) → (∀ i, ‖x i - y i‖ ≤ ε) →
      0 < torusHeat l t x ∧ 0 < torusHeat l s y ∧
      |Real.log (torusHeat l t x / torusHeat l s y)| ≤
        C * ((1 + R + ε) * ε + (1 + R ^ 2) * (t - s)) := by
  obtain ⟨C, hC⟩ := freeKernels
  let A := max C 0
  have hA : 0 ≤ A := le_max_right _ _
  refine ⟨n * A, by positivity, ?_⟩
  intro l hl hlt s t hs hst ht R ε hR x y hy hxy
  obtain ⟨h, _⟩ := hC l hl hlt
  have hf u hu hu' := h u hu hu'
  have hfA (u : ℝ) (hu : 1 ≤ u) (hu' : u ≤ 4 ∨ l = 1) :
      ContDiff ℝ 1 (periodize l (heatKernel u)) ∧ ∀ z : Plane,
        0 < periodize l (heatKernel u) z ∧
        DifferentiableAt ℝ (fun u' => Real.log (periodize l (heatKernel u') z)) u ∧
        ‖fderiv ℝ (fun z' => Real.log (periodize l (heatKernel u) z')) z‖ ≤ A * (1 + torusNorm l z) ∧
        |deriv (fun u' => Real.log (periodize l (heatKernel u') z)) u| ≤ A * (1 + torusNorm l z ^ 2) := by
    obtain ⟨hc, hb⟩ := hf u hu hu'
    refine ⟨hc, fun z => ?_⟩
    obtain ⟨hp, hd, hx, ht'⟩ := hb z
    have hdz : 0 ≤ torusNorm l z := Metric.infDist_nonneg
    exact ⟨hp, hd, hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      ht'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have htpos (i) := ((hfA t (hs.trans hst) ht).2 (x i)).1
  have hspos (i) := ((hfA s hs (ht.imp (hst.trans) id)).2 (y i)).1
  have htp : 0 < torusHeat l t x := Finset.prod_pos fun i _ => htpos i
  have hsp : 0 < torusHeat l s y := Finset.prod_pos fun i _ => hspos i
  refine ⟨htp, hsp, ?_⟩
  rw [Real.log_div htp.ne' hsp.ne']
  unfold torusHeat
  rw [Real.log_prod (fun i _ => (htpos i).ne'), Real.log_prod (fun i _ => (hspos i).ne'),
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |Real.log (periodize l (heatKernel t) (x i)) -
          Real.log (periodize l (heatKernel s) (y i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, A * ((1 + R + ε) * ε + (1 + R ^ 2) * (t - s)) :=
      Finset.sum_le_sum fun i _ => abs_log_heat_sub_le hA hfA hs hst ht hR (hy i) (hxy i)
    _ = _ := by simp [mul_assoc]

end KPZ.ContactSquare
