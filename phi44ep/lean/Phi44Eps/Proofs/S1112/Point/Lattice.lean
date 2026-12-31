module

public import Phi44Eps.Proofs.S1112.Point.LatticeDisc
import Phi44Eps.Proofs.S1112.Point.Average
import Phi44Eps.Proofs.S1112.Point.Riemann

/-!
# The six sums

Paper `paper/phi44eps.tex`, lines 4176–4196. The averages of `R^{3-α} G_∞(x - ∑ kᵢvᵢ + ∑ lᵢvᵢ)` over the six integers `kᵢ, lᵢ`, with the weights `R⁻¹ weight n (k/R)`, differ from `R^{3-α} G_∞(x)` by at most
`averageBound C n M δ`, if `2⁻ⁿ ≤ δ` and `R⁻¹ ≤ δ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.PointRate

/-- The bound of the last display of line 4196. -/
@[expose] noncomputable def averageBound (C : ℝ) (n : ℕ) (M δ : ℝ) : ℝ := 2 * (3 : ℕ) * (165 * (C * (1 + n) ^ 2 * M) * δ) * (4 * (C * (1 + n))) ^ (2 * 3)

/-- The weight on the lattice. -/
@[expose] noncomputable def latticeWeight (R : ℝ) (n : ℕ) (j : ℤ) : ℝ := R⁻¹ * weight n (j / R)

theorem lattice_average_sub_le {ε : ℝ} {g : ℝ≥0∞} {R M C δ : ℝ} {n : ℕ} {x : Site} (hR : 1 ≤ R) (hw : IsWeight C n)
    (hdisc : ∀ u : Site, Good R u → ∀ i, ∃ F : ℂ → ℂ, IsDisc M F ∧ ∀ j : ℤ, |(j : ℝ) / R| < 1 / 20 → (F ((j / R : ℝ) : ℂ)).re = R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) (u + j • dir i))
    (hx : siteNorm x = R) (h0 : ∀ k, 0 ≤ x k) (h1 : ∀ k, x k ≤ x 0) (hn : (1 / 2) ^ n ≤ δ) (hRδ : R⁻¹ ≤ δ) :
    |∫ k, (∏ i, latticeWeight R n (k i)) * ∫ l, (∏ i, latticeWeight R n (l i)) * (R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) (x - combine k + combine l))
        ∂(Measure.pi fun _ : Fin 3 => Measure.count) ∂(Measure.pi fun _ : Fin 3 => Measure.count) - R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) x| ≤ averageBound C n M δ := by
  have hR0 : 0 < R := by linarith
  have hC := hw.one_le
  have hnn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hδ : 0 ≤ δ := (inv_pos.2 hR0).le.trans hRδ
  let K : Set ℤ := {j | |(j : ℝ) / R| < 1 / 200}
  have hK : ∀ j ∉ K, latticeWeight R n j = 0 := fun j hj => by rw [latticeWeight, hw.zero _ (not_lt.1 hj), mul_zero]
  have hsmall {j : ℤ} (hj : j ∈ K) : |(j : ℝ)| ≤ R / 200 := by
    have h2 : |(j : ℝ) / R| < 1 / 200 := hj
    rw [abs_div, abs_of_pos hR0, div_lt_iff₀ hR0] at h2
    linarith
  have h0K : (0 : ℤ) ∈ K := by simp [K]
  have hup {k : Fin 3 → ℤ} (hk : ∀ i, k i ∈ K) (i : Fin 3) : ∀ a, Function.update k i 0 a ∈ K := by
    intro a
    by_cases h : a = i
    · subst h; simpa using h0K
    · simpa [h] using hk a
  have hzero (t : ℝ) (ht : 1 ≤ |t|) : weight n t = 0 := hw.zero t (by linarith)
  obtain ⟨hWa, hWb⟩ := sum_le hR (f := fun t => |weight n t|) (fun t ht => by simp only [hzero t ht, abs_zero]) (by positivity : 0 ≤ C * (1 + n)) hw.abs_le
  have habs (j : ℤ) : |latticeWeight R n j| = R⁻¹ * |weight n (j / R)| := by rw [latticeWeight, abs_mul, abs_of_pos (inv_pos.2 hR0)]
  have hWi : Integrable (latticeWeight R n) Measure.count := by
    refine (integrable_norm_iff (measurable_of_countable _).aestronglyMeasurable).1 (hWa.congr (ae_of_all _ fun j => (habs j).symm))
  have hA : ∫ j, |latticeWeight R n j| ∂Measure.count ≤ 4 * (C * (1 + n)) := by simpa only [habs] using hWb
  let H : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ := fun k l => R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) (x - combine k + combine l)
  have hgood {k l : Fin 3 → ℤ} (hk : ∀ i, k i ∈ K) (hl : ∀ i, l i ∈ K) : Good R (x - combine k + combine l) := good_combine hx h0 h1 (fun i => hsmall (hk i)) fun i => hsmall (hl i)
  have hM0 : 0 ≤ M := by
    obtain ⟨F, hF, -⟩ := hdisc _ (hgood (k := fun _ => 0) (l := fun _ => 0) (fun _ => h0K) fun _ => h0K) 0
    exact hF.nonneg
  -- one variable
  have hone {F : ℂ → ℂ} (hF : IsDisc M F) {f : ℤ → ℝ} (hf : ∀ j : ℤ, |(j : ℝ) / R| < 1 / 20 → (F ((j / R : ℝ) : ℂ)).re = f j) :
      |∫ j, latticeWeight R n j * f j ∂Measure.count - f 0| ≤ 165 * (C * (1 + n) ^ 2 * M) * δ := by
    have e1 : ∫ j, latticeWeight R n j * f j ∂Measure.count = ∫ j : ℤ, R⁻¹ * weight n (j / R) * (F ((j / R : ℝ) : ℂ)).re ∂Measure.count := by
      refine integral_congr_ae (ae_of_all _ fun j => ?_)
      by_cases hj : j ∈ K
      · have h2 : |(j : ℝ) / R| < 1 / 200 := hj
        simp only [hf j (h2.trans (by norm_num)), latticeWeight]
      · have h3 := hK j hj
        simp only [latticeWeight] at h3
        simp only [latticeWeight, h3, zero_mul]
    have e2 : f 0 = (F 0).re := by
      rw [← hf 0 (by simp)]
      simp
    rw [e1, e2]
    refine (sum_weight_sub_le hF hw hR).trans ?_
    have h4 : C * (1 + n) * M * (1 / 2) ^ n ≤ C * (1 + n) ^ 2 * M * δ := by gcongr; nlinarith
    have h5 : 4 * (41 * (C * (1 + n) ^ 2 * M)) / R ≤ 4 * (41 * (C * (1 + n) ^ 2 * M)) * δ := by rw [div_eq_mul_inv]; gcongr
    linarith
  have h := abs_double_average_sub_le (μ := Measure.count) (H := H) hWi hK (A := 4 * (C * (1 + n))) (by nlinarith) hA h0K (M := M) (η := 165 * (C * (1 + n) ^ 2 * M) * δ) (by positivity)
    (measurable_of_countable _) (fun k l hk hl => ?_) (fun k l hk hl i => ?_) fun k hk i => ?_
  · have e : H (fun _ => 0) (fun _ => 0) = R ^ (3 - alphaExp ε) * twoPoint (criticalLaw ε g) x := by simp only [H, combine_zero, sub_zero, add_zero]
    rw [e] at h
    exact h
  · obtain ⟨F, hF, hF'⟩ := hdisc _ (hgood hk hl) 0
    have h2 := hF' 0 (by simp)
    rw [zero_smul, add_zero] at h2
    simp only [H]
    rw [← h2]
    exact hF.abs_re_le (by simp)
  · obtain ⟨F, hF, hF'⟩ := hdisc _ (hgood hk (hup hl i)) i
    have h2 := hone hF (f := fun j => H k (Function.update l i j)) fun j hj => by
      rw [hF' j hj]
      simp only [H]
      rw [combine_update l i j, add_assoc]
    exact h2
  · obtain ⟨F, hF, hF'⟩ := hdisc _ (hgood (hup hk i) (l := fun _ => 0) fun _ => h0K) i
    have h2 := hone hF.comp_neg (f := fun j => H (Function.update k i j) fun _ => 0) fun j hj => by
      have h3 := hF' (-j) (by rw [Int.cast_neg, neg_div, abs_neg]; exact hj)
      have e : -((j / R : ℝ) : ℂ) = (((-j : ℤ) / R : ℝ) : ℂ) := by push_cast; ring
      simp only [e, h3, H]
      rw [combine_update k i j]
      congr 2
      rw [neg_smul]
      abel
    exact h2

end Phi44Eps.Proofs.PointRate
