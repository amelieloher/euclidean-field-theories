module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Sec09a.ForecastOne.BridgeEnergy
import Mathlib.Tactic.Linarith

/-!
# Displacements on the run of cuts

The two increments per cut in Step 1 of the proof of Lemma 9.11 are disjoint.
Markov's inequality controls the loss from the displacement restriction in
Step 1 of the proof of Lemma 9.11 by the mean energy.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.ForecastOne

@[expose] public noncomputable def increments (k : ℕ) (f : Path) : ℝ :=
  ‖f ((k : ℝ) + 1 / 4) - f k‖ + ‖f ((k : ℝ) + 3 / 4) - f ((k : ℝ) + 1 / 4)‖

private noncomputable def energyAt (k : ℕ) (f : Path) : ℝ :=
  ‖f ((k : ℝ) + 1 / 4) - f k‖ ^ 2 + ‖f ((k : ℝ) + 3 / 4) - f ((k : ℝ) + 1 / 4)‖ ^ 2

public noncomputable def runEnergy (a n : ℕ) (f : Path) : ℝ :=
  ∑ k ∈ Finset.Ico a (a + n), energyAt k f

private theorem energyAt_measurable (k : ℕ) : Measurable (energyAt k) :=
  (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).norm.pow_const 2).add
    (((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).norm.pow_const 2)

private theorem energyAt_nonneg (k : ℕ) (f : Path) : 0 ≤ energyAt k f :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

public theorem runEnergy_measurable (a n : ℕ) : Measurable (runEnergy a n) :=
  Finset.measurable_sum _ fun k _ => energyAt_measurable k

public theorem runEnergy_nonneg (a n : ℕ) (f : Path) : 0 ≤ runEnergy a n f :=
  Finset.sum_nonneg fun k _ => energyAt_nonneg k f

public theorem run_bounds {N a n k : ℕ} (hr : IsForecastRun N a n)
    (hk : k ∈ Finset.Ico a (a + n)) : (1 : ℝ) ≤ k ∧ (k : ℝ) + 1 ≤ N - 1 := by
  obtain ⟨hl, hh⟩ := Finset.mem_Ico.1 hk
  obtain ⟨hN, _, ha, hn⟩ := hr
  have hk₁ : 1 ≤ k := by omega
  have hk₂ : k + 2 ≤ N := by omega
  have H : (k : ℝ) + 2 ≤ N := by exact_mod_cast hk₂
  exact ⟨by exact_mod_cast hk₁, by linarith⟩

public theorem freeRunEnergy {N a n : ℕ} (hr : IsForecastRun N a n) :
    (∫⁻ f : Path, ENNReal.ofReal (Real.exp (runEnergy a n f / 4)) ∂bridge 0 N 0 0) ≤
      ENNReal.ofReal (4 / 3) ^ (2 * n) := by
  let S := Finset.Ico a (a + n)
  let u (i : S × Fin 2) : ℝ := if i.2 = 0 then (i.1 : ℕ) else (i.1 : ℕ) + (1 / 4 : ℝ)
  let w (i : S × Fin 2) : ℝ :=
    if i.2 = 0 then (i.1 : ℕ) + (1 / 4 : ℝ) else (i.1 : ℕ) + (3 / 4 : ℝ)
  have he (f : Path) : runEnergy a n f = ∑ i : S × Fin 2, ‖f (w i) - f (u i)‖ ^ 2 := by
    change (∑ k ∈ S, energyAt k f) = _
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [energyAt, Fin.sum_univ_two, u, w, ite_true, hne, ite_false]
  simp_rw [he]
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) hr.1)
  have hshort (i : S × Fin 2) : w i - u i ≤ 1 / 2 := by
    dsimp only [u, w]
    split_ifs <;> linarith
  have hab (i : S × Fin 2) : u i ≤ w i := by
    dsimp only [u, w]
    split_ifs <;> linarith
  have hu (i : S × Fin 2) : 0 ≤ u i := by
    dsimp only [u]
    split_ifs <;> positivity
  have hw (i : S × Fin 2) : w i ≤ N := by
    have hk := (run_bounds hr i.1.property).2
    dsimp only [w]
    split_ifs <;> linarith
  have hordered (i j : S × Fin 2) (hij : (i.1 : ℕ) < j.1) : w i ≤ u j := by
    have hc : ((i.1 : ℕ) : ℝ) + 1 ≤ (j.1 : ℕ) := by exact_mod_cast hij
    dsimp only [w, u]
    split_ifs <;> linarith
  have hdisj (i j : S × Fin 2) (hij : i ≠ j) : w i ≤ u j ∨ w j ≤ u i := by
    rcases lt_trichotomy (i.1 : ℕ) j.1 with h | h | h
    · exact Or.inl (hordered i j h)
    · have h₁ : i.1 = j.1 := Subtype.ext h
      have h₂ : i.2 ≠ j.2 := fun he => hij (Prod.ext h₁ he)
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      dsimp only at h₁ h₂
      subst j
      have hcases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> decide
      have hne : (1 : Fin 2) ≠ 0 := by decide
      rcases hcases hi with (rfl | rfl) <;> rcases hcases hj with (rfl | rfl)
      · exact (h₂ rfl).elim
      · exact Or.inl (by simp only [u, w, ite_true, hne, ite_false, le_refl])
      · exact Or.inr (by simp only [u, w, ite_true, hne, ite_false, le_refl])
      · exact (h₂ rfl).elim
    · exact Or.inr (hordered j i h)
  have hb := lintegral_bridge_energy N hN u w hu hab hw hdisj hshort
  rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.card_Ico,
    Nat.add_sub_cancel_left, Nat.mul_comm] at hb

/-- Average exceptional probability for a displacement cutoff, under a finite path/noise law. -/
public theorem largeIncrement_average {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure (Ω × Path)} [IsFiniteMeasure P] {a n D : ℕ} (hn : 0 < n) (hD : 0 < D)
    {C : ℝ} (hi : Integrable (fun p => runEnergy a n p.2) P)
    (hmean : (∫ p, runEnergy a n p.2 ∂P) ≤ C * n) :
    runAverage a n (fun k => P.real {p | (D : ℝ) < increments k p.2}) ≤ 2 * C / (D : ℝ) ^ 2 := by
  let S := Finset.Ico a (a + n)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let q := (D : ℝ) ^ 2 / 2
  have hq : 0 < q := by dsimp [q]; positivity
  have hint (k : ℕ) (hk : k ∈ S) : Integrable (fun p : Ω × Path => energyAt k p.2) P :=
    hi.mono' ((energyAt_measurable k).comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => by
        rw [Real.norm_of_nonneg (energyAt_nonneg k p.2)]
        exact Finset.single_le_sum (fun j _ => energyAt_nonneg j p.2) hk)
  have hmarkov (k : ℕ) (hk : k ∈ S) : q * P.real {p | (D : ℝ) < increments k p.2} ≤
      ∫ p, energyAt k p.2 ∂P := by
    have hsub : {p : Ω × Path | (D : ℝ) < increments k p.2} ⊆ {p | q ≤ energyAt k p.2} := by
      intro p hp
      dsimp only [Set.mem_ofPred_eq, increments] at hp
      dsimp only [Set.mem_ofPred_eq, q, energyAt]
      have h := pow_le_pow_left₀ hDr.le hp.le 2
      nlinarith only [h, sq_nonneg (‖p.2 ((k : ℝ) + 1 / 4) - p.2 k‖ -
        ‖p.2 ((k : ℝ) + 3 / 4) - p.2 ((k : ℝ) + 1 / 4)‖)]
    have hm : q * P.real {p : Ω × Path | q ≤ energyAt k p.2} ≤ ∫ p, energyAt k p.2 ∂P :=
      mul_meas_ge_le_integral_of_nonneg (f := fun p : Ω × Path => energyAt k p.2)
        (ae_of_all _ fun p => energyAt_nonneg k p.2) (hint k hk) q
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hsub) hq.le).trans hm
  have hsum : (∑ k ∈ S, q * P.real {p | (D : ℝ) < increments k p.2}) ≤ C * n := by
    refine (Finset.sum_le_sum hmarkov).trans ?_
    rw [← integral_finsetSum _ hint]
    exact hmean
  rw [← Finset.mul_sum] at hsum
  change (n : ℝ)⁻¹ * (∑ k ∈ S, P.real {p | (D : ℝ) < increments k p.2}) ≤ _
  rw [inv_mul_eq_div, div_le_iff₀ hnr]
  have he : 2 * C / (D : ℝ) ^ 2 * n = (C * n) / q := by dsimp only [q]; ring
  rw [he, le_div_iff₀ hq, mul_comm]
  exact hsum

end KPZ.ForecastOne
