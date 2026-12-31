module

public import KPZ.Proofs.Sec05.Designated.WeightProduct
import KPZ.Proofs.Sec08.Resolvent.Weight
import KPZ.Proofs.Sec09a.LocalTest.EndpointDensities

/-!
# Discarding the marks that meet an incoming contact

The estimate in Step 3 of the proof of Proposition 5.10 uses that the positions in the
contact event lie in at most two designated blocks. All the other
marks integrate independently.
-/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Designated

private theorem map_pick_pair {q : ℕ} (i : Fin (q * 2))
    (A : Measure Plane) [IsProbabilityMeasure A] :
    (A.prod A).map (pick i) = A := by
  by_cases hi : (finProdFinEquiv.symm i).2 = 0
  · have he : (pick i : Plane × Plane → Plane) = Prod.fst := by
      funext w
      simp only [pick, ite_eq_left hi]
    rw [he, Measure.map_fst_prod, measure_univ, one_smul]
  · have he : (pick i : Plane × Plane → Plane) = Prod.snd := by
      funext w
      simp only [pick, ite_eq_right hi]
    rw [he, Measure.map_snd_prod, measure_univ, one_smul]

private theorem pair_close_same_block {q : ℕ} {l : ℝ≥0∞}
    {ij : Fin (q * 2) × Fin (q * 2)} (hi : ij ∈ edges (q * 2))
    (hs : block ij.1 = block ij.2) (u : ℝ) :
    {w : Plane × Plane | torusNorm l (pick ij.1 w - pick ij.2 w) ≤ u} =
      {w : Plane × Plane | torusNorm l (w.1 - w.2) ≤ u} := by
  obtain ⟨i, j⟩ := ij
  have hij := mem_edges.mp hi
  obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, e⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [block, Equiv.symm_apply_apply] at hs
  subst b
  fin_cases k <;> fin_cases e
  · exact (lt_irrefl _ hij).elim
  · simp [pick]
  · change 1 + 2 * a.val < 0 + 2 * a.val at hij
    omega
  · exact (lt_irrefl _ hij).elim

/-- The marked incoming mass of a close edge uses at most two unmarked
blocks. The two caps can come from different spatial scales. -/
public theorem marked_close_le {q : ℕ} (A : Measure Plane) [IsProbabilityMeasure A]
    {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f) (hf₁ : ∀ w, f w ≤ 1) {X Y : ℝ≥0∞}
    (hX : (∫⁻ w, f w ∂A.prod A) ≤ X) {l : ℝ≥0∞} {u : ℝ}
    (hclose : A.prod A {w | torusNorm l (w.1 - w.2) ≤ u} ≤ Y)
    {ij : Fin (q * 2) × Fin (q * 2)} (hi : ij ∈ edges (q * 2)) (hq : 2 ≤ q) (hX₁ : X ≤ 1) :
    (∫⁻ W, {W : Fin q → Plane × Plane |
          torusNorm l (assemble W ij.1 - assemble W ij.2) ≤ u}.indicator 1 W *
        ∏ a : Fin q, f (W a) ∂Measure.pi (fun _ => A.prod A)) ≤ Y * X ^ (q - 2) := by
  classical
  let a := block ij.1
  let b := block ij.2
  let v (k : Fin q) (w : Plane × Plane) := if k = a ∨ k = b then 1 else f w
  let μ := A.prod A
  let ν (k : Fin q) := μ.withDensity (v k)
  let S := {W : Fin q → Plane × Plane | torusNorm l (assemble W ij.1 - assemble W ij.2) ≤ u}
  have hv (k : Fin q) : Measurable (v k) := by
    by_cases h : k = a ∨ k = b
    · simpa only [v, ite_eq_left h] using (measurable_const (a := (1 : ℝ≥0∞)) :
        Measurable fun _ : Plane × Plane => (1 : ℝ≥0∞))
    · simpa only [v, ite_eq_right h] using hf
  have hv₁ (k : Fin q) (w : Plane × Plane) : v k w ≤ 1 := by unfold v; split <;> simp [hf₁ w]
  have hν (k : Fin q) : ν k univ ≤ 1 := by
    rw [show ν k univ = (μ.withDensity (v k)) univ by rfl, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, ← measure_univ (μ := μ), ← lintegral_one]
    exact lintegral_mono (hv₁ k)
  let : ∀ k, IsFiniteMeasure (ν k) := fun k => ⟨(hν k).trans_lt ENNReal.one_lt_top⟩
  have hνa : ν a = μ := by simp [ν, v]
  have hνb : ν b = μ := by simp [ν, v]
  have hνo (k : Fin q) (ha : k ≠ a) (hb : k ≠ b) : ν k univ ≤ X := by
    simpa only [ν, v, ha, hb, false_or, ite_false, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] using hX
  have hm : Measurable (assemble (q := q) (E := Plane)) := measurable_assemble
  let Wd (W : Fin q → Plane × Plane) := assemble W ij.1 - assemble W ij.2
  have hmW : Measurable Wd := by
    change Measurable ((fun w : Fin (q * 2) → Plane => w ij.1 - w ij.2) ∘ assemble)
    exact ((measurable_pi_apply ij.1).sub (measurable_pi_apply ij.2)).comp hm
  have hS : MeasurableSet S := measurableSet_le
    ((Metric.continuous_infDist_pt (lattice l)).measurable.comp hmW) measurable_const
  calc
    _ ≤ ∫⁻ W, (∏ k : Fin q, v k (W k)) * S.indicator 1 W ∂Measure.pi (fun _ => μ) := by
      apply lintegral_mono
      intro W
      change S.indicator 1 W * (∏ k, f (W k)) ≤ _
      rw [mul_comm (S.indicator _ _)]
      refine mul_le_mul_left ?_ _
      refine Finset.prod_le_prod fun k _ => ?_
      unfold v
      split
      · exact hf₁ _
      · exact le_rfl
    _ = Measure.pi ν S := by
      have hvprod : Measurable (fun W : Fin q → Plane × Plane => ∏ k, v k (W k)) :=
        Finset.measurable_prod _ fun k _ => (hv k).comp (measurable_pi_apply k)
      have hind : Measurable (S.indicator (1 : (Fin q → Plane × Plane) → ℝ≥0∞)) :=
        measurable_const.indicator hS
      let F (W : Fin q → Plane × Plane) := ∏ k, v k (W k)
      have hh := lintegral_withDensity_eq_lintegral_mul (Measure.pi (fun _ : Fin q => μ))
        (f := F) hvprod hind
      rw [← LocalTest.pi_withDensity _ _ hv, lintegral_indicator_one hS] at hh
      exact hh.symm
    _ ≤ _ := by
      by_cases hab : a = b
      · let T := {w : Plane × Plane | torusNorm l (pick ij.1 w - pick ij.2 w) ≤ u}
        have hT : MeasurableSet T :=
          measurableSet_le ((Metric.continuous_infDist_pt (lattice l)).measurable.comp
            ((measurable_pick ij.1).sub (measurable_pick ij.2))) measurable_const
        have hST : S = Function.eval a ⁻¹' T := by
          ext W
          simp only [S, T, mem_preimage, mem_ofPred_eq, assemble_eq_pick]
          change torusNorm l (pick ij.1 (W a) - pick ij.2 (W b)) ≤ u ↔
            torusNorm l (pick ij.1 (W a) - pick ij.2 (W a)) ≤ u
          rw [hab]
        rw [hST, ← Measure.map_apply (measurable_pi_apply a) hT, Measure.pi_map_eval,
          Measure.smul_apply, smul_eq_mul, hνa]
        unfold T
        rw [pair_close_same_block hi hab]
        have hc : (Finset.univ.erase a).card = q - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hp : (∏ k ∈ Finset.univ.erase a, ν k univ) ≤ X ^ (q - 2) := by
          calc
            _ ≤ X ^ (q - 1) := by
              rw [← hc]
              exact Finset.prod_le_pow_card _ _ _ fun k hk =>
                hνo k (Finset.ne_of_mem_erase hk) (hab ▸ Finset.ne_of_mem_erase hk)
            _ ≤ _ := pow_le_pow_right_of_le_one' hX₁ (by omega)
        rw [mul_comm]
        exact mul_le_mul' hclose hp
      · let f₀ (w : (Plane × Plane) × (Plane × Plane)) := (pick ij.1 w.1, pick ij.2 w.2)
        let U := {z : Plane × Plane | torusNorm l (z.1 - z.2) ≤ u}
        let T := f₀ ⁻¹' U
        have hU : MeasurableSet U := measurableSet_le
          ((Metric.continuous_infDist_pt (lattice l)).measurable.comp (measurable_fst.sub measurable_snd))
          measurable_const
        have hf₀ : Measurable f₀ := by
          have h₁ : Measurable (fun w : (Plane × Plane) × (Plane × Plane) => (pick ij.1 w.1 : Plane)) :=
            (measurable_pick ij.1).comp measurable_fst
          have h₂ : Measurable (fun w : (Plane × Plane) × (Plane × Plane) => (pick ij.2 w.2 : Plane)) :=
            (measurable_pick ij.2).comp measurable_snd
          exact h₁.prodMk h₂
        have hST : S = (fun W => (W a, W b)) ⁻¹' T := by
          ext W
          simp only [S, T, f₀, U, mem_preimage, mem_ofPred_eq, assemble_eq_pick, a, b]
        rw [hST, ← Measure.map_apply ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) (hf₀ hU),
          map_pi_pair ν hab, Measure.smul_apply, smul_eq_mul, hνa, hνb, mul_comm]
        have hmap : (μ.prod μ).map f₀ = μ := by
          change (μ.prod μ).map (Prod.map (pick ij.1) (pick ij.2)) = μ
          rw [← Measure.map_prod_map μ μ (measurable_pick ij.1)
            (measurable_pick ij.2),
            map_pick_pair ij.1 A, map_pick_pair ij.2 A]
        have ht : (μ.prod μ) T ≤ Y := by
          unfold T
          rw [← Measure.map_apply hf₀ hU, hmap]
          exact hclose
        have hc : ((Finset.univ.erase a).erase b).card = q - 2 := by
          rw [Finset.card_erase_of_mem (by simp [Ne.symm hab]), Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
        refine mul_le_mul' ht ?_
        rw [← hc]
        exact Finset.prod_le_pow_card _ _ _ fun k hk =>
          hνo k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)

end KPZ.Designated
