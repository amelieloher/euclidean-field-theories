module

public import KPZ.Defs.TrialOperators
public import KPZ.Proofs.Sec06.Expansion.FreeTransferL1
import KPZ.Proofs.Sec06.Expansion.FreeMarginals
public import KPZ.Proofs.Sec05.Trial.Insertion
import KPZ.Proofs.Sec06.Expansion.GaussianWindow

/-! Bounds for a single insertion in the free Gaussian marginal (Step 4 of the proof of Theorem
6.4). -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Expansion

open Trial

private theorem abs_insertion_at_tuple {n : ℕ} (X : Fin (n+2) → Plane)
    {W : Plane → ℝ} {F : ℕ → (Fin n → Plane) → ℝ} {c : ℕ} {B A : ℝ}
    (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hF : ∀ b ≤ c, ∀ σ : Equiv.Perm (Fin (n+2)), |F b (firstPositions (X ∘ σ))| ≤ B)
    (hW : ∀ i j, |W (X i - X j)| ≤ A) :
    |insertion W F c X| ≤ insertionConstant n * B * A := by
  let F' (b : ℕ) (Y : Fin n → Plane) := if |F b Y| ≤ B then F b Y else 0
  let W' (x : Plane) := if |W x| ≤ A then W x else 0
  have hF' b Y : |F' b Y| ≤ B := by
    unfold F'
    split
    · assumption
    · simpa only [abs_zero] using hB
  have hW' x : |W' x| ≤ A := by
    unfold W'
    split
    · assumption
    · simpa only [abs_zero] using hA
  have heF (b) (hb : b ≤ c) (σ : Equiv.Perm (Fin (n+2))) :
      F' b (firstPositions (X ∘ σ)) = F b (firstPositions (X ∘ σ)) := by
    exact ite_eq_left (hF b hb σ)
  have heW (i j) : W' (X i - X j) = W (X i - X j) := by
    exact ite_eq_left (hW i j)
  have he : insertion W' F' c X = insertion W F c X := by
    unfold insertion insertionJet
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    simp only [heF c le_rfl σ, ite_apply, Pi.zero_apply, heF _ (Nat.sub_le _ _) σ, heW]
  rw [← he]
  exact insertion_sup (c := c) hB hA hF' hW' X

private theorem sampleAbs_integrable {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hB x))

private theorem firstPositions_marginal {n : ℕ} {s : ℝ} (hs : 0 < s)
    (σ : Equiv.Perm (Fin (n+2))) :
    MeasurePreserving (fun X => firstPositions (X ∘ σ))
      (freeTupleLaw (n+2) s) (freeTupleLaw n s) := by
  let _ := freePositionLaw_probability hs
  let e : Fin n ↪ Fin (n+2) := (Fin.castAddEmb 2).trans σ.toEmbedding
  have he (X : Fin (n+2) → Plane) : firstPositions (X ∘ σ) = X ∘ e := rfl
  refine ⟨measurable_pi_iff.mpr (fun i => measurable_pi_apply (e i)), ?_⟩
  simp_rw [he]
  exact product_sample_marginal (freePositionLaw s) e

/-- Integrated insertion bound in the free Gaussian reference measure. -/
public theorem abs_insertion_heatIntegral_le {n : ℕ} {s A B : ℝ} (hs : 0 < s)
    (hA : 0 ≤ A) {W : Plane → ℝ} (hW : Measurable W) (hWb : ∀ x, |W x| ≤ A)
    {F : ℕ → (Fin n → Plane) → ℝ} (hF : ∀ b, Measurable (F b))
    (hFb : ∀ b X, |F b X| ≤ B) (c : ℕ) :
    (∫ X, |insertion W F c X| ∂freeTupleLaw (n+2) s) ≤
      insertionConstant n * A * (Nat.factorial (n+2) : ℝ) *
        ∑ b ∈ Finset.range (c+1), ∫ Y, |F b Y| ∂freeTupleLaw n s := by
  let μ := freeTupleLaw n s
  let ν := freeTupleLaw (n+2) s
  let _ : IsProbabilityMeasure μ := freeTupleLaw_probability hs n
  let _ : IsProbabilityMeasure ν := freeTupleLaw_probability hs (n+2)
  have hFin (b : ℕ) : Integrable (fun Y => |F b Y|) μ :=
    (sampleAbs_integrable (hF b) (hFb b)).abs
  let Y (σ : Equiv.Perm (Fin (n+2))) (X : Fin (n+2) → Plane) := firstPositions (X ∘ σ)
  let G (X : Fin (n+2) → Plane) := ∑ σ : Equiv.Perm (Fin (n+2)),
    ∑ b ∈ Finset.range (c+1), |F b (Y σ X)|
  have hG₀ (X : Fin (n+2) → Plane) : 0 ≤ G X :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hPoint (X : Fin (n+2) → Plane) : |insertion W F c X| ≤ insertionConstant n * G X * A := by
    apply abs_insertion_at_tuple X (hG₀ X) hA _ (fun i j => hWb (X i - X j))
    intro b hb σ
    have hh : |F b (Y σ X)| ≤ ∑ j ∈ Finset.range (c+1), |F j (Y σ X)| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (F j (Y σ X))) (Finset.mem_range.mpr (by omega))
    exact hh.trans (Finset.single_le_sum (fun ρ _ => Finset.sum_nonneg fun j _ =>
      abs_nonneg (F j (Y ρ X))) (Finset.mem_univ σ))
  have hrow (σ : Equiv.Perm (Fin (n+2))) (j : ℕ) :
      Integrable (fun X => |F j (Y σ X)|) ν :=
    (firstPositions_marginal hs σ).integrable_comp_of_integrable (hFin j)
  have hG : Integrable G ν :=
    integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun j _ => hrow σ j
  have hBm : 0 ≤ B := (abs_nonneg _).trans (hFb 0 0)
  have hIns : Measurable (insertion W F c) := by
    have hh := measurable_insertion_param (A := Unit) (F := fun _ => F) hW (fun b =>
      (hF b).comp measurable_snd) c
    exact hh.comp (f := fun X : Fin (n+2) → Plane => ((), X))
      (measurable_prodMk_left (x := ()))
  have hIi : Integrable (fun X => |insertion W F c X|) ν :=
    (sampleAbs_integrable hIns fun X => insertion_sup (c := c) hBm hA hFb hWb X).abs
  calc
    _ ≤ ∫ X, (insertionConstant n * A) * G X ∂ν := by
      apply integral_mono hIi (hG.const_mul _) (fun X => ?_)
      exact (hPoint X).trans_eq (by ring)
    _ = _ := by
      rw [integral_const_mul]
      unfold G
      rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ fun b _ => hrow σ b)]
      have he (σ : Equiv.Perm (Fin (n+2))) (b : ℕ) :
          (∫ X, |F b (Y σ X)| ∂ν) = ∫ Z, |F b Z| ∂μ := by
        have hpres := firstPositions_marginal hs σ
        have hv : Measurable (fun Z => |F b Z|) := continuous_abs.measurable.comp (hF b)
        have hmap := integral_map (μ := ν) hpres.measurable.aemeasurable hv.aestronglyMeasurable
        rw [hpres.map_eq] at hmap
        exact hmap.symm
      simp_rw [integral_finsetSum _ (fun b _ => hrow _ b), he]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      ring

private theorem insertion_sub_multiplier {n : ℕ} (W V : Plane → ℝ)
    (F : ℕ → (Fin n → Plane) → ℝ) (c : ℕ) (X : Fin (n+2) → Plane) :
    insertion (W - V) F c X = insertion W F c X - insertion V F c X := by
  unfold insertion insertionJet
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  ring

private theorem insertion_sub_tests {n : ℕ} (W : Plane → ℝ)
    (F G : ℕ → (Fin n → Plane) → ℝ) (c : ℕ) (X : Fin (n+2) → Plane) :
    insertion W (F-G) c X = insertion W F c X - insertion W G c X := by
  unfold insertion insertionJet
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  have h (j : ℕ) (Y : Fin n → Plane) :
      (if j ≤ c then (F-G) (c-j) else 0) Y =
        (if j ≤ c then F (c-j) else 0) Y - (if j ≤ c then G (c-j) else 0) Y := by
    split <;> simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
  rw [h, h]
  simp only [Pi.sub_apply]
  ring

/-- The area under the free Gaussian marginal controls the error caused by a
single insertion. Disagreement of the profiles is charged only on tuples
outside the common window. -/
public theorem abs_insertion_difference_integral_le
    {n : ℕ} {s A B R : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    {W V : Plane → ℝ} (hW : Measurable W) (hV : Measurable V)
    (hWb : ∀ x, |W x| ≤ A) (hVb : ∀ x, |V x| ≤ A) (hWV : ∀ x, ‖x‖ ≤ 2*R → W x = V x)
    {F G : ℕ → (Fin n → Plane) → ℝ} (hF : ∀ b, Measurable (F b))
    (hG : ∀ b, Measurable (G b)) (hFb : ∀ b X, |F b X| ≤ B) (hGb : ∀ b X, |G b X| ≤ B) (c : ℕ) :
    (∫ X, |insertion W F c X - insertion V G c X| ∂freeTupleLaw (n+2) s) ≤
      insertionConstant n * A * (Nat.factorial (n+2) : ℝ) *
        (∑ b ∈ Finset.range (c+1), ∫ Y, |F b Y - G b Y| ∂freeTupleLaw n s) +
        insertionConstant n * B * (2*A) * (2 * (n+2 : ℝ)) * Real.exp (-(R ^ 2) / (4*s)) := by
  let μ := freeTupleLaw n s
  let ν := freeTupleLaw (n+2) s
  let _ : IsProbabilityMeasure μ := freeTupleLaw_probability hs n
  let _ : IsProbabilityMeasure ν := freeTupleLaw_probability hs (n+2)
  let D := fun b X => F b X - G b X
  let S : Set (Fin (n+2) → Plane) := ⋃ i, {X | R < ‖X i‖}
  have hS : MeasurableSet S := MeasurableSet.iUnion fun i =>
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (measurable_pi_apply i))
  have hsp : ν S ≤ ENNReal.ofReal (2 * (n+2 : ℝ) * Real.exp (-(R ^ 2) / (4*s))) := by
    let _ := freePositionLaw_probability hs
    have hh := sampledGaussian_exit ν (fun i => Function.eval i) (fun _ => s)
      (fun i => measurable_pi_apply i) (fun i => (measurePreserving_eval
        (μ := fun _ : Fin (n+2) => freePositionLaw s) i).map_eq)
      hR (fun _ => ⟨hs,le_rfl⟩)
    push_cast at hh
    exact hh
  have hspreal : ν.real S ≤ 2 * (n+2 : ℝ) * Real.exp (-(R ^ 2) / (4*s)) := by
    have hz : 0 ≤ 2 * (n+2 : ℝ) * Real.exp (-(R ^ 2) / (4*s)) := by positivity
    simpa only [measureReal_def, ENNReal.toReal_ofReal hz] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hsp
  let E := insertionConstant n * B * (2*A)
  have hE : 0 ≤ E := by positivity [insertionConstant_nonneg n]
  have hbad (X : Fin (n+2) → Plane) :
      |insertion (W-V) G c X| ≤ S.indicator (fun _ => E) X := by
    by_cases h : X ∈ S
    · rw [indicator_of_mem h _]
      exact abs_insertion_at_tuple X hB (by positivity) (fun b _ σ => hGb b _) fun i j =>
        (abs_sub _ _).trans ((add_le_add (hWb _) (hVb _)).trans_eq (by ring))
    · rw [indicator_of_notMem h _]
      have hW₀ (i j : Fin (n+2)) : |(W-V) (X i - X j)| ≤ 0 := by
        have hR' (i : Fin (n+2)) : ‖X i‖ ≤ R :=
          le_of_not_gt fun h' => h (mem_iUnion.mpr ⟨i,h'⟩)
        have hD' : ‖X i - X j‖ ≤ 2*R := (norm_sub_le _ _).trans
          ((add_le_add (hR' i) (hR' j)).trans_eq (by ring))
        rw [Pi.sub_apply, hWV _ hD', sub_self, abs_zero]
      exact (abs_insertion_at_tuple X hB le_rfl (fun b _ _ => hGb b _) hW₀).trans_eq (mul_zero _)
  have hDb (b X) : |D b X| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (hFb b X) (hGb b X)).trans_eq (by ring))
  have hmeasure (U : Plane → ℝ) (J : ℕ → (Fin n → Plane) → ℝ)
      (hU : Measurable U) (hJ : ∀ b, Measurable (J b)) :
      Measurable (insertion U J c) := by
    have hh := measurable_insertion_param (A := Unit) (F := fun _ => J) hU
      (fun b => (hJ b).comp measurable_snd) c
    exact hh.comp (f := fun X : Fin (n+2) → Plane => ((), X))
      (measurable_prodMk_left (x := ()))
  have htest (U : Plane → ℝ) (J : ℕ → (Fin n → Plane) → ℝ) (B' A' : ℝ)
      (hB' : 0 ≤ B') (hA' : 0 ≤ A') (hU : Measurable U) (hJ : ∀ b, Measurable (J b))
      (hUb : ∀ z, |U z| ≤ A') (hJb : ∀ b X, |J b X| ≤ B') :
      Integrable (fun X => |insertion U J c X|) ν :=
    (sampleAbs_integrable (hmeasure U J hU hJ) (insertion_sup (c := c) hB' hA' hJb hUb)).abs
  have hI₀ := htest W F B A hB hA hW hF hWb hFb
  have hI₁ := htest V G B A hB hA hV hG hVb hGb
  have hID := htest W D (2*B) A (by positivity) hA hW
    (fun b => (hF b).sub (hG b)) hWb hDb
  have hIS : Integrable (S.indicator (fun _ : Fin (n+2) → Plane => E)) ν :=
    (integrable_const E).indicator hS
  have he (X : Fin (n+2) → Plane) :
      |insertion W F c X - insertion V G c X| ≤
        |insertion W D c X| + S.indicator (fun _ => E) X := by
    rw [show insertion W F c X - insertion V G c X =
      insertion W D c X + insertion (W-V) G c X by
      change _ = insertion W (F-G) c X + _
      rw [insertion_sub_tests, insertion_sub_multiplier]
      abel]
    exact (abs_add_le ..).trans (add_le_add_right (hbad X) _)
  change (∫ X, |insertion W F c X - insertion V G c X| ∂ν) ≤ _
  calc
    _ ≤ ∫ X, |insertion W D c X| + S.indicator (fun _ => E) X ∂ν :=
      integral_mono ((hI₀.mono' (hmeasure W F hW hF).aestronglyMeasurable
        (ae_of_all _ fun X => (Real.norm_eq_abs _).le)).sub
        (hI₁.mono' (hmeasure V G hV hG).aestronglyMeasurable
        (ae_of_all _ fun X => (Real.norm_eq_abs _).le))).abs (hID.add hIS) he
    _ = (∫ X, |insertion W D c X| ∂ν) + E * ν.real S := by
      rw [integral_add hID hIS, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm (ν.real S)]
    _ ≤ _ := by
      refine add_le_add (abs_insertion_heatIntegral_le hs hA hW hWb
        (fun b => (hF b).sub (hG b)) hDb c) ?_
      dsimp only [E]
      rw [mul_assoc (insertionConstant n * B * (2*A))]
      exact mul_le_mul_of_nonneg_left hspreal hE

end KPZ.Expansion
