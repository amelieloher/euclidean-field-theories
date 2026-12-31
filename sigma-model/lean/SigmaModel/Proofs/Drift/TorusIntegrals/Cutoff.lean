module

public import SigmaModel.Statements.Drift.Finite
public import SigmaModel.Proofs.Reflection.Neighbour.Local
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Alignment cutoffs for `DriftTorusIntegrals`

Smooth invariant localization near the aligned manifold, as used at L2193–L2199
and L2458–L2463.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.DriftTorus

noncomputable section

variable {X : Type} [Fintype X] {n : ℕ}

/-- Squared counting distance to the value at the pin. -/
@[expose] def pinnedSq (o : X) (q : X → Amb n) : ℝ := ∑ x, ‖q x - q o‖ ^ 2

theorem pinnedSq_nonneg (o : X) (q : X → Amb n) : 0 ≤ pinnedSq o q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem chord_sq_le_pinned (o : X) (q : X → Amb n) (x : X) :
    ‖q x - q o‖ ^ 2 ≤ pinnedSq o q :=
  Finset.single_le_sum (fun y _ => sq_nonneg ‖q y - q o‖) (Finset.mem_univ x)

private theorem chord_sq_triangle (x y z : Amb n) :
    ‖x - z‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖z - y‖ ^ 2) := by
  have h := norm_sub_le (x - y) (z - y)
  rw [sub_sub_sub_cancel_right] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖x-y‖ - ‖z-y‖)])

theorem alignment_le_pinned (o : X) (q : Config X n) :
    driftAlignmentSq q ≤ pinnedSq o fun x => (q x : Amb n) := by
  unfold driftAlignmentSq pinnedSq
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _⟩ (q o)

private theorem pinned_le_chords (o : X) (q : Config X n) (e : Sph n) :
    pinnedSq o (fun x => (q x : Amb n)) ≤
      (2 * (1 + (Fintype.card X : ℝ))) * ∑ x, ‖(q x : Amb n) - (e : Amb n)‖ ^ 2 := by
  let u (x : X) := ‖(q x : Amb n) - (e : Amb n)‖ ^ 2
  change _ ≤ (2 * (1 + (Fintype.card X : ℝ))) * ∑ x, u x
  have ho : u o ≤ ∑ x, u x := Finset.single_le_sum (f := u) (fun x _ => sq_nonneg _)
    (Finset.mem_univ o)
  calc
    pinnedSq o (fun x => (q x : Amb n)) ≤ ∑ x, 2 * (u x + u o) :=
      Finset.sum_le_sum
        (fun x _ => chord_sq_triangle (q x : Amb n) (e : Amb n) (q o : Amb n))
    _ = 2 * ((∑ x, u x) + (Fintype.card X : ℝ) * u o) := by
      have hsum : (∑ x, (u x + u o)) = (∑ x, u x) + (Fintype.card X : ℝ) * u o := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact (Finset.mul_sum Finset.univ (fun x => u x + u o) 2).symm.trans
        (congrArg (2 * ·) hsum)
    _ ≤ 2 * ((∑ x, u x) + (Fintype.card X : ℝ) * ∑ x, u x) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg _)) _) (by norm_num)
    _ = _ := by rw [mul_assoc, add_mul, one_mul]

theorem pinned_le_alignment (o : X) (q : Config X n) :
    pinnedSq o (fun x => (q x : Amb n)) ≤
      (2 * (1 + (Fintype.card X : ℝ))) * driftAlignmentSq q := by
  let B : ℝ := 2 * (1 + (Fintype.card X : ℝ))
  have hc : 0 < B := by dsimp [B]; positivity
  let : Nonempty (Sph n) := ⟨q o⟩
  apply (div_le_iff₀' hc).mp
  unfold driftAlignmentSq
  exact le_ciInf fun e => (div_le_iff₀' hc).mpr (pinned_le_chords o q e)

/-- An invariant smooth cutoff, equal to one for pin distance squared at most half its radius. -/
@[expose] def localCutoff (o : X) (δ : ℝ) (q : X → Amb n) : ℝ :=
  Real.smoothTransition (2 - 2 * pinnedSq o q / δ)

theorem localCutoff_smooth (o : X) (δ : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (localCutoff (n := n) o δ) := by
  unfold localCutoff
  apply Real.smoothTransition.contDiff.comp
  unfold pinnedSq
  have h (x : X) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : X → Amb n => ‖q x - q o‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (by fun_prop)
  exact contDiff_const.sub
    ((contDiff_const.mul (ContDiff.sum (s := Finset.univ) (fun x _ => h x))).div_const δ)

theorem localCutoff_mem (o : X) (δ : ℝ) (q : X → Amb n) :
    0 ≤ localCutoff o δ q ∧ localCutoff o δ q ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem localCutoff_one (o : X) {δ : ℝ} (hδ : 0 < δ) (q : X → Amb n)
    (hq : pinnedSq o q ≤ δ / 2) : localCutoff o δ q = 1 := by
  unfold localCutoff
  apply Real.smoothTransition.one_of_one_le
  have h := (div_le_iff₀ hδ).mpr (show 2 * pinnedSq o q ≤ 1 * δ by linarith)
  linarith

theorem pinned_lt_of_localCutoff_ne_zero (o : X) {δ : ℝ} (hδ : 0 < δ) (q : X → Amb n)
    (hq : localCutoff o δ q ≠ 0) : pinnedSq o q < δ := by
  by_contra! hn
  apply hq
  unfold localCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have h := (le_div_iff₀ hδ).mpr (show 2 * δ ≤ 2 * pinnedSq o q by linarith)
  linarith

theorem cutoff_exists_of_pinned {U : Config X n → ℝ → ℝ} (o : X)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hU : ∀ q : Config X n, pinnedSq o (fun x => (q x : Amb n)) < δ →
      c * pinnedSq o (fun x => (q x : Amb n)) ≤ U q 0) :
    ∃ χ, IsDriftCutoff U χ := by
  let χ : Config X n → ℝ := fun q => localCutoff o δ (fun x => (q x : Amb n))
  refine ⟨χ, ⟨_, localCutoff_smooth o δ, fun _ => rfl⟩, fun q => localCutoff_mem o δ _,
    ?_, ?_, c, hc, ?_⟩
  · intro g q
    simp only [χ, localCutoff, pinnedSq, rotConfig, rotSpin, ← map_sub, g.norm_map]
  · let B := 2 * (1 + (Fintype.card X : ℝ))
    have hB : 0 < B := by dsimp [B]; positivity
    refine ⟨δ / 2 / B, by positivity, fun q hq => localCutoff_one o hδ _ ?_⟩
    exact (pinned_le_alignment o q).trans (by
      have h := (lt_div_iff₀ hB).mp hq
      exact mul_comm B (driftAlignmentSq q) ▸ h.le)
  · intro q hq
    exact (mul_le_mul_of_nonneg_left (alignment_le_pinned o q) hc.le).trans
      (hU q (pinned_lt_of_localCutoff_ne_zero o hδ _ hq))

theorem cutoff_continuous {U : Config X n → ℝ → ℝ} {χ : Config X n → ℝ}
    (hχ : IsDriftCutoff U χ) : Continuous χ := by
  obtain ⟨f, hf, he⟩ := hχ.1
  exact (hf.continuous.comp (continuous_pi fun x =>
    continuous_subtype_val.comp (continuous_apply x))).congr (fun q => (he q).symm)

theorem partition_integrable_pos {U : Config X n → ℝ → ℝ} {χ : Config X n → ℝ}
    (hn : 0 < n) (e : Sph n) (hU : ∀ t, Continuous (fun q => U q t))
    (hχ : IsDriftCutoff U χ) (t : ℝ) :
    Integrable (driftPartitionWeight U χ t) (productUnif X n) ∧
      0 < driftPartition U χ t := by
  let := isProbabilityMeasure_sphUnif hn
  let := ReflectionNeighbour.sphUnif_openPos hn
  let : IsProbabilityMeasure (productUnif X n) := by unfold productUnif; infer_instance
  let : (productUnif X n).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  have hc : Continuous (driftPartitionWeight U χ t) :=
    (cutoff_continuous hχ).mul (((hU t).neg.div_const t).rexp)
  have hi := hc.integrable_of_hasCompactSupport (μ := productUnif X n)
    (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, integral_pos_of_integrable_nonneg_nonzero (x := fun _ => e) hc hi
    (fun q => mul_nonneg (hχ.2.1 q).1 (Real.exp_pos _).le) ?_⟩
  obtain ⟨r, hr, h₁⟩ := hχ.2.2.2.1
  have hz : driftAlignmentSq (fun _ : X => e) ≤ 0 := by
    by_cases hx : Nonempty X
    · obtain ⟨o⟩ := hx
      simpa [pinnedSq] using alignment_le_pinned o (fun _ => e)
    · let : IsEmpty X := not_nonempty_iff.mp hx
      simp [driftAlignmentSq]
  simp [driftPartitionWeight, h₁ _ (hz.trans_lt hr), Real.exp_ne_zero]

theorem continuous_localizedWeight {U : Config X n → ℝ → ℝ} {χ : Config X n → ℝ}
    (hχ : IsDriftCutoff U χ) (o : X) (δ t : ℝ) (hU : Continuous (fun q => U q t)) :
    Continuous (driftPartitionWeight U
      (fun q => χ q * localCutoff o δ (fun x => (q x : Amb n))) t) := by
  have hb : Continuous (fun q : Config X n => localCutoff o δ (fun x => (q x : Amb n))) :=
    (localCutoff_smooth (n := n) o δ).continuous.comp
    (continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x))
  exact ((cutoff_continuous hχ).mul hb).mul ((hU.neg.div_const t).rexp)

theorem cutoff_pinned_energy {U : Config X n → ℝ → ℝ} {χ : Config X n → ℝ}
    (hχ : IsDriftCutoff U χ) (o : X) :
    ∃ c : ℝ, 0 < c ∧ ∀ q, χ q ≠ 0 →
      c * pinnedSq o (fun x => (q x : Amb n)) ≤ U q 0 := by
  obtain ⟨c, hc, he⟩ := hχ.2.2.2.2
  let B : ℝ := 2 * (1 + (Fintype.card X : ℝ))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨c / B, div_pos hc hB, fun q hq => ?_⟩
  have h := mul_le_mul_of_nonneg_left (pinned_le_alignment o q) (div_nonneg hc.le hB.le)
  change c / B * pinnedSq o (fun x => (q x : Amb n)) ≤ c / B * (B * driftAlignmentSq q) at h
  refine (h.trans_eq ?_).trans (he q hq)
  field_simp

theorem partition_cutoff_tail {U : Config X n → ℝ → ℝ} {χ : Config X n → ℝ}
    (hn : 0 < n) (o : X) {δ c B t : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (ht : 0 < t) (htc : t * B ≤ c / 2)
    (hU : Continuous (fun q => U q t)) (hχ : IsDriftCutoff U χ)
    (hU₀ : ∀ q, χ q ≠ 0 → c * pinnedSq o (fun x => (q x : Amb n)) ≤ U q 0)
    (hUt : ∀ q, |U q t - U q 0| ≤ B * t * pinnedSq o (fun x => (q x : Amb n))) :
    |driftPartition U χ t - driftPartition U
      (fun q => χ q * localCutoff o δ (fun x => (q x : Amb n))) t| ≤
        Real.exp (-(c * δ / 4) / t) := by
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure (productUnif X n) := by unfold productUnif; infer_instance
  let w := driftPartitionWeight U χ t
  let w₀ := driftPartitionWeight U (fun q => χ q * localCutoff o δ (fun x => (q x : Amb n))) t
  have hw : Continuous w :=
    (cutoff_continuous hχ).mul ((hU.neg.div_const t).rexp)
  have hw₀ : Continuous w₀ := continuous_localizedWeight hχ o δ t hU
  have hi := hw.integrable_of_hasCompactSupport (μ := productUnif X n)
    (HasCompactSupport.of_compactSpace _)
  have hi₀ := hw₀.integrable_of_hasCompactSupport (μ := productUnif X n)
    (HasCompactSupport.of_compactSpace _)
  change |(∫ q, w q ∂productUnif X n) - (∫ q, w₀ q ∂productUnif X n)| ≤ _
  rw [← integral_sub hi hi₀, ← Real.norm_eq_abs]
  have hb : Integrable (fun _ : Config X n => Real.exp (-(c * δ / 4) / t))
      (productUnif X n) := integrable_const _
  refine (norm_integral_le_of_norm_le hb (Filter.Eventually.of_forall
    (fun q => ?_))).trans_eq (by simp [Measure.real])
  let D := pinnedSq o (fun x => (q x : Amb n))
  let χ₀ := localCutoff o δ (fun x => (q x : Amb n))
  have hm := localCutoff_mem o δ (fun x => (q x : Amb n))
  have hχm := hχ.2.1 q
  have he : w q - w₀ q = (χ q * (1 - χ₀)) * Real.exp (-U q t / t) := by
    dsimp [w, w₀, driftPartitionWeight, χ₀]
    ring
  rw [he, Real.norm_of_nonneg (mul_nonneg
    (mul_nonneg hχm.1 (sub_nonneg.mpr hm.2)) (Real.exp_pos _).le)]
  by_cases hq : χ q = 0
  · rw [hq, zero_mul, zero_mul]
    positivity
  by_cases hD : D ≤ δ / 2
  · rw [localCutoff_one o hδ _ hD, sub_self, mul_zero, zero_mul]
    positivity
  have hD₀ := pinnedSq_nonneg o (fun x => (q x : Amb n))
  have h := (abs_le.mp (hUt q)).1
  have hlow : c * δ / 4 ≤ U q t := by
    nlinarith only [h, hU₀ q hq, mul_le_mul_of_nonneg_right htc hD₀,
      mul_le_mul_of_nonneg_left (le_of_not_ge hD) hc.le]
  have hwle : χ q * (1 - χ₀) ≤ 1 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr hm.2) hχm.2).trans (sub_le_self _ hm.1)
  exact (mul_le_of_le_one_left (Real.exp_pos _).le hwle).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hlow) ht.le))

end

end SigmaModel.DriftTorus
