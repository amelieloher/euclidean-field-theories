module

public import SigmaModel.Proofs.Mob.TrialGradient.Moments
public import SigmaModel.Proofs.Mob.TrialGradient.Profile
public import SigmaModel.Proofs.Model.Literal.MeanSpinNonzero
public import SigmaModel.Proofs.Mass.MeanChord.Geometry

/-! Averaged direction comparison for l.mob.trials/ii, L5533.
The identity of nested microscopic averages at L5261 also gives the needed
averaged chord estimate without a comparison of every cell to a common history. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace SigmaModel.MobTrialGradientProof

noncomputable section

theorem meanDir_norm_le {ι : Type*} {n : ℕ} (q : Config ι n) (Q : Finset ι) :
    ‖meanDir q Q‖ ≤ 1 := by
  rw [meanDir, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

theorem measurable_mobMean {ι : Type*} {n : ℕ} (s : ℝ) (Q : Finset ι) :
    Measurable (fun q : Config ι n => mobMean s Q q) := by
  have hm : Measurable (fun q : Config ι n => ∑ x ∈ Q, (q x : Amb n)) :=
    Finset.measurable_sum _ fun x _ => continuous_subtype_val.measurable.comp
      (measurable_pi_apply x)
  exact (measurable_const (a := (s * Q.card)⁻¹)).smul hm

theorem nested_mean {R n s d : ℕ} (a : Site R R) (hs : 0 < s) (hd : 0 < d)
    (hR : s*d ≤ R) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (q : Config (Site R R) n) :
    average (fun o : MobOffset d => mobMean u (square (cellCorner (s := s) a o) s) q) =
      (v/u) • mobMean v (square a (s*d)) q := by
  classical
  have hsR : s ≤ R := (Nat.le_mul_of_pos_right s hd).trans hR
  simp only [average, mobMean, CostTuples.square_card _ hsR, CostTuples.square_card _ hR,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [← Finset.smul_sum, smul_smul, smul_smul]
  have hsum (o : MobOffset d) :
      ∑ x ∈ square (cellCorner (s := s) a o) s, (q x : Amb n) =
        ∑ x : MobOffset s, (q (mobSite (cellCorner (s := s) a o) x) : Amb n) := by
    rw [← Finset.sum_attach _ (fun x => (q x : Amb n)), ← Finset.univ_eq_attach,
      ← (CostTuples.squareEquiv (cellCorner (s := s) a o) hsR).sum_comp]
    rfl
  simp_rw [hsum]
  rw [← cell_sum a hs hd hR (fun x => (q x : Amb n))]
  congr 1
  field_simp

theorem average_sub {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : I → E) : average (fun i => u i - v i) = average u - average v := by
  simp [average, Finset.sum_sub_distrib, smul_sub]

/-- The mean error, the parent radial error and the amplitude ratio control the
chords after averaging over the fine cells. -/
theorem nested_chord_moment {Ω I E : Type} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ≥0} (hp : 1 ≤ p)
    (u x : I → Ω → E) (v z : Ω → E) {R M : ℝ}
    (hR : 0 ≤ R) (hR₁ : R ≤ 1) (hM : 0 ≤ M)
    (hu : ∀ i q, ‖u i q‖ ≤ 1) (hv : ∀ q, ‖v q‖ ≤ 1)
    (hunit : ∀ᵐ q ∂μ, ‖v q‖ = 1)
    (hum : ∀ i, StronglyMeasurable (u i)) (hvm : StronglyMeasurable v)
    (hnest : ∀ q, average (fun i => x i q) = R • z q)
    (hx : ∀ i, SpinLpLe μ p (u i - x i) M)
    (hz : SpinLpLe μ p (z - v) M) (hr : |R-1| ≤ M) :
    SpinLpLe μ p (fun q => average fun i => ‖u i q - v q‖) (Real.sqrt (6*M)) := by
  have hA := average_moment hp (fun i => u i - x i) hM hx
  have hz' : SpinLpLe μ p (R • (z-v)) M :=
    (hz.smul R).mono (by rw [abs_of_nonneg hR]; nlinarith)
  have hv' : SpinLpLe μ p v 1 := SpinLpLe.uniform hvm hv
  have hr' : SpinLpLe μ p ((R-1) • v) M :=
    (hv'.smul (R-1)).mono (by simpa using hr)
  have h := (hA.add hp hz' hM hM).add hp hr' (by positivity) hM
  have he : (fun q => average (fun i => u i q) - v q) =
      (fun q => average (fun i => (u i - x i) q)) + R • (z-v) + (R-1) • v := by
    funext q
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, average_sub, hnest, smul_sub,
      sub_smul, one_smul]
    abel
  rw [← he] at h
  have hh : SpinLpLe μ p (fun q => average (fun i => u i q) - v q) (3*M) :=
    h.mono (by ring_nf; exact le_rfl)
  simpa only [show 2*(3*M) = 6*M by ring] using
    average_chord_moment u v hum hvm hu hunit (by positivity : 0 ≤ 3*M) hh

/-- Fine-cell and parent neighbouring directions can be compared in the averaged norm. -/
theorem neighbour_chord_moment {Ω I E : Type} [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] {μ : Measure Ω} {p : ℝ≥0} (hp : 1 ≤ p)
    (u w : I → Ω → E) (v e : Ω → E) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ i, StronglyMeasurable (w i)) (he : StronglyMeasurable e)
    (h₁ : ∀ i, SpinLpLe μ p (w i - u i) A)
    (h₂ : SpinLpLe μ p (fun q => average fun i => ‖u i q - v q‖) B)
    (h₃ : SpinLpLe μ p (v - e) A) :
    SpinLpLe μ p (fun q => average fun i => ‖w i q - e q‖) (2*A+B) := by
  let f (q : Ω) := average fun i => ‖w i q - e q‖
  let g (q : Ω) := average fun i => ‖w i q - u i q‖
  have hf : StronglyMeasurable f := by
    have h := (Finset.stronglyMeasurable_sum (s := Finset.univ)
      (fun i _ => ((hw i).sub he).norm)).const_smul ((Fintype.card I : ℝ)⁻¹)
    convert h using 1
    funext q
    simp [f, average, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply]
  have hg : SpinLpLe μ p g A := average_moment hp _ hA (fun i => (h₁ i).norm)
  have htotal := (hg.add hp h₂ hA hB).add hp h₃.norm (by positivity) hA
  have hpoint (q : Ω) : ‖f q‖ ≤
      ‖(g + (fun q => average fun i => ‖u i q-v q‖) + (fun q => ‖v q-e q‖)) q‖ := by
    have hnon (z : I → ℝ) (hz : ∀ i, 0 ≤ z i) : 0 ≤ average z :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => hz i)
    simp only [f, g, Pi.add_apply]
    rw [Real.norm_of_nonneg (hnon _ fun _ => norm_nonneg _),
      Real.norm_of_nonneg (add_nonneg (add_nonneg
        (hnon _ fun _ => norm_nonneg _) (hnon _ fun _ => norm_nonneg _)) (norm_nonneg _))]
    unfold average
    simp only [smul_eq_mul]
    have hN : 0 < (Fintype.card I : ℝ) := by positivity
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      show ‖w i q-e q‖ ≤ ‖w i q-u i q‖ + ‖u i q-v q‖ + ‖v q-e q‖ by
        have h1 := dist_triangle (w i q) (u i q) (e q)
        have h2 := dist_triangle (u i q) (v q) (e q)
        simp only [dist_eq_norm] at h1 h2
        linarith)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
    rw [mul_add, mul_add, ← mul_assoc _ (Fintype.card I : ℝ),
      inv_mul_cancel₀ hN.ne', one_mul] at h
    exact h
  exact (htotal.of_pointwise hf hpoint).mono (by linarith)

end

end SigmaModel.MobTrialGradientProof
