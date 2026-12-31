module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.Gaussian.Coordinates

/-!
# Perturbing the centre in the graph chart (Margins, L1350, L1405)
-/

public section

namespace SigmaModel.Margins

open scoped RealInnerProductSpace

variable {n : ℕ}

private theorem graph_height_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1 / 2) (hb' : b ≤ 1 / 2) :
    |√(1 - a ^ 2) - √(1 - b ^ 2)| ≤ |a - b| := by
  have hna : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hnb : 0 ≤ 1 - b ^ 2 := by nlinarith
  have hsa : (1 / 2 : ℝ) ≤ √(1 - a ^ 2) := by
    rw [Real.le_sqrt (by norm_num) hna]
    nlinarith
  have hsb : (1 / 2 : ℝ) ≤ √(1 - b ^ 2) := by
    rw [Real.le_sqrt (by norm_num) hnb]
    nlinarith
  have hh : |√(1 - a ^ 2) - √(1 - b ^ 2)| *
      (√(1 - a ^ 2) + √(1 - b ^ 2)) = |a - b| * (a + b) := by
    rw [← abs_of_nonneg (show 0 ≤ √(1 - a ^ 2) + √(1 - b ^ 2) by positivity), ← abs_mul,
      ← abs_of_nonneg (show 0 ≤ a + b by positivity), ← abs_mul]
    have hs (x y : ℝ) : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
    rw [hs, Real.sq_sqrt hna, Real.sq_sqrt hnb,
      show (1 - a ^ 2) - (1 - b ^ 2) = -((a - b) * (a + b)) by ring, abs_neg]
  have hlo : (1 : ℝ) ≤ √(1 - a ^ 2) + √(1 - b ^ 2) := by linarith
  refine (le_mul_of_one_le_right (abs_nonneg _) hlo).trans ?_
  rw [hh]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)

private theorem chart_sub_chart {n : ℕ} (e : Sph n) (v w : Amb n)
    (hv : ‖tang (e : Amb n) v‖ ≤ 1 / 2) (hw : ‖tang (e : Amb n) w‖ ≤ 1 / 2) :
    ‖(chartSpin e v : Amb n) - chartSpin e w‖ ≤
      2 * ‖tang (e : Amb n) v - tang (e : Amb n) w‖ := by
  let a := tang (e : Amb n) v
  let b := tang (e : Amb n) w
  have hnorm : ‖(e : Amb n)‖ = 1 := by simp
  have ha : ‖a‖ ≤ 1 := hv.trans (by norm_num)
  have hb : ‖b‖ ≤ 1 := hw.trans (by norm_num)
  change ‖(chartSpin e v : Amb n) - chartSpin e w‖ ≤ 2 * ‖a - b‖
  unfold chartSpin
  rw [dite_eq_left ha, dite_eq_left hb]
  change ‖(√(1 - ‖a‖ ^ 2) • (e : Amb n) + a) -
    (√(1 - ‖b‖ ^ 2) • (e : Amb n) + b)‖ ≤ _
  rw [add_sub_add_comm, ← sub_smul]
  have hd := graph_height_sub_le (norm_nonneg a) (norm_nonneg b) hv hw
  have hn : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := by
    exact abs_norm_sub_norm_le a b
  calc
    _ ≤ ‖(√(1 - ‖a‖ ^ 2) - √(1 - ‖b‖ ^ 2)) • (e : Amb n)‖ + ‖a - b‖ :=
      norm_add_le _ _
    _ ≤ 2 * ‖a - b‖ := by
      rw [norm_smul, hnorm, mul_one, Real.norm_eq_abs, two_mul]
      exact add_le_add_left (hd.trans hn) _

private theorem tang_idem (e : Sph n) (v : Amb n) :
    tang (e : Amb n) (tang (e : Amb n) v) = tang (e : Amb n) v :=
  GaussianCoordinates.tang_eq_self e ⟨_, GaussianCoordinates.tang_mem e v⟩

theorem mu_tangent {𝕜 : Type} [RCLike 𝕜] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (s : StepState n G G') (x : G) :
    tang (X.parent s.V x : Amb n) (X.mu s x) = X.mu s x := by
  classical
  unfold StepOn.mu
  split
  · unfold tangentMean
    rw [← GaussianCoordinates.tang_apply, map_neg, GaussianCoordinates.tang_apply, tang_idem]
  · unfold tang
    simp

private theorem noise_scaling {n : ℕ} {ι : Type} (Z : ι × Fin n → ℝ) (x : ι)
    (e : Sph n) {t g A : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : 0 ≤ g)
    (hZ : ‖tang (e : Amb n) (WithLp.toLp 2 fun i => Z (x, i))‖ ≤ A) :
    ‖g • tang (e : Amb n) (WithLp.toLp 2 fun i => (t • Z) (x, i))‖ ≤ g * A := by
  have he : (WithLp.toLp 2 (fun i => (t • Z) (x, i)) : Amb n) =
      t • WithLp.toLp 2 (fun i => Z (x, i)) := rfl
  rw [he, ← GaussianCoordinates.tang_apply, map_smul, GaussianCoordinates.tang_apply,
    norm_smul, norm_smul, Real.norm_of_nonneg hg, Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) ht').trans hZ) hg

theorem sample_sub_predicted {𝕜 : Type} [RCLike 𝕜] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n)
    (η : Config (X.fixed B m) n) (Z : X.free B m × Fin n → ℝ)
    (x : X.free B m) (t A : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hZ : ‖tang (X.parent V x : Amb n) (WithLp.toLp 2 fun i => Z (x, i))‖ ≤ A)
    (hs : ‖X.mu ⟨B, m, V, X.withFixed B m V η⟩ x‖ + X.eps * A ≤ 1 / 2) :
    ‖(X.sample B m V η (t • Z) x : Amb n) -
      X.predicted ⟨B, m, V, X.withFixed B m V η⟩ x‖ ≤ 2 * (X.eps * A) := by
  classical
  let s : StepState n G G' := ⟨B, m, V, X.withFixed B m V η⟩
  let e := X.parent V x
  let μ := X.mu s x
  let v := X.eps • tang (e : Amb n) (WithLp.toLp 2 fun i => (t • Z) (x, i))
  have heps : 0 ≤ X.eps := by unfold StepData.eps; positivity
  have hv : ‖v‖ ≤ X.eps * A := noise_scaling Z x e ht ht' heps hZ
  have htμ : tang (e : Amb n) μ = μ := mu_tangent X s x
  have htv : tang (e : Amb n) v = v := by
    rw [show tang (e : Amb n) v = X.eps • tang (e : Amb n)
      (tang (e : Amb n) (WithLp.toLp 2 fun i => (t • Z) (x, i))) by
        simp only [v, ← GaussianCoordinates.tang_apply, map_smul], tang_idem]
  have hsum : tang (e : Amb n) (μ + v) = μ + v := by
    rw [← GaussianCoordinates.tang_apply, map_add]
    simp only [GaussianCoordinates.tang_apply, htμ, htv]
  change ‖μ‖ + X.eps * A ≤ 1 / 2 at hs
  have hμ : ‖tang (e : Amb n) μ‖ ≤ 1 / 2 := by
    rw [htμ]
    linarith [(norm_nonneg v).trans hv]
  have hμv : ‖tang (e : Amb n) (μ + v)‖ ≤ 1 / 2 := by
    rw [hsum]
    calc
      ‖μ + v‖ ≤ ‖μ‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖μ‖ + X.eps * A := add_le_add_right hv ‖μ‖
      _ ≤ _ := hs
  unfold StepOn.sample StepOn.predicted
  rw [dite_eq_left x.property]
  change ‖(chartSpin e (μ + v) : Amb n) - chartSpin e μ‖ ≤ _
  refine (chart_sub_chart e (μ + v) μ hμv hμ).trans ?_
  rw [hsum, htμ, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

theorem predicted_parent_le {𝕜 : Type} [RCLike 𝕜] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (x : G) (h : ‖X.mu s x‖ ≤ 1 / 2) :
    ‖(X.predicted s x : Amb n) - X.parent s.V x‖ ≤ 2 * ‖X.mu s x‖ := by
  have h0 : chartSpin (X.parent s.V x) 0 = X.parent s.V x := by
    apply Subtype.ext
    simp [chartSpin, tang]
  have ht := mu_tangent X s x
  have hchart := chart_sub_chart (X.parent s.V x) (X.mu s x) 0
    (by rwa [ht]) (by simp [tang])
  have hz : tang (X.parent s.V x : Amb n) 0 = 0 := by simp [tang]
  simpa only [StepOn.predicted, h0, ht, hz, sub_zero] using hchart

theorem mu_le_of_predicted {𝕜 : Type} [RCLike 𝕜] {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (x : G) (h : ‖(X.predicted s x : Amb n) - X.parent s.V x‖ < 2) :
    ‖X.mu s x‖ ≤ ‖(X.predicted s x : Amb n) - X.parent s.V x‖ := by
  let e := X.parent s.V x
  let v := X.mu s x
  have ht : tang (e : Amb n) v = v := mu_tangent X s x
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hs : ‖v‖ ≤ 1 := by
    by_contra! hl
    change ‖(chartSpin e v : Amb n) - e‖ < 2 at h
    rw [chartSpin, dite_eq_right (by rw [ht]; exact not_le_of_gt hl)] at h
    change ‖-(e : Amb n) - e‖ < 2 at h
    rw [show -(e : Amb n) - e = (-2 : ℝ) • (e : Amb n) by
      rw [show (-2 : ℝ) = -(1+1) by norm_num, neg_smul, add_smul, one_smul]; abel,
      norm_smul, he] at h
    norm_num at h
  change ‖v‖ ≤ ‖(chartSpin e v : Amb n) - e‖
  rw [chartSpin, dite_eq_left (by rwa [ht])]
  change ‖v‖ ≤ ‖√(1 - ‖tang (e : Amb n) v‖ ^ 2) • (e : Amb n) +
    tang (e : Amb n) v - e‖
  rw [ht, show √(1 - ‖v‖ ^ 2) • (e : Amb n) + v - e =
    (√(1 - ‖v‖ ^ 2) - 1) • (e : Amb n) + v by rw [sub_smul, one_smul]; abel]
  have hi := GaussianCoordinates.spin_inner_tangent e
    ⟨tang (e : Amb n) v, GaussianCoordinates.tang_mem e v⟩
  change inner ℝ (e : Amb n) (tang (e : Amb n) v) = 0 at hi
  rw [ht] at hi
  have hsq := norm_add_sq_real ((√(1 - ‖v‖ ^ 2) - 1) • (e : Amb n)) v
  rw [real_inner_smul_left, hi, mul_zero, mul_zero, add_zero] at hsq
  nlinarith [sq_nonneg ‖(√(1 - ‖v‖ ^ 2) - 1) • (e : Amb n)‖, norm_nonneg v,
    norm_nonneg ((√(1 - ‖v‖ ^ 2) - 1) • (e : Amb n) + v)]

end SigmaModel.Margins
