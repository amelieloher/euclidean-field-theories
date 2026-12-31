module

public import SigmaModel.Statements.Exp.Prediction
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Values used in CentreChords (L1347–L1348, L1395–L1405)

Read the zeroth derivative of the comparison, recover the tangent centre from the chart,
and take the weighted average of the predicted spins.
-/

public section

namespace SigmaModel.CentreChords

theorem comparison_value {G : Type} [AddCommGroup G] {n r : ℕ} {T : Periods G}
    {o : G} {u b : ℝ} {f : Config G n → Amb n} {V : Config G n}
    (h : PolynomialJetAt T o r u f V b) : ‖f V‖ ≤ b := by
  let A : Fin 0 → G → Skew n := fun i => i.elim0
  have hV (t : Fin 0 → ℝ) : rotateSpins A t V = V := by
    funext x
    apply Subtype.ext
    simp [rotateSpins, skewRot]
  have hf : (fun t => f (rotateSpins A t V)) = fun _ => f V :=
    funext fun t => congrArg f (hV t)
  simpa only [hf, iteratedFDeriv_zero_apply] using
    h.2.1 0 (Nat.zero_le r) A (fun i => i.elim0)

private theorem tang_inner_zero {n : ℕ} (e : Sph n) (v : Amb n) :
    inner ℝ (e : Amb n) (tang (e : Amb n) v) = 0 := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  simp [tang, inner_sub_right, inner_smul_right, he]

private theorem mu_inner_zero {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (x : G) : inner ℝ (X.parent s.V x : Amb n) (X.mu s x) = 0 := by
  classical
  unfold StepOn.mu
  split_ifs
  · simp only [tangentMean, inner_neg_right, tang_inner_zero, neg_zero]
  · exact inner_zero_right _

theorem mu_norm_le_of_chord {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (x : G) (h : ‖(X.predicted s x : Amb n) - X.parent s.V x‖ < 2) :
    ‖X.mu s x‖ ≤ ‖(X.predicted s x : Amb n) - X.parent s.V x‖ := by
  let e := X.parent s.V x
  let v := X.mu s x
  have hi : inner ℝ (e : Amb n) v = 0 := mu_inner_zero X s x
  have hv : tang (e : Amb n) v = v := by simp [tang, hi]
  have he : ‖(e : Amb n)‖ = 1 := by simp
  have hs : ‖v‖ ≤ 1 := by
    by_contra! hl
    have hq : X.predicted s x = -e := by
      change chartSpin e v = -e
      rw [chartSpin, dite_eq_right (by simpa [hv] using hl)]
    rw [hq] at h
    change ‖-(e : Amb n) - (e : Amb n)‖ < 2 at h
    rw [show -(e : Amb n) - (e : Amb n) = (-2 : ℝ) • (e : Amb n) by
      rw [show (-2 : ℝ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul]
      abel, norm_smul, he] at h
    norm_num at h
  have hq : (X.predicted s x : Amb n) = √(1 - ‖v‖ ^ 2) • (e : Amb n) + v := by
    change (chartSpin e v : Amb n) = _
    simp only [chartSpin, dite_eq_left (by simpa [hv] using hs), Subtype.coe_mk, hv]
  rw [hq, show √(1 - ‖v‖ ^ 2) • (e : Amb n) + v - (e : Amb n) =
      (√(1 - ‖v‖ ^ 2) - 1) • (e : Amb n) + v by rw [sub_smul, one_smul]; abel]
  change ‖v‖ ≤ _
  have hsq := norm_add_sq_real ((√(1 - ‖v‖ ^ 2) - 1) • (e : Amb n)) v
  rw [real_inner_smul_left, hi] at hsq
  nlinarith [sq_nonneg ‖(√(1 - ‖v‖ ^ 2) - 1) • (e : Amb n)‖, norm_nonneg v,
    norm_nonneg ((√(1 - ‖v‖ ^ 2) - 1) • (e : Amb n) + v)]

theorem mean_chord_le {n : ℕ} {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (v : Amb n) (f : Lattice → Amb n) (b : ℝ) (h : ∀ k ∈ g.block, ‖v - f k‖ ≤ b) :
    ‖v - g.mean f‖ ≤ b := by
  have he : v - g.mean f = ∑ k ∈ g.block, g.weight k • (v - f k) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, FreeStep.weight_sum hg,
      one_smul, StepGrid.mean]
  rw [he]
  calc
    _ ≤ ∑ k ∈ g.block, ‖g.weight k • (v - f k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ g.block, g.weight k * b := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [norm_smul, Real.norm_of_nonneg (FreeStep.weight_nonneg hg k)]
      exact mul_le_mul_of_nonneg_left (h k hk) (FreeStep.weight_nonneg hg k)
    _ = b := by rw [← Finset.sum_mul, FreeStep.weight_sum hg, one_mul]

end SigmaModel.CentreChords
