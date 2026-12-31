module

public import SigmaModel.Proofs.Exp.FarPrediction.PredictorRow
public import SigmaModel.Proofs.Exp.CentreMean.Proof

/-! Smoothness on the principal graph chart for `FarPrediction` (L1328–L1336, L1395). -/

public section

namespace SigmaModel.FarPrediction

open ExpCentreMean
open scoped Topology

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem mean_smooth {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') {x : G} (hx : x ∈ X.free s.B s.m)
    {m : ℕ} (A : Fin m → G' → Skew n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => X.mu {s with V := rotateSpins A z s.V} x) := by
  classical
  simp only [StepOn.mu, hx, dite_true, tangentMean, StepOn.matD, StepOn.matC]
  apply ContDiff.neg
  apply tang_smooth (rotatedSpin_smooth A s.V _)
  let E := X.free s.B s.m
  let R := X.rows s.B s.m
  let f (y : E) (z : Fin m → ℝ) := tang (X.parent (rotateSpins A z s.V) y : Amb n)
    (∑ h : R, X.rowK h y • X.affine {s with V := rotateSpins A z s.V} h)
  have hf (y : E) : ContDiff ℝ (⊤ : ℕ∞) (f y) := by
    apply tang_smooth (rotatedSpin_smooth A s.V _)
    exact ContDiff.sum (s := Finset.univ) (f := fun (h : R) z =>
      X.rowK h y • X.affine {s with V := rotateSpins A z s.V} h)
      (fun h _ => (affine_smooth X s A hg hc h.property).const_smul _)
  exact ContDiff.sum (s := Finset.univ) (f := fun (y : E) z => X.covK s.B s.m x y • f y z)
    (fun y _ => (hf y).const_smul _)

omit [AddCommGroup G] [AddCommGroup G'] in
theorem rotate_zero {m : ℕ} (A : Fin m → G' → Skew n) :
    rotateSpins A 0 s.V = s.V := by
  funext Y
  apply Subtype.ext
  exact rotatedSpin_zero A s.V Y

theorem mean_tangent (x : G) :
    inner ℝ (X.parent s.V x : Amb n) (X.mu s x) = 0 := by
  classical
  unfold StepOn.mu
  split_ifs
  · simp only [tangentMean, inner_neg_right, tang, inner_sub_right, inner_smul_right]
    simp
  · exact inner_zero_right _

theorem predicted_smooth {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') {x : G} (hx : x ∈ X.free s.B s.m)
    (hsmall : ‖X.mu s x‖ < 1) {m : ℕ} (A : Fin m → G' → Skew n) :
    ContDiffAt ℝ 8 (fun z => (X.predicted {s with V := rotateSpins A z s.V} x : Amb n)) 0 := by
  let p (z : Fin m → ℝ) := X.parent (rotateSpins A z s.V) x
  let μ (z : Fin m → ℝ) := X.mu {s with V := rotateSpins A z s.V} x
  have hp : ContDiff ℝ 8 (fun z => (p z : Amb n)) :=
    (rotatedSpin_smooth A s.V _).of_le (by simp)
  have hμ : ContDiff ℝ 8 μ := (mean_smooth X s hg hc hx A).of_le (by simp)
  have hμ₀ : μ 0 = X.mu s x := by simp only [μ, rotate_zero s A]
  have ht (z : Fin m → ℝ) : tang (p z : Amb n) (μ z) = μ z := by
    change tang (X.parent (rotateSpins A z s.V) x : Amb n)
      (X.mu {s with V := rotateSpins A z s.V} x) = _
    simp [tang, μ, mean_tangent X {s with V := rotateSpins A z s.V} x]
  have hlt : ‖μ 0‖ < 1 := by rw [hμ₀]; exact hsmall
  have hev : ∀ᶠ z in 𝓝 0, ‖μ z‖ < 1 :=
    hμ.continuous.continuousAt.norm.eventually_lt continuousAt_const hlt
  have hsq : ContDiff ℝ 8 (fun z => inner ℝ (μ z) (μ z)) := ContDiff.inner ℝ hμ hμ
  have hs : ContDiffAt ℝ 8 (fun z => √(1 - inner ℝ (μ z) (μ z))) 0 := by
    apply (contDiffAt_const.sub hsq.contDiffAt).sqrt
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (μ 0)]
  have h := (hs.smul hp.contDiffAt).add hμ.contDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [hev] with z hz
  have hb : ‖tang (p z : Amb n) (μ z)‖ ≤ 1 := by simpa [ht] using hz.le
  change (chartSpin (p z) (μ z) : Amb n) = _
  rw [chartSpin, dite_eq_left hb]
  change √(1 - ‖tang (p z : Amb n) (μ z)‖ ^ 2) • (p z : Amb n) +
    tang (p z : Amb n) (μ z) = _
  change √(1 - ‖tang (p z : Amb n) (μ z)‖ ^ 2) • (p z : Amb n) +
    tang (p z : Amb n) (μ z) = √(1 - inner ℝ (μ z) (μ z)) • (p z : Amb n) + μ z
  rw [ht, real_inner_self_eq_norm_sq]

end SigmaModel.FarPrediction
