module

public import SigmaModel.Proofs.Moves.SpinTrace.Calculus
public import SigmaModel.Proofs.Replace.Boundary.PenaltyScalar
public import SigmaModel.Proofs.Compact.Profiles.Growth

/-! Penalty trace bound in CompactSpinTrace, P2:L1576–1584. -/

public section

namespace SigmaModel.MoveSpinTrace
open Compact CompactProfiles Replace

noncomputable section

private theorem penalty_comp_eq {X : Type*} {n : ℕ} (d : Tests) (x y : X) :
    (fun q : Config X n => d.B d.δ ‖(q x : Amb n) - (q y : Amb n)‖) =
      fun q => penaltyPrimitive d (pairEnergy x y q) := by
  funext q
  rw [penaltyPrimitive_eq, pairEnergy_chord]

private theorem penalty_second (d : Tests) (s : ℝ) :
    deriv (deriv (penaltyPrimitive d)) s =
      deriv (growth (fun v => 1 - d.penProfile.f v)) (s / d.δ) / d.δ := by
  rw [penaltyPrimitive_deriv]
  have h := ((growth_smooth d.penProfile).differentiable (by simp)
    (s / d.δ)).hasDerivAt
  simpa [div_eq_mul_inv] using
    ((h.comp s ((hasDerivAt_id s).div_const d.δ)).sub_const 1).deriv

private theorem penalty_coefficients (d : Tests) (hδ : 0 < d.δ) {s : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) :
    let w := growth (fun v => 1 - d.penProfile.f v) (s / d.δ)
    let h := deriv (deriv (penaltyPrimitive d)) s
    1 ≤ w ∧ w ≤ growth (fun v => 1 - d.penProfile.f v) (2 / d.δ) ∧
      0 ≤ h ∧ s * h ≤ w / 4 := by
  dsimp only
  rw [penalty_second]
  have hu := div_nonneg hs hδ.le
  have hd := growth_deriv_bounds d.penProfile hu
  refine ⟨growth_ge_one _ hu, growth_monotone _ hu (show 2 / d.δ ∈ Set.Ici (0 : ℝ) from by
    exact div_nonneg (by norm_num) hδ.le)
    (div_le_div_of_nonneg_right hs2 hδ.le), ?_, ?_⟩
  · rw [growth_deriv]
    exact div_nonneg (mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr
        (d.penProfile.bounds _).2) hu))) hδ.le
  · rw [show s * (deriv (growth (fun v => 1 - d.penProfile.f v)) (s / d.δ) / d.δ) =
      s / d.δ * deriv (growth (fun v => 1 - d.penProfile.f v)) (s / d.δ) by ring]
    exact hd.2

/-- The scalar trace estimate in P2:L1576–1582, in terms of the squared chord. -/
private theorem penalty_algebra {N s g u w h M : ℝ} (hN : 4 ≤ N)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hu : 0 ≤ u)
    (hw : 1 ≤ w) (hwM : w ≤ M) (hh : 0 ≤ h) (hhs : s * h ≤ w / 4) :
    (w - 1) * ((N - 1) * (1 - s) * g ^ 2 - 2 * u * s * (N - 3 + s)) +
        h * (s * (2 - s) * (g ^ 2 + 2 * u * s)) ≤
      (N + 1) * M * g ^ 2 + 2 * (N - 1) * u * s := by
  have hg : 0 ≤ g ^ 2 := sq_nonneg _
  have hA : (N - 1) * (1 - s) * g ^ 2 ≤ (N - 1) * g ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ N - 1 by linarith) hs) hg]
  have hC : h * (s * (2 - s)) ≤ w / 2 := by
    nlinarith [mul_nonneg hh (sq_nonneg s)]
  have hD : w * (N - 3 + s) ≥ w / 2 := by
    nlinarith [mul_nonneg (show 0 ≤ w by linarith)
      (show 0 ≤ N - 3 + s - 1 / 2 by linarith)]
  have hE : 2 * u * s * (N - 3 + s) ≤ 2 * (N - 1) * u * s := by
    nlinarith [mul_nonneg (mul_nonneg hu hs) (show 0 ≤ 2 - s by linarith)]
  have hneg : 2 * u * s * (h * (s * (2 - s)) - w * (N - 3 + s)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hgrow' : h * (s * (2 - s)) * g ^ 2 ≤ w / 2 * g ^ 2 :=
    mul_le_mul_of_nonneg_right hC hg
  have hdif : (w - 1) * ((N - 1) * (1 - s) * g ^ 2) ≤
      (w - 1) * ((N - 1) * g ^ 2) :=
    mul_le_mul_of_nonneg_left hA (by linarith)
  have hmain : (w - 1) * ((N - 1) * g ^ 2) + w / 2 * g ^ 2 ≤
      (N + 1) * M * g ^ 2 := by
    have hcoeff : (w - 1) * (N - 1) + w / 2 ≤ (N + 1) * M := by
      nlinarith [mul_nonneg (show 0 ≤ N - 1 by linarith) (sub_nonneg.mpr hwM)]
    convert mul_le_mul_of_nonneg_right hcoeff hg using 1
    ring
  nlinarith

variable {R n : ℕ} [NeZero R]

theorem penalty_curve_smooth (d : Tests) (η : Site R R → ℝ)
    (q : Config (Site R R) n) (z : Sph n) :
    ContDiffAt ℝ 2 (curve η (d.V) q z) 0 := by
  unfold Tests.V
  apply curve_comp_smooth (F := fun r => d.ζ * r)
  · apply curve_sum_smooth
    intro e _
    simp only [chord]
    rw [penalty_comp_eq]
    exact curve_comp_smooth η q z _ _ (pair_smooth η q z e.1 e.tip)
      ((penaltyPrimitive_smooth d).contDiffAt.of_le (by decide))
  · fun_prop

theorem penalty_trace_bound (hp : CompactPairTrace.Stmt) (hn : 4 ≤ n)
    (d : Tests) (hd : d.Valid) (η : Site R R → ℝ) (q : Config (Site R R) n)
    (hη : ∀ x, 0 ≤ η x) :
    flowTrace η d.V q ≤
      d.ζ * ((n + 1 : ℝ) * growth (fun v => 1 - d.penProfile.f v) (2 / d.δ) *
        dirichlet η + (n - 1 : ℝ) * cutoffPower η q) := by
  have hδ : 0 < d.δ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hδ, _⟩ := hd
    exact hδ
  have hζ : 0 ≤ d.ζ := hd.2.2.1.le
  let P : Config (Site R R) n → ℝ := fun v => ∑ e : Bond R, d.B d.δ (chord v e)
  have hsmooth (e : Bond R) (z : Sph n) : ContDiffAt ℝ 2
      (curve η (fun v => d.B d.δ (chord v e)) q z) 0 := by
    simp only [chord]
    rw [penalty_comp_eq]
    exact curve_comp_smooth η q z _ _ (pair_smooth η q z e.1 e.tip)
      ((penaltyPrimitive_smooth d).contDiffAt.of_le (by decide))
  have hscale := trace_comp P (fun r => d.ζ * r) η q
    (fun z => curve_sum_smooth _ _ _ _ _ fun e _ => hsmooth e z) (by fun_prop)
  have hder : deriv (fun r : ℝ => d.ζ * r) = fun _ => d.ζ := by
    funext r
    simp
  rw [hder] at hscale
  simp at hscale
  change flowTrace η (fun v => d.ζ * P v) q ≤ _
  rw [hscale]
  rw [show flowTrace η P q = _ from trace_sum Finset.univ _ η q
    (fun e _ z => hsmooth e z)]
  apply mul_le_mul_of_nonneg_left _ hζ
  unfold dirichlet cutoffPower
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  simp only [chord]
  rw [penalty_comp_eq, trace_comp _ _ _ _ (fun z => pair_smooth η q z e.1 e.tip)
    ((penaltyPrimitive_smooth d).contDiffAt.of_le (by decide))]
  nth_rw 1 [penaltyPrimitive_deriv]
  obtain ⟨ht, hg⟩ := pair_trace hp (by omega : 3 ≤ n) η q e.1 e.tip
  rw [ht, hg]
  let s := pairEnergy e.1 e.tip q
  have hsq : ‖(q e.1 : Amb n) - (q e.tip : Amb n)‖ ^ 2 = 2 * s := by
    have := pairEnergy_chord q e.1 e.tip
    linarith
  rw [hsq, show (η e.tip - η e.1)^2 = (η e.1 - η e.tip)^2 by ring]
  obtain ⟨hs, hs2⟩ := pairEnergy_bounds q e.1 e.tip
  obtain ⟨hw, hwM, hh, hhs⟩ := penalty_coefficients d hδ hs hs2
  have h := penalty_algebra (N := n) (g := η e.1 - η e.tip)
    (u := η e.1 * η e.tip) (by exact_mod_cast hn) hs hs2
    (mul_nonneg (hη _) (hη _)) hw hwM hh hhs
  convert h using 1 <;> ring

end
end SigmaModel.MoveSpinTrace

