module

public import SigmaModel.Proofs.Step.Orbit.NoiseIntegrand
public import SigmaModel.Proofs.Step.Orbit.HighScale
public import SigmaModel.Proofs.Step.Orbit.AngleField
public import SigmaModel.Proofs.Step.Long.Envelope

/-! Bounds on the relative-noise integrand using the Gaussian coordinate norm
and small-angle margin (L1850–L1856). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore MovedLongAux OrbitDomination
open scoped Matrix

theorem short_noise_budget (n r : ℕ) (hr : 4 ≤ r) :
    ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧
      ∀ {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
        (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
        (f : Config G n → 𝕜) (N S a K b : ℝ) (m : ℕ)
        (A : Fin m → G' → Skew n) (V : Config G' n) (e₀ : Sph n) {A₀ : ℕ → ℝ},
      X.g.IsRegular A₀ → X.T.IsCoarse X.g X.T' →
      0 < X.u → X.u ≤ 1 → 0 < X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 →
      0 < X.eps → 0 ≤ X.p → X.eps * X.p ≤ 2 * X.u → 1 ≤ K →
      2 * X.u ≤ S → S ≤ δ → 0 ≤ b → b ≤ 1 → R * S ^ 2 / X.u ≤ b →
      0 ≤ a → a ≤ 1 → X.T.IsTermAt r X.u x Q E f N →
      (∀ y, ContDiff ℝ 8 (fun t => (rotateSpins A t V y : Amb n))) →
      (∀ y : angleSites X x Q, ‖X.mu (meanState X x Q V) y‖ < 1) →
      (∀ y : angleSites X x Q,
        LiftFlatScore.JetAt r (fun t =>
          (X.predicted (meanState X x Q (rotateSpins A t V)) y : Amb n) - e₀) 0 S ∧
        LiftFlatScore.JetAt r (fun t => (X.parent (rotateSpins A t V) y : Amb n) - e₀) 0 S) →
      (∀ y ∈ X.T.sites E, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun t =>
          (X.predicted (meanState X x Q (rotateSpins A t V)) y : Amb n) -
            X.predicted (meanState X x Q (rotateSpins A t V)) x) 0‖ ≤
          min 1 (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8) * a ^ j / 4) →
      (∀ Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ,
        ‖Z‖ ≤ X.p / (K * (n + 1 : ℕ)) →
        ∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
          (∀ e : EdgeOf G, endWeight X.g X.T X.T' e Y ≠ 0 →
            ‖X.T.diff (movedSample X x Q V Z) e‖ < X.u / 8) ∧
          ∀ y ∈ X.sites {Y}, X.turnSq V (movedSample X x Q V Z) y <
            (X.Kc * X.u / 2) ^ 2) →
      ∀ (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ),
        ‖Z‖ ≤ X.p / (K * (n + 1 : ℕ)) → ∀ j ≤ 3,
        ‖iteratedFDeriv ℝ j (fun t =>
          X.movedIntegrand x Q E f (rotateSpins A t V) Z -
          X.movedIntegrand x Q E f (rotateSpins A t V) 0) 0‖ ≤
          C * N * b + C * N * (X.eps * (n + 1 : ℕ) / X.u) * (1 + ‖Z‖) := by
  classical
  obtain ⟨δ, C, R, hδ, hC, hR, hnoise⟩ := noise_integrand_budget n r hr
  refine ⟨δ, C, R, hδ, hC, hR, ?_⟩
  intro 𝕜 G G' _ _ _ X x Q E f N S a K b m A V e₀ A₀ hg hc hu hu1 hKc hcap
    heps hp hwindow hK h2u hS hb hb1 hsmall ha ha1 hf hV hμ hfields hpred hmarg Z hZ j hj
  have hN : 0 ≤ N := (norm_nonneg _).trans
    (Tools.jetLe_value hf.bound.2 hu (fun _ => e₀) (by intro k _; simp [Periods.diff, hu]))
  have hτ : 0 ≤ X.p / (K * (n + 1 : ℕ)) := by positivity
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hnn : 0 ≤ X.eps * (n + 1 : ℕ) * ‖Z‖ := by positivity
  have hnoise' (y : angleSites X x Q) :
      ‖X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)‖ ≤
        X.eps * (n + 1 : ℕ) * ‖Z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos heps, mul_assoc]
    exact mul_le_mul_of_nonneg_left (site_noise_norm Z _) heps.le
  have hnn' : X.eps * (n + 1 : ℕ) * ‖Z‖ ≤ 2 * X.u := by
    have hn1 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hZ' := (le_div_iff₀ (mul_pos hK' hn1)).mp hZ
    have hZ'' : ((n + 1 : ℕ) : ℝ) * ‖Z‖ ≤ X.p := by
      nlinarith only [hZ', mul_le_mul_of_nonneg_right hK (show 0 ≤ ((n + 1 : ℕ) : ℝ) * ‖Z‖
        by positivity)]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hZ'' heps.le).trans hwindow
  have hpred' (y : G) (hy : y ∈ X.T.sites E) (k : ℕ) (hk : k ≤ r)
      (hkp : 0 < k) :
      ‖iteratedFDeriv ℝ k (fun t => (X.predicted (meanState X x Q (rotateSpins A t V)) y : Amb n) -
        X.predicted (meanState X x Q (rotateSpins A t V)) x) 0‖ ≤
          min 1 (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8) := by
    refine (hpred y hy k hk hkp).trans ?_
    have hh := pow_le_one₀ ha ha1 (n := k)
    have hw : 0 ≤ min 1 (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hh hw, hw]
  let U := fun z => rotateSpins A z V
  have hU₀ : U 0 = V := ExpLogTuples.rotate_zero A V
  have h := hnoise X x Q E f N S (X.eps * (n + 1 : ℕ) * ‖Z‖) U e₀ Z hg hc hu hu1 hKc hcap
    hnn hS (hsmall.trans hb1) hf hV (by rw [hU₀]; exact hμ)
    (fun y => ⟨(hfields y).1, (hfields y).2,
      (hnoise' y).trans (hnn'.trans h2u), hnoise' y⟩)
    hpred' (fun Z' hZ' => by
      rw [hU₀]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ'
      rcases hZ' with hZ' | hZ'
      · rw [hZ']; exact hmarg 0 (by simpa using hτ)
      · rw [hZ']; exact hmarg Z hZ) j hj
  refine h.trans ?_
  have hh : (X.eps * (n + 1 : ℕ) * ‖Z‖) / X.u =
      (X.eps * (n + 1 : ℕ) / X.u) * ‖Z‖ := by ring
  calc
    _ ≤ C * N * (b + (X.eps * (n + 1 : ℕ) / X.u) * (1 + ‖Z‖)) := by
      rw [hh]
      gcongr
      linarith
    _ = _ := by ring

end SigmaModel.Orbit
