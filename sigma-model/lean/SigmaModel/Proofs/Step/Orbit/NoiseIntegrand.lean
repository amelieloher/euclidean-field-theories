module

public import SigmaModel.Proofs.Step.Orbit.GoodSampleData
public import SigmaModel.Proofs.Step.Orbit.NoisePaths

/-! Noise removal for the old integrand on the margin event (L1842–L1857). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter OrbitDomination MovedLongAux
open scoped Topology

open Classical in
theorem noise_integrand_budget (n r : ℕ) (hr : 4 ≤ r) :
    ∃ δ C R : ℝ, 0 < δ ∧ 0 < C ∧ 0 < R ∧
      ∀ {D G G' 𝕜 : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
        [AddCommGroup G] [AddCommGroup G'] [RCLike 𝕜]
        (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
        (f : Config G n → 𝕜) (N A J : ℝ) (V : D → Config G' n) (e₀ : Sph n)
        (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ)
        {A₀ : ℕ → ℝ},
      X.g.IsRegular A₀ → X.T.IsCoarse X.g X.T' →
      0 < X.u → X.u ≤ 1 → 0 < X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 →
      0 ≤ J → A ≤ δ → R * A ^ 2 / X.u ≤ 1 →
      X.T.IsTermAt r X.u x Q E f N →
      (∀ y, ContDiff ℝ 8 (fun t => (V t y : Amb n))) →
      (∀ y : angleSites X x Q, ‖X.mu (meanState X x Q (V 0)) y‖ < 1) →
      (∀ y : angleSites X x Q,
        LiftFlatScore.JetAt r (fun t =>
          (X.predicted (meanState X x Q (V t)) y : Amb n) - e₀) 0 A ∧
        LiftFlatScore.JetAt r (fun t => (X.parent (V t) y : Amb n) - e₀) 0 A ∧
        ‖X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)‖ ≤ A ∧
        ‖X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)‖ ≤ J) →
      (∀ y ∈ X.T.sites E, ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun t => (X.predicted (meanState X x Q (V t)) y : Amb n) -
          X.predicted (meanState X x Q (V t)) x) 0‖ ≤
          min 1 (X.u * (1 + (X.T.graphDist y x : ℝ)) ^ 8)) →
      (∀ Z' ∈ ({0, Z} : Finset (X.free (X.regionOf x Q) ∅ × Fin n → ℝ)),
        ∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
          (∀ b : EdgeOf G, endWeight X.g X.T X.T' b Y ≠ 0 →
            ‖X.T.diff (movedSample X x Q (V 0) Z') b‖ < X.u / 8) ∧
          ∀ y ∈ X.sites {Y}, X.turnSq (V 0) (movedSample X x Q (V 0) Z') y <
            (X.Kc * X.u / 2) ^ 2) →
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun t => X.movedIntegrand x Q E f (V t) Z -
        X.movedIntegrand x Q E f (V t) 0) 0‖ ≤ C * N * (R * A ^ 2 / X.u + J / X.u) := by
  classical
  obtain ⟨δ, hδ, hsample⟩ := good_sample_data n r
  obtain ⟨δ', C, R, hδ', hC, hR, hnoise⟩ := noise_path_bound n r hr
  refine ⟨min δ δ', C, R, lt_min hδ hδ', hC, hR, ?_⟩
  intro D G G' 𝕜 _ _ _ _ _ X x Q E f N A J V e₀ Z A₀ hg hc hu hu1 hKc hcap
    hJ hA hsmall hf hV hμ hfields hpred hmargin
  let q₁ := fun t => movedSample X x Q (V t) Z
  let q₀ := fun t => movedSample X x Q (V t) 0
  let e := fun t => X.parent (V t)
  let p := fun t y => X.predicted (meanState X x Q (V t)) y
  let z (y : angleSites X x Q) :=
    X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)
  let noise (y : G) : Amb n := if hy : y ∈ angleSites X x Q then z ⟨y, hy⟩ else 0
  have hy' (y : G) (hy : y ∈ X.T.sites E) : y ∈ angleSites X x Q :=
    site_mem_angle X x Q hg.lawful hc (hf.supp.2.1 hy)
  have h₁ := hsample X x Q E f N A V e₀ Z hg hc hu hKc hcap
    (hA.trans (min_le_left _ _)) hf hV hμ
    (fun y => ⟨(hfields y).1, (hfields y).2.1, (hfields y).2.2.1⟩)
    (hmargin Z (by simp))
  have h₀ := hsample X x Q E f N A V e₀ 0 hg hc hu hKc hcap
    (hA.trans (min_le_left _ _)) hf hV hμ
    (fun y => ⟨(hfields y).1, (hfields y).2.1, by
      change ‖X.eps • (WithLp.toLp 2 (0 : Fin n → ℝ) : Amb n)‖ ≤ A
      simpa using (hfields y).1.nonneg⟩) (hmargin 0 (by simp))
  have hf₁ (y : G) (hy : y ∈ X.T.sites E) :
      LiftFlatScore.JetAt r (fun t => (p t y : Amb n) - e₀) 0 A ∧
      LiftFlatScore.JetAt r (fun t => (e t y : Amb n) - e₀) 0 A ∧
      ‖noise y‖ ≤ A ∧ ‖noise y‖ ≤ J ∧
      (fun t => (q₁ t y : Amb n)) =ᶠ[𝓝 0] fun t =>
        (chartSpin (e t y) (tang (e t y : Amb n) ((p t y : Amb n) + noise y)) : Amb n) := by
    let i : angleSites X x Q := ⟨y, hy' y hy⟩
    have hh : noise y = z i := dite_eq_left i.property
    rw [hh]
    exact ⟨(hfields i).1, (hfields i).2.1, (hfields i).2.2.1,
      (hfields i).2.2.2, h₁.1 i⟩
  have hf₀ (y : G) (hy : y ∈ X.T.sites E) :
      (fun t => (q₀ t y : Amb n)) =ᶠ[𝓝 0] fun t =>
        (chartSpin (e t y) (tang (e t y : Amb n) (p t y : Amb n)) : Amb n) := by
    simpa only [Pi.zero_apply, show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl,
      WithLp.toLp_zero, smul_zero, add_zero] using h₀.1 ⟨y, hy' y hy⟩
  have h := hnoise X.T x Q E f q₁ q₀ p e e₀ noise X.u N A J hu hu1 hJ
    (hA.trans (min_le_right _ _)) hsmall hf hf₁ hf₀ hpred
    (fun y hy => ⟨h₀.2.1 ⟨y, hy' y hy⟩, h₁.2.1 ⟨y, hy' y hy⟩⟩)
    (fun b hb => ⟨h₀.2.2.1 b hb, h₁.2.2.1 b hb⟩)
  have heq : (fun t => X.movedIntegrand x Q E f (V t) Z -
      X.movedIntegrand x Q E f (V t) 0) =ᶠ[𝓝 0] fun t => f (q₁ t) - f (q₀ t) := by
    filter_upwards [h₁.2.2.2, h₀.2.2.2] with t h₁ h₀
    exact congrArg₂ (· - ·) h₁ h₀
  intro j hj
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h j hj

end SigmaModel.Orbit
