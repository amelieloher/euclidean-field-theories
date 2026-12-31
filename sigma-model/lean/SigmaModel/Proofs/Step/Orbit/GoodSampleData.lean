module

public import SigmaModel.Proofs.Step.Orbit.SampleLinearization
public import SigmaModel.Proofs.Step.Orbit.GoodGerm

/-! The fixed-noise integrand has the local sample readout with uniform chord and
pole margins (L1831–L1835, L1842). -/

public section

namespace SigmaModel.Orbit

open LiftFlatScore Filter OrbitDomination MovedLongAux
open scoped Topology

theorem good_sample_data (n r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {D G G' 𝕜 : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
        [AddCommGroup G] [AddCommGroup G'] [RCLike 𝕜]
        (X : StepOn 𝕜 n G G') (x : G) (Q : Finset G) (E : Finset (EdgeOf G))
        (f : Config G n → 𝕜) (N A : ℝ) (V : D → Config G' n) (e₀ : Sph n)
        (Z : X.free (X.regionOf x Q) ∅ × Fin n → ℝ) {A₀ : ℕ → ℝ},
      X.g.IsRegular A₀ → X.T.IsCoarse X.g X.T' →
      0 < X.u → 0 < X.Kc → 3 * X.Kc * X.u ≤ 1 / 8 →
      A ≤ δ → X.T.IsTermAt r X.u x Q E f N →
      (∀ y, ContDiff ℝ 8 (fun t => (V t y : Amb n))) →
      (∀ y : angleSites X x Q, ‖X.mu (meanState X x Q (V 0)) y‖ < 1) →
      (∀ y : angleSites X x Q,
        LiftFlatScore.JetAt r (fun t =>
          (X.predicted (meanState X x Q (V t)) y : Amb n) - e₀) 0 A ∧
        LiftFlatScore.JetAt r (fun t => (X.parent (V t) y : Amb n) - e₀) 0 A ∧
        ‖X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)‖ ≤ A) →
      (∀ Y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q),
        (∀ e : EdgeOf G, endWeight X.g X.T X.T' e Y ≠ 0 →
          ‖X.T.diff (movedSample X x Q (V 0) Z) e‖ < X.u / 8) ∧
        ∀ y ∈ X.sites {Y}, X.turnSq (V 0) (movedSample X x Q (V 0) Z) y <
          (X.Kc * X.u / 2) ^ 2) →
      let q := fun t => movedSample X x Q (V t) Z
      let e := fun t => X.parent (V t)
      let p := fun t y => X.predicted (meanState X x Q (V t)) y
      let z (y : angleSites X x Q) :=
        X.eps • (WithLp.toLp 2 fun i => Z (⟨y, angleSites_free X x Q y⟩, i) : Amb n)
      (∀ y : angleSites X x Q,
        (fun t => (q t y : Amb n)) =ᶠ[𝓝 0] fun t =>
          (chartSpin (e t y) (tang (e t y : Amb n) ((p t y : Amb n) + z y)) : Amb n)) ∧
      (∀ y : angleSites X x Q, ‖(q 0 y : Amb n) - e₀‖ ≤ 1 / 4) ∧
      (∀ b ∈ E, ‖X.T.diff (q 0) b‖ ≤ X.u / 2) ∧
      (fun t => X.movedIntegrand x Q E f (V t) Z) =ᶠ[𝓝 0] fun t => f (q t) := by
  classical
  obtain ⟨δ, J, hδ, hJ, hlin⟩ := sample_linearization r
  let B := 2 + J
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨min δ (1 / (4 * B)), lt_min hδ (by positivity), ?_⟩
  intro D G G' 𝕜 _ _ _ _ _ X x Q E f N A V e₀ Z A₀ hg hc hu hKc hcap
    hA hf hV hμ hfields hmargin q e p z
  have hchart (y : angleSites X x Q) :
      (fun t => (q t y : Amb n)) =ᶠ[𝓝 0] fun t =>
        (chartSpin (e t y) (tang (e t y : Amb n) ((p t y : Amb n) + z y)) : Amb n) := by
    filter_upwards [coord_germ X x Q hg hc V hV 0 y Z (hμ y)] with t ht
    rw [show q t y = chartConfig X x Q (V t) (movedCoord X x Q (V t) Z) y from
      sample_angle_eq X x Q (V t) Z y]
    simp only [chartConfig, y.property, dite_true, ht, e, p, z]
  have hqclose (y : angleSites X x Q) :
      LiftFlatScore.JetAt r (fun t => (q t y : Amb n) - e₀) 0 (B * A) := by
    let err := fun t => (q t y : Amb n) - p t y - tang (e₀ : Amb n) (z y)
    have herr : LiftFlatScore.JetAt r err 0 (J * A ^ 2) :=
      (hlin (fun t => e t y) (fun t => p t y) e₀ (z y) 0 A
        (hA.trans (min_le_left _ _)) (hfields y).2.1 (hfields y).1 (hfields y).2.2).congr
        (by filter_upwards [hchart y] with t ht; dsimp [err]; rw [ht])
    have hA0 := (hfields y).1.nonneg
    have hA1 : A ≤ 1 := by
      have hh := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp (hA.trans (min_le_right _ _))
      dsimp [B] at hh
      nlinarith only [hh, hJ, hA0, mul_nonneg hJ.le hA0]
    have hn : ‖tang (e₀ : Amb n) (z y)‖ ≤ A :=
      (DensityTransferBound.tang_norm_le e₀ _).trans (hfields y).2.2
    have heq : (fun t => (q t y : Amb n) - e₀) =
        fun t => ((p t y : Amb n) - e₀) + tang (e₀ : Amb n) (z y) + err t := by
      funext t
      dsimp [err]
      abel
    rw [heq]
    refine (((hfields y).1.add (LiftFlatScore.JetAt.const _ _ _)).add herr).mono ?_
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA0 hA1) hJ.le]
  have hqc (y : angleSites X x Q) : ContinuousAt (fun t => (q t y : Amb n)) 0 := by
    have h := (hqclose y).smooth.continuousAt.add
      (show ContinuousAt (fun _ : D => (e₀ : Amb n)) 0 from continuousAt_const)
    change ContinuousAt (fun t => (q t y : Amb n) - e₀ + e₀) 0 at h
    simpa only [sub_add_cancel] using h
  have hec (y : angleSites X x Q) : ContinuousAt (fun t => (e t y : Amb n)) 0 :=
    (hV _).continuous.continuousAt
  have hgerm := good_integrand_germ X x Q E V 0 Z f hg.lawful hc hf.supp.2.1
    hu hKc hcap hec hqc hmargin
  obtain ⟨_, _, hedges⟩ := good_noise_tests X x Q E (V 0) Z hg.lawful hc
    hf.supp.2.1 hu hKc hcap hmargin
  refine ⟨hchart, fun y => ?_, fun b hb => ?_, hgerm⟩
  · have h := (hqclose y).norm_le 0 (Nat.zero_le r)
    rw [norm_iteratedFDeriv_zero] at h
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * B)).mp (hA.trans (min_le_right _ _))
    exact h.trans (by nlinarith only [hh])
  · let y : angleSites X x Q := ⟨b.1, site_mem_angle X x Q hg.lawful hc
      (hf.supp.2.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hb)))⟩
    let y' : angleSites X x Q := ⟨X.T.tip b, site_mem_angle X x Q hg.lawful hc
      (hf.supp.2.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip hb)))⟩
    unfold Periods.diff at hedges ⊢
    change ‖(q 0 y' : Amb n) - q 0 y‖ ≤ _
    rw [show q 0 y' = _ from sample_angle_eq X x Q (V 0) Z y',
      show q 0 y = _ from sample_angle_eq X x Q (V 0) Z y]
    exact (hedges b hb).le.trans (by linarith)

end SigmaModel.Orbit
